// SPDX-License-Identifier: MIT OR GPL-2.0-only
//! `update-inplace`: zero-1TR in-place OS firmware upgrade for an installed
//! Aurora/Omarchy stub, using SEP software-update opcodes (`0x53` + `0x4F`)
//! while preserving the enrolled Stage 1 (`coih`) and `.fuos.im4m`.

use std::fs::{self, File};
use std::io::Read;
use std::path::{Path, PathBuf};

use crate::boot::{self, short};
use crate::edit::{self, Content, Fill, Op};
use crate::error::{Error, Result, refuse};
use crate::firmware::{self, PlanPolicy};
use crate::hash::sha256;
use crate::iscp::Isc;
use crate::owner;
use crate::policy;
use crate::sepdev::SepPnon;
use crate::session::Session;
use crate::stub::{self, Role, Stub};
use crate::system::{BOOTCACHES, Markers, NEXT, PLATFORM, SV, SystemState};
use crate::tss;

const UPGRADE_HEADROOM: u64 = 64 << 20;
const BASESYSTEM_HEADROOM: u64 = 16 << 20;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Mode {
    Upgrade,
    Finalize,
    Rollback,
}

pub struct Args {
    pub mode: Mode,
    pub ipsw: Option<String>,
    pub apticket: Option<PathBuf>,
    pub basesystem: Option<PathBuf>,
    pub force: bool,
    pub owner_container: Option<PathBuf>,
    pub owner_mount: Option<PathBuf>,
    pub owner: Option<String>,
    pub uid: Option<String>,
    pub password_fd: Option<String>,
}

pub fn run(s: &mut Session, args: &Args) -> Result<()> {
    match args.mode {
        Mode::Upgrade => upgrade(s, args),
        Mode::Finalize => finalize(s, args),
        Mode::Rollback => rollback(s, args),
    }
}

fn read_os_fw_chosen() -> Option<String> {
    for prop in ["asahi,os-fw-version", "aurora,os-fw-version"] {
        if let Ok(bytes) = fs::read(format!("/proc/device-tree/chosen/{prop}")) {
            let s = String::from_utf8_lossy(&bytes)
                .trim_end_matches('\0')
                .trim()
                .to_string();
            if !s.is_empty() {
                return Some(s);
            }
        }
    }
    None
}

fn bundle_needed_bytes(items: &[firmware::Item], block: u64) -> u64 {
    let blocks = |n: u64| n.div_ceil(block) * block + block;
    items
        .iter()
        .map(|i| match i {
            firmware::Item::File(_, b) => blocks(b.len() as u64),
            firmware::Item::Dir(_) | firmware::Item::Link(..) => block,
        })
        .sum()
}

fn replace_or_insert_restore_ticket(
    bundle: &mut Vec<firmware::Item>,
    device_class: &str,
    ticket: Vec<u8>,
) {
    let global_name = format!("apticket.{device_class}.im4m");
    if let Some(firmware::Item::File(_, bytes)) = bundle.iter_mut().find(|item| {
        matches!(item, firmware::Item::File(p, _) if p.eq_ignore_ascii_case(&global_name))
    }) {
        *bytes = ticket;
    } else {
        bundle.push(firmware::Item::File(global_name, ticket));
    }
}

fn owner_inputs(
    args: &Args,
) -> Result<(owner::SecretBytes, Vec<u8>, Vec<u8>, u32)> {
    let (Some(cont), Some(mount), Some(fd_str)) = (
        &args.owner_container,
        &args.owner_mount,
        &args.password_fd,
    ) else {
        refuse!(
            "update-inplace --commit needs --owner-container, --owner-mount, and --password-fd"
        );
    };
    let uid: u32 = match &args.uid {
        Some(u) => u
            .parse()
            .map_err(|_| Error::Usage("--uid is a number".into()))?,
        None => 501,
    };
    let (volume, group) = owner::macos_data_volume(cont)?;
    let explicit = match &args.owner {
        Some(u) => Some(
            stub::parse_uuid(u)
                .ok_or_else(|| Error::Usage("--owner is not a UUID".into()))?,
        ),
        None => None,
    };
    let user = owner::choose_owner(mount, &group, explicit)?;
    let (unlock, volume_key) = owner::records(mount, &volume, &group, &user)?;
    let fd: i32 = fd_str
        .parse()
        .map_err(|_| Error::Usage("--password-fd is a number".into()))?;
    let password = owner::password_from_fd(fd)?;
    Ok((password, unlock, volume_key, uid))
}

fn remove_if_exists(stub: &Stub, role: Role, path: &str, ops: &mut Vec<Op>) -> Result<()> {
    if stub.find(role, path)?.is_some() {
        ops.push(Op::Remove {
            path: path.to_string(),
        });
    }
    Ok(())
}

fn remove_prev_matching(
    stub: &Stub,
    role: Role,
    parent: &str,
    prefix: &str,
    dirs_only: Option<bool>,
    ops: &mut Vec<Op>,
) -> Result<()> {
    for p in find_prev_in_dir(stub, role, parent, prefix, dirs_only)? {
        ops.push(Op::Remove { path: p });
    }
    Ok(())
}

fn backup_and_replace_file(
    stub: &Stub,
    role: Role,
    path: &str,
    backup: &str,
    bytes: Vec<u8>,
    ops: &mut Vec<Op>,
) -> Result<()> {
    if let Some((parent, backup_leaf)) = backup.rsplit_once('/')
        && let Some((prefix_stem, _)) = backup_leaf.split_once(".prev-")
    {
        remove_prev_matching(stub, role, parent, &format!("{prefix_stem}.prev-"), Some(false), ops)?;
    } else if let Some((prefix_stem, _)) = backup.split_once(".prev-") {
        remove_prev_matching(stub, role, "", &format!("{prefix_stem}.prev-"), Some(false), ops)?;
    } else {
        remove_if_exists(stub, role, backup, ops)?;
    }
    if stub.find(role, path)?.is_some() {
        ops.push(Op::Rename {
            from: path.to_string(),
            to: backup.to_string(),
        });
    }
    ops.push(Op::Write {
        path: path.to_string(),
        content: Content::Bytes(bytes),
        mode: 0o644,
    });
    Ok(())
}

fn cleanup_staged_dirs(s: &mut Session, vgid: &str, nsih: &str) {
    let target = format!("{vgid}/boot/{nsih}");
    for (role, label) in [
        (Role::Preboot, "inplace-preboot-cleanup"),
        (Role::Recovery, "inplace-recovery-cleanup"),
    ] {
        let mut ops = Vec::new();
        if remove_if_exists(&s.stub, role, &target, &mut ops).is_ok() && !ops.is_empty() {
            let _ = s.step(role, label, ops);
        }
    }
    let _ = s.journal.close();
}

fn planned_reclaim_bytes(stub: &Stub, role: Role, ops: &[Op]) -> Result<u64> {
    let vol = stub.volume(role)?;
    let mut total = 0u64;
    for op in ops {
        if let Op::Remove { path } = op
            && let Some(node) = stub::find(&vol, path)?
        {
            if node.is_dir() {
                for (_, child) in stub::walk(&vol, &node)? {
                    if !child.is_dir() {
                        total = total.saturating_add(child.size);
                    }
                }
            } else {
                total = total.saturating_add(node.size);
            }
        }
    }
    Ok(total)
}

fn verify_boot_dirs_and_kc(
    stub: &Stub,
    vgid: &str,
    pb: &tss::GlobalBoot,
    kc_rel: &str,
    expected_kc_sha: &[u8; 32],
) -> Result<()> {
    for role in [Role::Preboot, Role::Recovery] {
        let chk = boot::check_dir_with_layout(stub, role, &pb.nsih, &pb.layout)?;
        if !chk.named_by_ticket || !chk.mismatched.is_empty() {
            return Err(Error::Verify(format!(
                "{}:/{vgid}/boot/{}: named_by_ticket={}, mismatched={}",
                role.name(),
                short(&pb.nsih),
                chk.named_by_ticket,
                chk.mismatched.join(", ")
            )));
        }
    }
    let kc_full = format!("{vgid}/boot/{}/{kc_rel}", pb.nsih);
    let vol = stub.volume(Role::Preboot)?;
    let Some(node) = stub::find(&vol, &kc_full)? else {
        return Err(Error::Verify(format!(
            "Preboot:/{kc_full} missing after staging"
        )));
    };
    if stub::sha256_of(&vol, &node)? != *expected_kc_sha {
        return Err(Error::Verify(format!(
            "Preboot:/{kc_full} checksum differs from enrolled Stage 1"
        )));
    }
    Ok(())
}

fn upgrade(s: &mut Session, args: &Args) -> Result<()> {
    if !s.journal.is_empty() {
        refuse!(
            "another update journal is active at {}; finish or remove it first",
            s.journal.path().display()
        );
    }
    if !s.stub.vol(Role::Data).encrypted {
        refuse!("the stub's Data volume is unencrypted; refusing in-place update");
    }
    let Some(isc_path) = s.isc.clone() else {
        refuse!("update-inplace needs --isc <iSCPreboot partition>");
    };
    let Some(ipsw) = args.ipsw.as_deref() else {
        refuse!("update-inplace needs --ipsw <file or https URL>");
    };

    let sys = SystemState::read(&s.stub)?;
    if sys.markers() != Markers::Installed {
        refuse!(
            "update-inplace requires an installed stub (found {:?}); run `disarm` or complete 1TR first",
            sys.markers()
        );
    }
    if !sys.staged.is_empty() || sys.boot_bin_next.is_some() || sys.step2_next.is_some() {
        refuse!("version or Stage 1 files are already staged; run `rollback` or clear them first");
    }

    let Some(enrolled) = boot::enrolled(&s.stub)? else {
        refuse!("no Stage 1 is enrolled on Preboot; initial 1TR setup is required first");
    };
    if !enrolled.consistent()? {
        refuse!("the enrolled Stage 1 object does not match its own manifest");
    }
    match &sys.boot_bin {
        Some(b) if sha256(b) == enrolled.payload_sha256 => {}
        _ => {
            if !args.force {
                refuse!("enrolled Stage 1 does not match System Finish Installation boot.bin");
            }
        }
    }
    let Some((kc_name, kc_bytes)) = boot::enrolled_raw(&s.stub)? else {
        refuse!("could not read enrolled kernelcache.custom.<coih> from Preboot");
    };
    let kc_sha = sha256(&kc_bytes);

    let current = firmware::installed(&s.stub)?;
    let Some(old_active) = boot::active(&s.stub, Role::Preboot)? else {
        refuse!("Preboot has no boot/active");
    };
    let Some(sfr) = firmware::system_firmware_from_isc_only(&isc_path)? else {
        refuse!("iSCPreboot has no SFR/current/SystemVersion.plist");
    };

    let target = firmware::Target {
        device_class: current.release.device_class.clone(),
        board: Some(current.release.board.clone()),
        chip: Some(current.release.chip.clone()),
    };
    let mut plan = firmware::plan_ipsw(
        ipsw,
        &target,
        None,
        &PlanPolicy {
            installed: Some(&current.release),
            system_firmware: Some(&sfr),
            system_iboot: None,
            require_system_firmware: true,
            check_kernel_os_firmware: false,
            strict_gates: false,
            skip_basesystem: true,
        },
    )?;
    if !plan.restore_path.eq_ignore_ascii_case(&current.bundle) {
        refuse!(
            "incoming IPSW changes bless2.RestoreBundlePath from {:?} to {:?}",
            current.bundle,
            plan.restore_path
        );
    }
    check_fuos_alignment(
        enrolled.payload_len,
        enrolled.uncompressed_len,
        &plan.release.version,
        &enrolled.coih,
    )?;

    let apticket_override = match &args.apticket {
        Some(p) => Some(fs::read(p)?),
        None => None,
    };
    let pb = tss::materialize_global(&plan, apticket_override.as_deref())?;
    if pb.nsih == old_active && !args.force {
        refuse!("stub is already active on nsih {}", short(&pb.nsih));
    }
    if apticket_override.is_some() {
        replace_or_insert_restore_ticket(
            &mut plan.bundle,
            &plan.release.device_class,
            pb.ticket.clone(),
        );
    }

    let block = s.stub.cx.block_size() as u64;
    let free = s.stub.free_bytes()?;
    let need = pb.needed_bytes(block)
        + bundle_needed_bytes(&plan.bundle, block)
        + (kc_bytes.len() as u64).div_ceil(block) * block
        + UPGRADE_HEADROOM;
    println!(
        "  space: {} MB needed (incl. {} MB headroom), {} MB free",
        need >> 20,
        UPGRADE_HEADROOM >> 20,
        free >> 20
    );
    if free < need {
        refuse!("not enough free space in the stub container ({} MB free < {} MB needed)", free >> 20, need >> 20);
    }

    let mut log_fn = |line: &str| println!("{line}");
    let mut isc_ro = Isc::open(&isc_path, false)?;
    let mut sep = SepPnon::open()?;
    let plan_inp = policy::Inputs {
        vgid: s.stub.vgid,
        manifest: &pb.ticket,
        unlock: &[],
        volume_key: &[],
        password: &owner::SecretBytes::empty(),
        uid: 501,
    };
    policy::run_update(&mut sep, &mut isc_ro, &plan_inp, policy::Phase::Plan, &mut log_fn)?;
    drop(isc_ro);

    let vgid = s.stub.vgid_text();
    let old_build = current.release.build.clone();
    let kc_rel = format!("System/Library/Caches/com.apple.kernelcaches/{kc_name}");
    let ticket_label = if args.apticket.is_some() {
        format!("custom global override (apticket.{}.im4m)", plan.release.device_class)
    } else {
        format!("global (apticket.{}.im4m, offline)", plan.release.device_class)
    };
    let kc_aligned = enrolled
        .effective_payload_len()
        .is_multiple_of(crate::m1n1::PAGE as u64);

    println!("\n=== aurora-stub update-inplace plan ===");
    println!(
        "  version: {} ({}) -> {} ({})",
        current.release.version, old_build, plan.release.version, plan.release.build
    );
    println!("  nsih:    {} -> {}", short(&old_active), short(&pb.nsih));
    println!("  coih:    {} (preserved verbatim)", short(&enrolled.coih));
    println!("  ticket:  {ticket_label}");
    match enrolled.uncompressed_len.filter(|&n| n > 0) {
        Some(u) => println!(
            "  kc:      {u} bytes uncompressed ({} bytes compressed, 16 KiB aligned: {})",
            enrolled.payload_len,
            if kc_aligned { "yes" } else { "no" }
        ),
        None => println!(
            "  kc:      {} bytes (16 KiB aligned: {})",
            enrolled.payload_len,
            if kc_aligned { "yes" } else { "no" }
        ),
    }
    println!("  mode:    zero-1TR (SEP 0x53 + 0x4F, SystemVersion stays visible)");

    if !s.commit {
        println!("\nDRY-RUN ONLY: nothing written without --commit");
        return Ok(());
    }

    let (password, unlock, volume_key, uid) = owner_inputs(args)?;
    let mut isc_rw = Isc::open(&isc_path, true)?;
    let owner_proof = match policy::verify_owner(&mut sep, &password, &unlock, &volume_key, uid) {
        Ok(p) => p,
        Err(e) => {
            let _ = s.journal.close();
            return Err(e);
        }
    };

    let pre_boot_exists = s.stub.find(Role::Preboot, &format!("{vgid}/boot"))?.is_some();
    let mut pre_stage_ops = Vec::new();
    remove_if_exists(
        &s.stub,
        Role::Preboot,
        &format!("{vgid}/boot/{}", pb.nsih),
        &mut pre_stage_ops,
    )?;
    pre_stage_ops.extend(pb.dir_ops(
        &vgid,
        pre_boot_exists,
        false,
        &[(kc_rel.as_str(), kc_bytes.as_slice())],
    ));
    if let Err(e) = s.step(Role::Preboot, "inplace-preboot-dir", pre_stage_ops) {
        cleanup_staged_dirs(s, &vgid, &pb.nsih);
        return Err(e);
    }

    let rec_boot_exists = s.stub.find(Role::Recovery, &format!("{vgid}/boot"))?.is_some();
    let mut rec_stage_ops = Vec::new();
    remove_if_exists(
        &s.stub,
        Role::Recovery,
        &format!("{vgid}/boot/{}", pb.nsih),
        &mut rec_stage_ops,
    )?;
    rec_stage_ops.extend(pb.dir_ops(&vgid, rec_boot_exists, true, &[]));
    if let Err(e) = s.step(Role::Recovery, "inplace-recovery-dir", rec_stage_ops) {
        cleanup_staged_dirs(s, &vgid, &pb.nsih);
        return Err(e);
    }

    if let Err(e) = verify_boot_dirs_and_kc(&s.stub, &vgid, &pb, &kc_rel, &kc_sha) {
        cleanup_staged_dirs(s, &vgid, &pb.nsih);
        return Err(e);
    }
    println!("Verified staged Preboot and Recovery boot directories + kernelcache.custom");

    {
        let commit_inp = policy::Inputs {
            vgid: s.stub.vgid,
            manifest: &pb.ticket,
            unlock: &unlock,
            volume_key: &volume_key,
            password: &password,
            uid,
        };
        if let Err(e) = policy::run_update_preproved(
            &mut sep,
            &mut isc_rw,
            &commit_inp,
            policy::Phase::Commit,
            &owner_proof,
            &mut log_fn,
        ) {
            drop(isc_rw);
            cleanup_staged_dirs(s, &vgid, &pb.nsih);
            return Err(e);
        }
    }
    drop(isc_rw);
    drop(password);
    let committed_lpnh = boot::blessed_local_lpnh(&mut sep)?;
    drop(sep);

    let bundle_path = format!("{vgid}/{}", current.bundle);
    let next_bundle = format!("{bundle_path}{NEXT}");
    let prev_bundle = format!("{bundle_path}.prev-{old_build}");
    let (bundle_parent, bundle_leaf) = bundle_path.rsplit_once('/').unwrap_or(("", &bundle_path));
    let mut pre_flip_ops = Vec::new();
    backup_and_replace_file(
        &s.stub,
        Role::Preboot,
        &format!("{vgid}/boot/active"),
        &format!("{vgid}/boot/active.prev-{old_build}"),
        pb.nsih.as_bytes().to_vec(),
        &mut pre_flip_ops,
    )?;
    remove_if_exists(&s.stub, Role::Preboot, &next_bundle, &mut pre_flip_ops)?;
    pre_flip_ops.extend(firmware::bundle_ops(&next_bundle, &plan.bundle));
    remove_prev_matching(
        &s.stub,
        Role::Preboot,
        bundle_parent,
        &format!("{bundle_leaf}.prev-"),
        None,
        &mut pre_flip_ops,
    )?;
    pre_flip_ops.push(Op::Rename {
        from: bundle_path.clone(),
        to: prev_bundle,
    });
    pre_flip_ops.push(Op::Rename {
        from: next_bundle,
        to: bundle_path,
    });
    s.step(Role::Preboot, "inplace-preboot-activate", pre_flip_ops)?;

    let mut rec_flip_ops = Vec::new();
    backup_and_replace_file(
        &s.stub,
        Role::Recovery,
        &format!("{vgid}/boot/active"),
        &format!("{vgid}/boot/active.prev-{old_build}"),
        pb.nsih.as_bytes().to_vec(),
        &mut rec_flip_ops,
    )?;
    s.step(Role::Recovery, "inplace-recovery-activate", rec_flip_ops)?;

    let mut sys_ops = Vec::new();
    for (path, bytes) in &plan.system {
        backup_and_replace_file(
            &s.stub,
            Role::System,
            path,
            &format!("{path}.prev-{old_build}"),
            bytes.clone(),
            &mut sys_ops,
        )?;
    }
    s.step(Role::System, "inplace-system-update", sys_ops)?;

    let _ = s.journal.close();

    verify_live_alignment(&s.stub, &isc_path, &pb.nsih, &enrolled.coih, Some(&committed_lpnh))?;
    println!(
        "\nOK: upgraded stub in-place to {} ({}) nsih={} with coih={} preserved.",
        plan.release.version,
        plan.release.build,
        short(&pb.nsih),
        short(&enrolled.coih)
    );
    println!("Reboot directly into Omarchy (no 1TR / Startup Options required).");
    Ok(())
}

fn verify_live_alignment(
    stub: &Stub,
    isc_path: &Path,
    expected_nsih: &str,
    expected_coih: &str,
    lpnh: Option<&str>,
) -> Result<()> {
    let vgid = stub.vgid_text();
    for role in [Role::Preboot, Role::Recovery] {
        if boot::active(stub, role)?.as_deref() != Some(expected_nsih) {
            return Err(Error::Verify(format!(
                "{}:/{vgid}/boot/active is not {expected_nsih}",
                role.name()
            )));
        }
    }
    let Some(now_enrolled) = boot::enrolled(stub)? else {
        return Err(Error::Verify("enrolled Stage 1 missing after update".into()));
    };
    if now_enrolled.coih != expected_coih || !now_enrolled.consistent()? {
        return Err(Error::Verify("enrolled Stage 1 mismatch after update".into()));
    }
    let policies = match lpnh {
        Some(lp_gen) => boot::policies_for_generation(isc_path, &vgid, lp_gen)?.ok_or_else(|| {
            Error::Verify(format!("LocalPolicy generation {lp_gen} missing after update"))
        })?,
        None => boot::policies(isc_path, &vgid)?,
    };
    let Some((_, boot_m)) = &policies.boot else {
        return Err(Error::Verify("main LocalPolicy missing after update".into()));
    };
    let Some((_, rec_m)) = &policies.recovery else {
        return Err(Error::Verify("recovery LocalPolicy missing after update".into()));
    };
    if boot::policy_hash(boot_m, "nsih").as_deref() != Some(expected_nsih)
        || boot::policy_hash(rec_m, "nsih").as_deref() != Some(expected_nsih)
    {
        return Err(Error::Verify("LocalPolicy nsih mismatch after update".into()));
    }
    if boot::policy_hash(boot_m, "coih").as_deref() != Some(expected_coih) {
        return Err(Error::Verify("LocalPolicy coih mismatch after update".into()));
    }
    Ok(())
}

fn old_basesystem_size(stub: &Stub, dmg_path: &str) -> u64 {
    stub.volume(Role::Recovery)
        .ok()
        .and_then(|vol| stub::find(&vol, dmg_path).ok().flatten())
        .map_or(0, |n| n.size)
}

fn basesystem_space_needed(new_len: u64, block: u64, old_bs_size: u64) -> u64 {
    let new_blocks = new_len.div_ceil(block) * block;
    let extra_margin = if old_bs_size > 0 { 4 << 20 } else { 0 };
    new_blocks + BASESYSTEM_HEADROOM + extra_margin
}

fn stream_file_fill(path: PathBuf) -> Fill {
    Box::new(move |sink| {
        let mut f = File::open(&path)?;
        let mut buf = vec![0u8; 8 << 20];
        loop {
            let n = f.read(&mut buf)?;
            if n == 0 {
                return Ok(());
            }
            sink(&buf[..n])?;
        }
    })
}

fn find_prev_in_dir(
    stub: &Stub,
    role: Role,
    parent: &str,
    prefix: &str,
    dirs_only: Option<bool>,
) -> Result<Vec<String>> {
    let vol = stub.volume(role)?;
    let Some(dir) = stub::find(&vol, parent)? else {
        return Ok(Vec::new());
    };
    let mut out = Vec::new();
    for (name, node) in stub::list(&vol, &dir)? {
        if let Some(want_dir) = dirs_only
            && node.is_dir() != want_dir
        {
            continue;
        }
        if name.starts_with(prefix) {
            out.push(if parent.is_empty() {
                name
            } else {
                format!("{parent}/{name}")
            });
        }
    }
    Ok(out)
}

fn finalize(s: &mut Session, args: &Args) -> Result<()> {
    let sys = SystemState::read(&s.stub)?;
    if sys.markers() != Markers::Installed {
        refuse!(
            "cannot finalize: stub System is {:?}, expected Installed",
            sys.markers()
        );
    }
    let Some((target_ver, target_build)) = &sys.version else {
        refuse!("SystemVersion.plist version is missing");
    };
    let vgid = s.stub.vgid_text();
    if !args.force {
        let Some(chosen) = boot::chosen(&vgid) else {
            refuse!(
                "the Mac is not currently booted from this stub ({vgid}); pass --force to override"
            );
        };
        let os_fw = chosen
            .iter()
            .find(|(k, _)| *k == "os-fw-version")
            .map(|(_, v)| v.as_str());
        let live_ver = os_fw
            .map(ToOwned::to_owned)
            .or_else(read_os_fw_chosen)
            .unwrap_or_default();
        if live_ver.is_empty() || firmware::version_gt_prefix(target_ver, &live_ver) {
            refuse!(
                "running OS firmware is {live_ver:?}, below target {target_ver}; reboot first or pass --force"
            );
        }
    }
    let Some(active) = boot::active(&s.stub, Role::Preboot)? else {
        refuse!("Preboot has no boot/active");
    };
    let Some(enrolled) = boot::enrolled(&s.stub)? else {
        refuse!("no Stage 1 enrolled on Preboot");
    };
    if !enrolled.consistent()? {
        refuse!("enrolled Stage 1 does not match its manifest");
    }
    if let Some(isc_path) = &s.isc {
        verify_live_alignment(&s.stub, isc_path, &active, &enrolled.coih, None)?;
    }

    let bundle_rel = firmware::configured_restore_path(&s.stub)?;
    let (bundle_parent, bundle_leaf) = match bundle_rel.rsplit_once('/') {
        Some((p, l)) => (format!("{vgid}/{p}"), l.to_string()),
        None => (vgid.clone(), bundle_rel.clone()),
    };

    let mut pre_ops = Vec::new();
    for dir in boot::dirs(&s.stub, Role::Preboot)? {
        if dir != active {
            pre_ops.push(Op::Remove {
                path: format!("{vgid}/boot/{dir}"),
            });
        }
    }
    for p in find_prev_in_dir(
        &s.stub,
        Role::Preboot,
        &format!("{vgid}/boot"),
        "active.prev-",
        Some(false),
    )? {
        pre_ops.push(Op::Remove { path: p });
    }
    for p in find_prev_in_dir(
        &s.stub,
        Role::Preboot,
        &bundle_parent,
        &format!("{bundle_leaf}.prev-"),
        None,
    )? {
        pre_ops.push(Op::Remove { path: p });
    }

    let mut rec_ops = Vec::new();
    for dir in boot::dirs(&s.stub, Role::Recovery)? {
        if dir != active {
            rec_ops.push(Op::Remove {
                path: format!("{vgid}/boot/{dir}"),
            });
        }
    }
    for p in find_prev_in_dir(
        &s.stub,
        Role::Recovery,
        &format!("{vgid}/boot"),
        "active.prev-",
        Some(false),
    )? {
        rec_ops.push(Op::Remove { path: p });
    }
    let fw_dir = format!("{vgid}/usr/standalone/firmware");
    for p in find_prev_in_dir(
        &s.stub,
        Role::Recovery,
        &fw_dir,
        "arm64eBaseSystem.dmg.prev-",
        None,
    )? {
        rec_ops.push(Op::Remove { path: p });
    }

    let mut sys_ops = Vec::new();
    for tracked in [SV, PLATFORM, BOOTCACHES] {
        let (parent, leaf) = tracked.rsplit_once('/').unwrap_or(("", tracked));
        for p in find_prev_in_dir(
            &s.stub,
            Role::System,
            parent,
            &format!("{leaf}.prev-"),
            None,
        )? {
            sys_ops.push(Op::Remove { path: p });
        }
    }

    let basesystem_swap = match &args.basesystem {
        Some(path) => {
            firmware::check_udif(&firmware::read_tail(path)?)?;
            let len = fs::metadata(path)?.len();
            Some((path.clone(), len))
        }
        None => None,
    };

    if let Some((_, new_len)) = &basesystem_swap {
        let block = s.stub.cx.block_size() as u64;
        let free_now = s.stub.free_bytes()?;
        let reclaim = planned_reclaim_bytes(&s.stub, Role::Preboot, &pre_ops)?
            + planned_reclaim_bytes(&s.stub, Role::Recovery, &rec_ops)?
            + planned_reclaim_bytes(&s.stub, Role::System, &sys_ops)?;
        let dmg_path = format!("{vgid}/{}", firmware::BASESYSTEM);
        let old_bs_size = old_basesystem_size(&s.stub, &dmg_path);
        let avail_after = free_now
            .saturating_add(reclaim)
            .saturating_add(old_bs_size);
        let need_total = basesystem_space_needed(*new_len, block, old_bs_size);
        if avail_after < need_total {
            refuse!(
                "not enough free space for new BaseSystem ({} MB available after cleanup < {} MB needed)",
                avail_after >> 20,
                need_total >> 20
            );
        }
    }

    if !s.commit {
        if !pre_ops.is_empty() {
            edit::print_plan(Role::Preboot, "finalize-preboot", &pre_ops);
        }
        if !rec_ops.is_empty() {
            edit::print_plan(Role::Recovery, "finalize-recovery", &rec_ops);
        }
        if !sys_ops.is_empty() {
            edit::print_plan(Role::System, "finalize-system", &sys_ops);
        }
        if let Some((path, len)) = &basesystem_swap {
            println!(
                "would replace Recovery:/{vgid}/{} from {} ({} MB)",
                firmware::BASESYSTEM,
                path.display(),
                len >> 20
            );
        }
        println!("DRY-RUN ONLY: nothing written without --commit");
        return Ok(());
    }

    if !pre_ops.is_empty() {
        s.step(Role::Preboot, "inplace-finalize-preboot", pre_ops)?;
    }
    if !rec_ops.is_empty() {
        s.step(Role::Recovery, "inplace-finalize-recovery", rec_ops)?;
    }
    if !sys_ops.is_empty() {
        s.step(Role::System, "inplace-finalize-system", sys_ops)?;
    }

    if let Some((bs_path, new_len)) = basesystem_swap {
        let block = s.stub.cx.block_size() as u64;
        let new_blocks = new_len.div_ceil(block) * block;
        let dmg_path = format!("{vgid}/{}", firmware::BASESYSTEM);
        let free = s.stub.free_bytes()?;
        if free >= new_blocks + BASESYSTEM_HEADROOM + (32 << 20) {
            let tmp_next = format!("{dmg_path}{NEXT}");
            let mut stage_ops = Vec::new();
            remove_if_exists(&s.stub, Role::Recovery, &tmp_next, &mut stage_ops)?;
            stage_ops.push(Op::Write {
                path: tmp_next.clone(),
                content: Content::Stream {
                    len: new_len,
                    fill: stream_file_fill(bs_path.clone()),
                },
                mode: 0o644,
            });
            s.step(Role::Recovery, "inplace-basesystem-stage", stage_ops)?;
            let mut swap_ops = Vec::new();
            remove_if_exists(&s.stub, Role::Recovery, &dmg_path, &mut swap_ops)?;
            swap_ops.push(Op::Rename {
                from: tmp_next,
                to: dmg_path.clone(),
            });
            s.step(Role::Recovery, "inplace-basesystem-swap", swap_ops)?;
        } else {
            let old_bs_size = old_basesystem_size(&s.stub, &dmg_path);
            let avail_after = free.saturating_add(old_bs_size);
            let need_total = basesystem_space_needed(new_len, block, old_bs_size);
            if avail_after < need_total {
                refuse!(
                    "not enough free space for new BaseSystem ({} MB available < {} MB needed)",
                    avail_after >> 20,
                    need_total >> 20
                );
            }
            let mut rm_ops = Vec::new();
            remove_if_exists(&s.stub, Role::Recovery, &dmg_path, &mut rm_ops)?;
            if !rm_ops.is_empty() {
                s.step(Role::Recovery, "inplace-basesystem-remove-old", rm_ops)?;
            }
            let free_after = s.stub.free_bytes()?;
            if free_after < new_blocks + BASESYSTEM_HEADROOM {
                refuse!(
                    "not enough free space for new BaseSystem ({} MB free < {} MB needed)",
                    free_after >> 20,
                    (new_blocks + BASESYSTEM_HEADROOM) >> 20
                );
            }
            s.step(
                Role::Recovery,
                "inplace-basesystem-write",
                vec![Op::Write {
                    path: dmg_path.clone(),
                    content: Content::Stream {
                        len: new_len,
                        fill: stream_file_fill(bs_path.clone()),
                    },
                    mode: 0o644,
                }],
            )?;
        }
        let rec_vol = s.stub.volume(Role::Recovery)?;
        let Some(node) = stub::find(&rec_vol, &dmg_path)? else {
            return Err(Error::Verify("BaseSystem missing after finalize".into()));
        };
        if node.size != new_len {
            return Err(Error::Verify(format!(
                "BaseSystem size {} != expected {new_len}",
                node.size
            )));
        }
    }

    let _ = s.journal.close();
    println!(
        "OK: finalized {} ({}) stub; free space now {} MB.",
        target_ver,
        target_build,
        s.stub.free_bytes()? >> 20
    );
    Ok(())
}

fn find_rollback_build(stub: &Stub, vgid: &str) -> Result<String> {
    let prefix = "active.prev-";
    let prevs = find_prev_in_dir(
        stub,
        Role::Preboot,
        &format!("{vgid}/boot"),
        prefix,
        Some(false),
    )?;
    let [only] = prevs.as_slice() else {
        if prevs.is_empty() {
            refuse!("no Preboot boot/active.prev-* backup found to roll back to");
        }
        refuse!("multiple active.prev-* backups found; inspect Preboot/{vgid}/boot by hand");
    };
    let name = only.rsplit('/').next().unwrap_or(only);
    Ok(name[prefix.len()..].to_string())
}

fn rollback(s: &mut Session, args: &Args) -> Result<()> {
    let Some(isc_path) = s.isc.clone() else {
        refuse!("update-inplace --rollback needs --isc <iSCPreboot partition>");
    };
    let vgid = s.stub.vgid_text();
    let old_build = find_rollback_build(&s.stub, &vgid)?;
    let cur_active = boot::active(&s.stub, Role::Preboot)?
        .ok_or_else(|| Error::Refused("Preboot has no boot/active".into()))?;
    let old_active_bytes = s.stub.read(
        Role::Preboot,
        &format!("{vgid}/boot/active.prev-{old_build}"),
        4096,
    )?;
    let old_active = String::from_utf8_lossy(&old_active_bytes).trim().to_string();
    if old_active.is_empty() || old_active == cur_active {
        refuse!("backup active.prev-{old_build} does not point to a prior boot directory");
    }

    for role in [Role::Preboot, Role::Recovery] {
        let chk = boot::check_dir_for_prev_build(&s.stub, role, &old_active, &old_build)?;
        if !chk.named_by_ticket || !chk.mismatched.is_empty() {
            refuse!(
                "{}:/{vgid}/boot/{} is incomplete; cannot roll back",
                role.name(),
                short(&old_active)
            );
        }
    }
    let old_ticket = s.stub.read(
        Role::Preboot,
        &format!("{vgid}/boot/{old_active}/System/Library/Caches/apticket.der"),
        1 << 20,
    )?;

    let mut log_fn = |line: &str| println!("{line}");
    let mut isc_ro = Isc::open(&isc_path, false)?;
    let mut sep = SepPnon::open()?;
    let plan_inp = policy::Inputs {
        vgid: s.stub.vgid,
        manifest: &old_ticket,
        unlock: &[],
        volume_key: &[],
        password: &owner::SecretBytes::empty(),
        uid: 501,
    };
    policy::run_update(&mut sep, &mut isc_ro, &plan_inp, policy::Phase::Plan, &mut log_fn)?;
    drop(isc_ro);

    let bundle_rel = firmware::configured_restore_path(&s.stub)?;
    let bundle_path = format!("{vgid}/{bundle_rel}");
    let prev_bundle = format!("{bundle_path}.prev-{old_build}");
    let has_prev_bundle = s.stub.find(Role::Preboot, &prev_bundle)?.is_some();

    let mut pre_ops = vec![
        Op::Remove {
            path: format!("{vgid}/boot/active"),
        },
        Op::Rename {
            from: format!("{vgid}/boot/active.prev-{old_build}"),
            to: format!("{vgid}/boot/active"),
        },
        Op::Remove {
            path: format!("{vgid}/boot/{cur_active}"),
        },
    ];
    if has_prev_bundle {
        pre_ops.push(Op::Remove {
            path: bundle_path.clone(),
        });
        pre_ops.push(Op::Rename {
            from: prev_bundle,
            to: bundle_path,
        });
    }

    let mut rec_ops = Vec::new();
    if s.stub
        .find(Role::Recovery, &format!("{vgid}/boot/active.prev-{old_build}"))?
        .is_some()
    {
        rec_ops.push(Op::Remove {
            path: format!("{vgid}/boot/active"),
        });
        rec_ops.push(Op::Rename {
            from: format!("{vgid}/boot/active.prev-{old_build}"),
            to: format!("{vgid}/boot/active"),
        });
    } else {
        remove_if_exists(&s.stub, Role::Recovery, &format!("{vgid}/boot/active"), &mut rec_ops)?;
        rec_ops.push(Op::Write {
            path: format!("{vgid}/boot/active"),
            content: Content::Bytes(old_active.as_bytes().to_vec()),
            mode: 0o644,
        });
    }
    remove_if_exists(
        &s.stub,
        Role::Recovery,
        &format!("{vgid}/boot/{cur_active}"),
        &mut rec_ops,
    )?;

    let mut sys_ops = Vec::new();
    for tracked in [SV, PLATFORM, BOOTCACHES] {
        let prev = format!("{tracked}.prev-{old_build}");
        if s.stub.find(Role::System, &prev)?.is_some() {
            remove_if_exists(&s.stub, Role::System, tracked, &mut sys_ops)?;
            sys_ops.push(Op::Rename {
                from: prev,
                to: tracked.to_string(),
            });
        }
    }

    println!("\n=== aurora-stub update-inplace rollback plan ===");
    println!("  restore build: {old_build}");
    println!("  nsih:          {} -> {}", short(&cur_active), short(&old_active));

    if !s.commit {
        edit::print_plan(Role::Preboot, "rollback-preboot", &pre_ops);
        edit::print_plan(Role::Recovery, "rollback-recovery", &rec_ops);
        if !sys_ops.is_empty() {
            edit::print_plan(Role::System, "rollback-system", &sys_ops);
        }
        println!("DRY-RUN ONLY: nothing written without --commit");
        return Ok(());
    }

    let (password, unlock, volume_key, uid) = owner_inputs(args)?;
    let committed_lpnh = {
        let mut isc_rw = Isc::open(&isc_path, true)?;
        let commit_inp = policy::Inputs {
            vgid: s.stub.vgid,
            manifest: &old_ticket,
            unlock: &unlock,
            volume_key: &volume_key,
            password: &password,
            uid,
        };
        policy::run_update(
            &mut sep,
            &mut isc_rw,
            &commit_inp,
            policy::Phase::Commit,
            &mut log_fn,
        )?;
        boot::blessed_local_lpnh(&mut sep)?
    };
    drop(password);
    drop(sep);

    s.step(Role::Preboot, "inplace-rollback-preboot", pre_ops)?;
    s.step(Role::Recovery, "inplace-rollback-recovery", rec_ops)?;
    if !sys_ops.is_empty() {
        s.step(Role::System, "inplace-rollback-system", sys_ops)?;
    }
    let _ = s.journal.close();
    if let Some(enrolled) = boot::enrolled(&s.stub)? {
        verify_live_alignment(&s.stub, &isc_path, &old_active, &enrolled.coih, Some(&committed_lpnh))?;
    }
    println!("OK: rolled stub back to build {old_build} (nsih={}).", short(&old_active));
    Ok(())
}

fn check_fuos_alignment(
    payload_len: usize,
    uncompressed_len: Option<u64>,
    target_version: &str,
    coih: &str,
) -> Result<()> {
    let major = firmware::version_parts_or_zero(target_version)
        .first()
        .copied()
        .unwrap_or(0);
    let effective_len = uncompressed_len
        .filter(|&n| n > 0)
        .unwrap_or(payload_len as u64);
    let page = crate::m1n1::PAGE as u64;
    if major >= 26 && !effective_len.is_multiple_of(page) {
        let rem = effective_len % page;
        let size_desc = match uncompressed_len.filter(|&n| n > 0) {
            Some(u) => format!("{u} bytes uncompressed ({payload_len} bytes compressed), rem {rem}"),
            None => format!("{payload_len} bytes, rem {rem}"),
        };
        refuse!(
            "enrolled Stage 1 fuos ({}, {size_desc}) is not 16 KiB aligned; target firmware {target_version} refuses non-16 KiB-aligned custom boot objects. Run a one-time 1TR `kmutil configure-boot` enrollment of a 16 KiB-aligned Stage 1 before zero-1TR in-place upgrade to {target_version}",
            short(coih)
        );
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::hash::{hex, hex_upper, sha384};
    use crate::tss::BootLayout;
    use apfuse_core::jrec::ino;
    use apfuse_core::nx::NX_DEFAULT_BLOCK_SIZE;
    use apfuse_core::volume::VolumeRole;
    use apfuse_fs::Container;
    use apfuse_fs::device::FileDevice;
    use apfuse_fs::manage::{FormatOptions, VolumeOptions, create_volume, format_container};
    use apfuse_fs::ops::NewFile;
    use apfuse_fs::write::VolumeWriter;
    use std::sync::Arc;

    #[test]
    fn dir_ops_skips_boot_mkdir_when_present_and_adds_custom_kc() {
        let pb = tss::PersonalizedBoot {
            ticket: b"im4m".to_vec(),
            nsih: "A".repeat(96),
            ecid: 1,
            files: vec![("System/Library/Caches/apticket.der".into(), b"im4m".to_vec())],
            stitched_count: 0,
            raw_count: 0,
            layout: BootLayout::default(),
        };
        let vg = "11111111-2222-4333-8444-555555555555";
        let kc_rel = "System/Library/Caches/com.apple.kernelcaches/kernelcache.custom.ABC";
        let ops = pb.dir_ops(vg, true, true, &[(kc_rel, b"fuos-bytes")]);
        let rendered: Vec<String> = ops.iter().map(ToString::to_string).collect();
        assert!(!rendered.iter().any(|s| s == &format!("mkdir   /{vg}/boot")));
        assert!(!rendered.iter().any(|s| s.contains("boot/active")));
        assert!(rendered.iter().any(|s| s.contains(kc_rel)));
        assert!(rendered.iter().any(|s| s.contains("arm64eBaseSystem.dmg")));
    }

    fn format_test_stub(img: &Path, size: u64, vgid: [u8; 16]) -> ([u8; 16], u64, u64, u64) {
        let f = File::create(img).unwrap();
        f.set_len(size).unwrap();
        drop(f);
        let dev: Arc<dyn apfuse_fs::Device> = Arc::new(FileDevice::open(img, false).unwrap());
        let mut sys_opts = VolumeOptions::new("Omarchy");
        sys_opts.role = VolumeRole::SYSTEM;
        sys_opts.volume_group_id = Some(vgid);
        let mut cx = format_container(
            dev,
            FormatOptions {
                block_size: NX_DEFAULT_BLOCK_SIZE,
                block_count: None,
                uuid: None,
                max_file_systems: Some(4),
                initial_volume: Some(sys_opts),
            },
        )
        .unwrap();
        let sys_oid = cx.volume_slots()[0].1;
        let mut pre_opts = VolumeOptions::new("Preboot");
        pre_opts.role = VolumeRole::PREBOOT;
        pre_opts.volume_group_id = Some(vgid);
        let (pre_oid, cx2) = create_volume(&cx, pre_opts).unwrap();
        cx = cx2;
        let mut rec_opts = VolumeOptions::new("Recovery");
        rec_opts.role = VolumeRole::RECOVERY;
        rec_opts.volume_group_id = Some(vgid);
        let (rec_oid, cx3) = create_volume(&cx, rec_opts).unwrap();
        cx = cx3;
        let mut data_opts = VolumeOptions::new("Data");
        data_opts.role = VolumeRole::DATA;
        data_opts.volume_group_id = Some(vgid);
        let (_, cx4) = create_volume(&cx, data_opts).unwrap();
        (cx4.superblock().uuid, sys_oid, pre_oid, rec_oid)
    }

    fn ensure_vg_dir(img: &Path, oid: u64, vg: &str) {
        let cx = Arc::new(Container::open(Arc::new(FileDevice::open(img, false).unwrap())).unwrap());
        let mk_attrs = NewFile { mode: 0o040755, uid: 0, gid: 0, rdev: 0 };
        let (mut w, mut txn) = VolumeWriter::begin(&cx, oid).unwrap();
        w.create(&mut txn, ino::ROOT_DIR, vg.as_bytes(), mk_attrs).unwrap();
        let (o, p) = w.finish(&mut txn).unwrap();
        txn.container_omap_put(o, p).unwrap();
        txn.commit().unwrap();
    }

    #[test]
    fn finalize_cleans_old_generations_and_swaps_basesystem() {
        let dir = std::env::temp_dir().join(format!("aurora-stub-inplace-{}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).unwrap();
        let img = dir.join("stub.img");
        let dmg = dir.join("basesystem.dmg");

        // Synthetic UDIF with koly trailer.
        let mut dmg_bytes = vec![0x5Au8; 64 << 10];
        let tail_start = dmg_bytes.len() - 512;
        dmg_bytes[tail_start..tail_start + 4].copy_from_slice(b"koly");
        fs::write(&dmg, &dmg_bytes).unwrap();

        let vgid = crate::stub::parse_uuid("11111111-2222-4333-8444-555555555555").unwrap();
        let (cuuid, _, _, _) = format_test_stub(&img, 64 << 20, vgid);

        let mk_attrs = |mode| NewFile { mode, uid: 0, gid: 0, rdev: 0 };
        let vg = "11111111-2222-4333-8444-555555555555";
        let active_nsih = "AA".repeat(48);
        let old_nsih = "BB".repeat(48);

        // Populate System with Version + .prev-OLD backup + disabled IAPhysicalMedia.
        {
            let cx = Arc::new(Container::open(Arc::new(FileDevice::open(&img, false).unwrap())).unwrap());
            let oid = cx.volume_slots()[0].1;
            let (mut w, mut txn) = VolumeWriter::begin(&cx, oid).unwrap();
            let root = ino::ROOT_DIR;
            let sys_d = w.create(&mut txn, root, b"System", mk_attrs(0o040755)).unwrap();
            let lib_d = w.create(&mut txn, sys_d, b"Library", mk_attrs(0o040755)).unwrap();
            let cs_d = w.create(&mut txn, lib_d, b"CoreServices", mk_attrs(0o040755)).unwrap();
            let sv_xml = b"<?xml version=\"1.0\"?><plist version=\"1.0\"><dict><key>ProductVersion</key><string>27.2</string><key>ProductBuildVersion</key><string>26B123</string></dict></plist>";
            let sv = w.create(&mut txn, cs_d, b"SystemVersion.plist", mk_attrs(0o100644)).unwrap();
            w.write_at(&mut txn, sv, 0, sv_xml).unwrap();
            let svp = w.create(&mut txn, cs_d, b"SystemVersion.plist.prev-23J220", mk_attrs(0o100644)).unwrap();
            w.write_at(&mut txn, svp, 0, b"old").unwrap();
            let iap = w.create(&mut txn, root, b"IAPhysicalMedia-disabled.plist", mk_attrs(0o100644)).unwrap();
            let iap_xml = b"<?xml version=\"1.0\"?><plist version=\"1.0\"><dict><key>AppName</key><string>Finish Installation.app</string></dict></plist>";
            w.write_at(&mut txn, iap, 0, iap_xml).unwrap();
            let (o, p) = w.finish(&mut txn).unwrap();
            txn.container_omap_put(o, p).unwrap();
            txn.commit().unwrap();
        }
        // Populate Preboot with active + old boot dir + enrolled fuos + Restore.prev.
        {
            let cx = Arc::new(Container::open(Arc::new(FileDevice::open(&img, false).unwrap())).unwrap());
            let oid = cx.volume_slots()[1].1;
            let (mut w, mut txn) = VolumeWriter::begin(&cx, oid).unwrap();
            let vg_d = w.create(&mut txn, ino::ROOT_DIR, vg.as_bytes(), mk_attrs(0o040755)).unwrap();
            let boot_d = w.create(&mut txn, vg_d, b"boot", mk_attrs(0o040755)).unwrap();
            let act_f = w.create(&mut txn, boot_d, b"active", mk_attrs(0o100644)).unwrap();
            w.write_at(&mut txn, act_f, 0, active_nsih.as_bytes()).unwrap();
            let actp = w.create(&mut txn, boot_d, b"active.prev-23J220", mk_attrs(0o100644)).unwrap();
            w.write_at(&mut txn, actp, 0, old_nsih.as_bytes()).unwrap();
            let _old_d = w.create(&mut txn, boot_d, old_nsih.as_bytes(), mk_attrs(0o040755)).unwrap();
            let act_d = w.create(&mut txn, boot_d, active_nsih.as_bytes(), mk_attrs(0o040755)).unwrap();
            let s_d = w.create(&mut txn, act_d, b"System", mk_attrs(0o040755)).unwrap();
            let l_d = w.create(&mut txn, s_d, b"Library", mk_attrs(0o040755)).unwrap();
            let c_d = w.create(&mut txn, l_d, b"Caches", mk_attrs(0o040755)).unwrap();
            let k_d = w.create(&mut txn, c_d, b"com.apple.kernelcaches", mk_attrs(0o040755)).unwrap();
            let im4p = der_seq(vec![b"\x16\x04IM4P".to_vec(), b"\x16\x04fuos".to_vec(), b"\x16\x03tag".to_vec(), b"\x04\x04body".to_vec()]);
            let h = sha384(&im4p);
            let im4m = make_test_fuos_im4m(&h);
            let coih = hex_upper(&sha384(&im4m));
            let img4 = der_seq(vec![b"\x16\x04IMG4".to_vec(), im4p, der_tagged(0, im4m)]);
            let kc_f = w.create(&mut txn, k_d, format!("kernelcache.custom.{coih}").as_bytes(), mk_attrs(0o100644)).unwrap();
            w.write_at(&mut txn, kc_f, 0, &img4).unwrap();
            let _rest = w.create(&mut txn, vg_d, b"Restore", mk_attrs(0o040755)).unwrap();
            let _restp = w.create(&mut txn, vg_d, b"Restore.prev-23J220", mk_attrs(0o040755)).unwrap();
            let (o, p) = w.finish(&mut txn).unwrap();
            txn.container_omap_put(o, p).unwrap();
            txn.commit().unwrap();
        }
        // Populate Recovery with active + old + old BaseSystem.
        {
            let cx = Arc::new(Container::open(Arc::new(FileDevice::open(&img, false).unwrap())).unwrap());
            let oid = cx.volume_slots()[2].1;
            let (mut w, mut txn) = VolumeWriter::begin(&cx, oid).unwrap();
            let vg_d = w.create(&mut txn, ino::ROOT_DIR, vg.as_bytes(), mk_attrs(0o040755)).unwrap();
            let boot_d = w.create(&mut txn, vg_d, b"boot", mk_attrs(0o040755)).unwrap();
            let act_f = w.create(&mut txn, boot_d, b"active", mk_attrs(0o100644)).unwrap();
            w.write_at(&mut txn, act_f, 0, active_nsih.as_bytes()).unwrap();
            let _old_d = w.create(&mut txn, boot_d, old_nsih.as_bytes(), mk_attrs(0o040755)).unwrap();
            let _act_d = w.create(&mut txn, boot_d, active_nsih.as_bytes(), mk_attrs(0o040755)).unwrap();
            let usr_d = w.create(&mut txn, vg_d, b"usr", mk_attrs(0o040755)).unwrap();
            let st_d = w.create(&mut txn, usr_d, b"standalone", mk_attrs(0o040755)).unwrap();
            let fw_d = w.create(&mut txn, st_d, b"firmware", mk_attrs(0o040755)).unwrap();
            let bs_f = w.create(&mut txn, fw_d, b"arm64eBaseSystem.dmg", mk_attrs(0o100644)).unwrap();
            w.write_at(&mut txn, bs_f, 0, b"old-dmg").unwrap();
            let (o, p) = w.finish(&mut txn).unwrap();
            txn.container_omap_put(o, p).unwrap();
            txn.commit().unwrap();
        }

        let jpath = dir.join("j.journal");
        let mut sess = Session::open(
            crate::session::Options {
                device: img.clone(),
                container: Some(cuuid),
                journal: Some(jpath),
                isc: None,
                commit: true,
            },
            true,
        )
        .unwrap();
        let args = Args {
            mode: Mode::Finalize,
            ipsw: None,
            apticket: None,
            basesystem: Some(dmg.clone()),
            force: true,
            owner_container: None,
            owner_mount: None,
            owner: None,
            uid: None,
            password_fd: None,
        };
        run(&mut sess, &args).unwrap();

        assert_eq!(boot::dirs(&sess.stub, Role::Preboot).unwrap(), vec![active_nsih.clone()]);
        assert_eq!(boot::dirs(&sess.stub, Role::Recovery).unwrap(), vec![active_nsih]);
        assert!(sess.stub.find(Role::Preboot, &format!("{vg}/Restore.prev-23J220")).unwrap().is_none());
        assert!(sess.stub.find(Role::Preboot, &format!("{vg}/boot/active.prev-23J220")).unwrap().is_none());
        assert!(sess.stub.find(Role::System, &format!("{SV}.prev-23J220")).unwrap().is_none());
        let rec_vol = sess.stub.volume(Role::Recovery).unwrap();
        let bs_node = stub::find(&rec_vol, &format!("{vg}/{}", firmware::BASESYSTEM)).unwrap().unwrap();
        assert_eq!(bs_node.size, dmg_bytes.len() as u64);
        assert_eq!(hex(&stub::sha256_of(&rec_vol, &bs_node).unwrap()), hex(&sha256(&dmg_bytes)));
        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn replace_or_insert_restore_ticket_updates_global_in_place() {
        let mut bundle = vec![
            firmware::Item::File("RestoreVersion.plist".into(), b"rv".to_vec()),
            firmware::Item::File("apticket.j516cap.im4m".into(), b"old-global".to_vec()),
        ];
        replace_or_insert_restore_ticket(&mut bundle, "j516cap", b"new-global".to_vec());
        assert_eq!(bundle.len(), 2);
        match &bundle[1] {
            firmware::Item::File(name, data) => {
                assert_eq!(name, "apticket.j516cap.im4m");
                assert_eq!(data, b"new-global");
            }
            _ => panic!("expected file"),
        }

        let mut empty = Vec::new();
        replace_or_insert_restore_ticket(&mut empty, "j516cap", b"inserted".to_vec());
        assert_eq!(empty.len(), 1);
    }

    #[test]
    fn verify_live_alignment_uses_blessed_generation_and_refuses_ambiguous_without_sep() {
        use crate::image4::tests::{im4m, im4p, img4, octets};

        let dir = std::env::temp_dir().join(format!("aurora-stub-align-{}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).unwrap();
        let stub_img = dir.join("stub.img");
        let isc_img = dir.join("isc.img");
        let vgid = crate::stub::parse_uuid("11111111-2222-4333-8444-555555555555").unwrap();
        let (_, _, pre_oid, rec_oid) = format_test_stub(&stub_img, 16 << 20, vgid);
        {
            let f = File::create(&isc_img).unwrap();
            f.set_len(16 << 20).unwrap();
        }
        let vg = "11111111-2222-4333-8444-555555555555";
        let mk_attrs = |mode| NewFile { mode, uid: 0, gid: 0, rdev: 0 };

        let new_nsih = "60".repeat(48);
        let lp_live = "11".repeat(48);
        let lp_stale = "FF".repeat(48);

        let fuos_im4p = im4p(b"fuos", b"stage1-payload");
        let fuos_im4m = make_test_fuos_im4m(&sha384(&fuos_im4p));
        let coih_bytes = sha384(&fuos_im4m);
        let coih = hex_upper(&coih_bytes);
        let fuos_img4 = img4(&fuos_im4p, &fuos_im4m);

        for (oid, write_kc) in [(pre_oid, true), (rec_oid, false)] {
            let stub_cx = Arc::new(Container::open(Arc::new(FileDevice::open(&stub_img, false).unwrap())).unwrap());
            let (mut w, mut txn) = VolumeWriter::begin(&stub_cx, oid).unwrap();
            let vg_d = w.create(&mut txn, ino::ROOT_DIR, vg.as_bytes(), mk_attrs(0o040755)).unwrap();
            let boot_d = w.create(&mut txn, vg_d, b"boot", mk_attrs(0o040755)).unwrap();
            let act_f = w.create(&mut txn, boot_d, b"active", mk_attrs(0o100644)).unwrap();
            w.write_at(&mut txn, act_f, 0, new_nsih.as_bytes()).unwrap();
            let dir_d = w.create(&mut txn, boot_d, new_nsih.as_bytes(), mk_attrs(0o040755)).unwrap();
            if write_kc {
                let s_d = w.create(&mut txn, dir_d, b"System", mk_attrs(0o040755)).unwrap();
                let l_d = w.create(&mut txn, s_d, b"Library", mk_attrs(0o040755)).unwrap();
                let c_d = w.create(&mut txn, l_d, b"Caches", mk_attrs(0o040755)).unwrap();
                let k_d = w.create(&mut txn, c_d, b"com.apple.kernelcaches", mk_attrs(0o040755)).unwrap();
                let kc_f = w
                    .create(&mut txn, k_d, format!("kernelcache.custom.{coih}").as_bytes(), mk_attrs(0o100644))
                    .unwrap();
                w.write_at(&mut txn, kc_f, 0, &fuos_img4).unwrap();
            }
            let (o, p) = w.finish(&mut txn).unwrap();
            txn.container_omap_put(o, p).unwrap();
            txn.commit().unwrap();
        }

        let isc_cx = {
            let dev: Arc<dyn apfuse_fs::Device> = Arc::new(FileDevice::open(&isc_img, false).unwrap());
            let mut pre = VolumeOptions::new("iSCPreboot");
            pre.role = VolumeRole::PREBOOT;
            let cx = format_container(
                dev,
                FormatOptions {
                    block_size: NX_DEFAULT_BLOCK_SIZE,
                    block_count: None,
                    uuid: None,
                    max_file_systems: Some(4),
                    initial_volume: Some(pre),
                },
            )
            .unwrap();
            let mut xart = VolumeOptions::new("xART");
            xart.role = VolumeRole::XART;
            create_volume(&cx, xart).unwrap().1
        };
        let mut new_nsih_raw = [0u8; 48];
        new_nsih_raw.fill(0x60);
        let mut old_nsih_raw = [0u8; 48];
        old_nsih_raw.fill(0xB2);
        let pol_new = img4(
            &im4p(b"lpol", b"body"),
            &im4m(&[(b"nsih", octets(&new_nsih_raw)), (b"coih", octets(&coih_bytes))], &[]),
        );
        let pol_old = img4(
            &im4p(b"lpol", b"body"),
            &im4m(&[(b"nsih", octets(&old_nsih_raw)), (b"coih", octets(&coih_bytes))], &[]),
        );
        {
            let oid = isc_cx.volume_slots()[0].1;
            let (mut w, mut txn) = VolumeWriter::begin(&isc_cx, oid).unwrap();
            let vg_d = w.create(&mut txn, ino::ROOT_DIR, vg.as_bytes(), mk_attrs(0o040755)).unwrap();
            let lp_d = w.create(&mut txn, vg_d, b"LocalPolicy", mk_attrs(0o040755)).unwrap();
            for (name, bytes) in [
                (format!("{lp_live}.img4"), &pol_new),
                (format!("{lp_live}.recovery.img4"), &pol_new),
                (format!("{lp_stale}.img4"), &pol_old),
                (format!("{lp_stale}.recovery.img4"), &pol_old),
            ] {
                let f_id = w.create(&mut txn, lp_d, name.as_bytes(), mk_attrs(0o100644)).unwrap();
                w.write_at(&mut txn, f_id, 0, bytes).unwrap();
            }
            let (o, p) = w.finish(&mut txn).unwrap();
            txn.container_omap_put(o, p).unwrap();
            txn.commit().unwrap();
        }
        drop(isc_cx);

        let stub = Stub::open(Arc::new(FileDevice::open(&stub_img, true).unwrap())).unwrap();
        verify_live_alignment(&stub, &isc_img, &new_nsih, &coih, Some(&lp_live)).unwrap();
        let err = verify_live_alignment(&stub, &isc_img, &new_nsih, &coih, Some(&lp_stale)).unwrap_err();
        assert!(err.to_string().contains("nsih mismatch"), "got {err}");
        let amb = verify_live_alignment(&stub, &isc_img, &new_nsih, &coih, None).unwrap_err();
        assert!(amb.to_string().contains("multiple LocalPolicy generations"), "got {amb}");
        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn finalize_refuses_basesystem_before_deleting_anything_when_space_insufficient() {
        let dir = std::env::temp_dir().join(format!("aurora-stub-space-{}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).unwrap();
        let img = dir.join("stub.img");
        let dmg = dir.join("huge_basesystem.dmg");

        {
            use std::io::{Seek, SeekFrom, Write};
            let mut df = File::create(&dmg).unwrap();
            let total = 60u64 << 20;
            df.set_len(total).unwrap();
            df.seek(SeekFrom::Start(total - 512)).unwrap();
            df.write_all(b"koly").unwrap();
        }

        let vgid = crate::stub::parse_uuid("11111111-2222-4333-8444-555555555555").unwrap();
        let (cuuid, _, _, _) = format_test_stub(&img, 32 << 20, vgid);
        let mk_attrs = |mode| NewFile { mode, uid: 0, gid: 0, rdev: 0 };
        let vg = "11111111-2222-4333-8444-555555555555";
        let active_nsih = "AA".repeat(48);
        {
            let cx = Arc::new(Container::open(Arc::new(FileDevice::open(&img, false).unwrap())).unwrap());
            let oid = cx.volume_slots()[0].1;
            let (mut w, mut txn) = VolumeWriter::begin(&cx, oid).unwrap();
            let sys_d = w.create(&mut txn, ino::ROOT_DIR, b"System", mk_attrs(0o040755)).unwrap();
            let lib_d = w.create(&mut txn, sys_d, b"Library", mk_attrs(0o040755)).unwrap();
            let cs_d = w.create(&mut txn, lib_d, b"CoreServices", mk_attrs(0o040755)).unwrap();
            let sv_xml = b"<?xml version=\"1.0\"?><plist version=\"1.0\"><dict><key>ProductVersion</key><string>27.2</string><key>ProductBuildVersion</key><string>26B123</string></dict></plist>";
            let sv = w.create(&mut txn, cs_d, b"SystemVersion.plist", mk_attrs(0o100644)).unwrap();
            w.write_at(&mut txn, sv, 0, sv_xml).unwrap();
            let iap = w.create(&mut txn, ino::ROOT_DIR, b"IAPhysicalMedia-disabled.plist", mk_attrs(0o100644)).unwrap();
            w.write_at(&mut txn, iap, 0, b"<plist version=\"1.0\"><dict/></plist>").unwrap();
            let (o, p) = w.finish(&mut txn).unwrap();
            txn.container_omap_put(o, p).unwrap();
            txn.commit().unwrap();
        }
        {
            let cx = Arc::new(Container::open(Arc::new(FileDevice::open(&img, false).unwrap())).unwrap());
            let oid = cx.volume_slots()[1].1;
            let (mut w, mut txn) = VolumeWriter::begin(&cx, oid).unwrap();
            let vg_d = w.create(&mut txn, ino::ROOT_DIR, vg.as_bytes(), mk_attrs(0o040755)).unwrap();
            let boot_d = w.create(&mut txn, vg_d, b"boot", mk_attrs(0o040755)).unwrap();
            let act_f = w.create(&mut txn, boot_d, b"active", mk_attrs(0o100644)).unwrap();
            w.write_at(&mut txn, act_f, 0, active_nsih.as_bytes()).unwrap();
            let actp = w.create(&mut txn, boot_d, b"active.prev-23J220", mk_attrs(0o100644)).unwrap();
            w.write_at(&mut txn, actp, 0, b"prev").unwrap();
            let act_d = w.create(&mut txn, boot_d, active_nsih.as_bytes(), mk_attrs(0o040755)).unwrap();
            let s_d = w.create(&mut txn, act_d, b"System", mk_attrs(0o040755)).unwrap();
            let l_d = w.create(&mut txn, s_d, b"Library", mk_attrs(0o040755)).unwrap();
            let c_d = w.create(&mut txn, l_d, b"Caches", mk_attrs(0o040755)).unwrap();
            let k_d = w.create(&mut txn, c_d, b"com.apple.kernelcaches", mk_attrs(0o040755)).unwrap();
            let im4p = der_seq(vec![b"\x16\x04IM4P".to_vec(), b"\x16\x04fuos".to_vec(), b"\x16\x03tag".to_vec(), b"\x04\x04body".to_vec()]);
            let im4m = make_test_fuos_im4m(&sha384(&im4p));
            let coih = hex_upper(&sha384(&im4m));
            let kc_img4 = der_seq(vec![b"\x16\x04IMG4".to_vec(), im4p, der_tagged(0, im4m)]);
            let kc_f = w.create(&mut txn, k_d, format!("kernelcache.custom.{coih}").as_bytes(), mk_attrs(0o100644)).unwrap();
            w.write_at(&mut txn, kc_f, 0, &kc_img4).unwrap();
            let (o, p) = w.finish(&mut txn).unwrap();
            txn.container_omap_put(o, p).unwrap();
            txn.commit().unwrap();
        }
        {
            let cx = Arc::new(Container::open(Arc::new(FileDevice::open(&img, false).unwrap())).unwrap());
            let oid = cx.volume_slots()[2].1;
            let (mut w, mut txn) = VolumeWriter::begin(&cx, oid).unwrap();
            let vg_d = w.create(&mut txn, ino::ROOT_DIR, vg.as_bytes(), mk_attrs(0o040755)).unwrap();
            let boot_d = w.create(&mut txn, vg_d, b"boot", mk_attrs(0o040755)).unwrap();
            let act_f = w.create(&mut txn, boot_d, b"active", mk_attrs(0o100644)).unwrap();
            w.write_at(&mut txn, act_f, 0, active_nsih.as_bytes()).unwrap();
            let usr_d = w.create(&mut txn, vg_d, b"usr", mk_attrs(0o040755)).unwrap();
            let st_d = w.create(&mut txn, usr_d, b"standalone", mk_attrs(0o040755)).unwrap();
            let fw_d = w.create(&mut txn, st_d, b"firmware", mk_attrs(0o040755)).unwrap();
            let bs_f = w.create(&mut txn, fw_d, b"arm64eBaseSystem.dmg", mk_attrs(0o100644)).unwrap();
            w.write_at(&mut txn, bs_f, 0, b"existing-basesystem").unwrap();
            let (o, p) = w.finish(&mut txn).unwrap();
            txn.container_omap_put(o, p).unwrap();
            txn.commit().unwrap();
        }

        let jpath = dir.join("j.journal");
        let args = Args {
            mode: Mode::Finalize,
            ipsw: None,
            apticket: None,
            basesystem: Some(dmg),
            force: true,
            owner_container: None,
            owner_mount: None,
            owner: None,
            uid: None,
            password_fd: None,
        };
        for commit in [false, true] {
            let mut sess = Session::open(
                crate::session::Options {
                    device: img.clone(),
                    container: Some(cuuid),
                    journal: Some(jpath.clone()),
                    isc: None,
                    commit,
                },
                commit,
            )
            .unwrap();
            let err = run(&mut sess, &args).unwrap_err();
            assert!(err.to_string().contains("not enough free space"), "got {err}");
            assert!(sess.stub.find(Role::Recovery, &format!("{vg}/{}", firmware::BASESYSTEM)).unwrap().is_some());
            assert!(sess.stub.find(Role::Preboot, &format!("{vg}/boot/active.prev-23J220")).unwrap().is_some());
            assert!(!jpath.exists());
        }
        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn rollback_check_dir_uses_prev_bootcaches_plist() {
        use crate::image4::tests::{im4m, octets};

        let dir = std::env::temp_dir().join(format!("aurora-stub-prevbc-{}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).unwrap();
        let img = dir.join("stub.img");
        let vgid = crate::stub::parse_uuid("11111111-2222-4333-8444-555555555555").unwrap();
        let (_, sys_oid, pre_oid, rec_oid) = format_test_stub(&img, 16 << 20, vgid);
        let vg = "11111111-2222-4333-8444-555555555555";
        let mk_attrs = |mode| NewFile { mode, uid: 0, gid: 0, rdev: 0 };

        ensure_vg_dir(&img, rec_oid, vg);
        let new_bc = b"<?xml version=\"1.0\"?><plist version=\"1.0\"><dict/></plist>";
        let old_bc = b"<?xml version=\"1.0\"?><plist version=\"1.0\"><dict><key>bless2</key><dict><key>BootObjects</key><dict><key>OldBlob</key><dict><key>DestinationPath</key><string>./usr/standalone/firmware/old_extra.bin</string><key>ManifestRule</key><integer>0</integer></dict></dict></dict></dict></plist>";
        {
            let cx = Arc::new(Container::open(Arc::new(FileDevice::open(&img, false).unwrap())).unwrap());
            let (mut w, mut txn) = VolumeWriter::begin(&cx, sys_oid).unwrap();
            let usr_d = w.create(&mut txn, ino::ROOT_DIR, b"usr", mk_attrs(0o040755)).unwrap();
            let st_d = w.create(&mut txn, usr_d, b"standalone", mk_attrs(0o040755)).unwrap();
            let cur = w.create(&mut txn, st_d, b"bootcaches.plist", mk_attrs(0o100644)).unwrap();
            w.write_at(&mut txn, cur, 0, new_bc).unwrap();
            let prev = w.create(&mut txn, st_d, b"bootcaches.plist.prev-23J220", mk_attrs(0o100644)).unwrap();
            w.write_at(&mut txn, prev, 0, old_bc).unwrap();
            let (o, p) = w.finish(&mut txn).unwrap();
            txn.container_omap_put(o, p).unwrap();
            txn.commit().unwrap();
        }
        let ticket = im4m(&[(b"BNCH", octets(&[1; 32]))], &[]);
        let old_nsih = hex_upper(&sha384(&ticket));
        {
            let cx = Arc::new(Container::open(Arc::new(FileDevice::open(&img, false).unwrap())).unwrap());
            let (mut w, mut txn) = VolumeWriter::begin(&cx, pre_oid).unwrap();
            let vg_d = w.create(&mut txn, ino::ROOT_DIR, vg.as_bytes(), mk_attrs(0o040755)).unwrap();
            let boot_d = w.create(&mut txn, vg_d, b"boot", mk_attrs(0o040755)).unwrap();
            let dir_d = w.create(&mut txn, boot_d, old_nsih.as_bytes(), mk_attrs(0o040755)).unwrap();
            let s_d = w.create(&mut txn, dir_d, b"System", mk_attrs(0o040755)).unwrap();
            let l_d = w.create(&mut txn, s_d, b"Library", mk_attrs(0o040755)).unwrap();
            let c_d = w.create(&mut txn, l_d, b"Caches", mk_attrs(0o040755)).unwrap();
            let tf = w.create(&mut txn, c_d, b"apticket.der", mk_attrs(0o100644)).unwrap();
            w.write_at(&mut txn, tf, 0, &ticket).unwrap();
            let u_d = w.create(&mut txn, dir_d, b"usr", mk_attrs(0o040755)).unwrap();
            let st_d = w.create(&mut txn, u_d, b"standalone", mk_attrs(0o040755)).unwrap();
            let fw_d = w.create(&mut txn, st_d, b"firmware", mk_attrs(0o040755)).unwrap();
            let bf = w.create(&mut txn, fw_d, b"old_extra.bin", mk_attrs(0o100644)).unwrap();
            w.write_at(&mut txn, bf, 0, b"raw-blob").unwrap();
            let (o, p) = w.finish(&mut txn).unwrap();
            txn.container_omap_put(o, p).unwrap();
            txn.commit().unwrap();
        }

        let stub = Stub::open(Arc::new(FileDevice::open(&img, true).unwrap())).unwrap();
        let bad = boot::check_dir(&stub, Role::Preboot, &old_nsih).unwrap();
        assert!(!bad.mismatched.is_empty());
        let ok = boot::check_dir_for_prev_build(&stub, Role::Preboot, &old_nsih, "23J220").unwrap();
        assert!(ok.named_by_ticket);
        assert!(ok.mismatched.is_empty(), "{:?}", ok.mismatched);
        assert_eq!(ok.raw_objects, 1);
        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn sequential_prev_pruning_keeps_single_rollback_build() {
        let dir = std::env::temp_dir().join(format!("aurora-stub-seqprev-{}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).unwrap();
        let img = dir.join("stub.img");
        let vgid = crate::stub::parse_uuid("11111111-2222-4333-8444-555555555555").unwrap();
        let (cuuid, _, pre_oid, rec_oid) = format_test_stub(&img, 16 << 20, vgid);
        let vg = "11111111-2222-4333-8444-555555555555";
        let mk_attrs = |mode| NewFile { mode, uid: 0, gid: 0, rdev: 0 };
        ensure_vg_dir(&img, rec_oid, vg);
        {
            let cx = Arc::new(Container::open(Arc::new(FileDevice::open(&img, false).unwrap())).unwrap());
            let (mut w, mut txn) = VolumeWriter::begin(&cx, pre_oid).unwrap();
            let vg_d = w.create(&mut txn, ino::ROOT_DIR, vg.as_bytes(), mk_attrs(0o040755)).unwrap();
            let boot_d = w.create(&mut txn, vg_d, b"boot", mk_attrs(0o040755)).unwrap();
            for (name, data) in [
                ("active", b"CUR".as_slice()),
                ("active.prev-23J220", b"OLD1".as_slice()),
                ("active.prev-26B123", b"OLD2".as_slice()),
            ] {
                let fid = w.create(&mut txn, boot_d, name.as_bytes(), mk_attrs(0o100644)).unwrap();
                w.write_at(&mut txn, fid, 0, data).unwrap();
            }
            let (o, p) = w.finish(&mut txn).unwrap();
            txn.container_omap_put(o, p).unwrap();
            txn.commit().unwrap();
        }
        let mut sess = Session::open(
            crate::session::Options {
                device: img.clone(),
                container: Some(cuuid),
                journal: Some(dir.join("j.journal")),
                isc: None,
                commit: true,
            },
            true,
        )
        .unwrap();
        let mut ops = Vec::new();
        backup_and_replace_file(
            &sess.stub,
            Role::Preboot,
            &format!("{vg}/boot/active"),
            &format!("{vg}/boot/active.prev-26C100"),
            b"NEW".to_vec(),
            &mut ops,
        )
        .unwrap();
        sess.step(Role::Preboot, "test-seq-prev", ops).unwrap();
        assert_eq!(find_rollback_build(&sess.stub, vg).unwrap(), "26C100");
        let _ = fs::remove_dir_all(&dir);
    }

    fn der_tlv(tag: &[u8], body: &[u8]) -> Vec<u8> {
        let mut out = tag.to_vec();
        if body.len() < 128 {
            out.push(body.len() as u8);
        } else if body.len() <= 0xff {
            out.push(0x81);
            out.push(body.len() as u8);
        } else {
            out.push(0x82);
            out.extend_from_slice(&(body.len() as u16).to_be_bytes());
        }
        out.extend_from_slice(body);
        out
    }
    fn der_seq(items: Vec<Vec<u8>>) -> Vec<u8> {
        der_tlv(&[0x30], &items.concat())
    }
    fn der_set(items: Vec<Vec<u8>>) -> Vec<u8> {
        der_tlv(&[0x31], &items.concat())
    }
    fn der_tagged(n: u8, inner: Vec<u8>) -> Vec<u8> {
        der_tlv(&[0xa0 | n], &inner)
    }
    fn der_tagged_raw(tag: u32, inner: &[u8]) -> Vec<u8> {
        if tag < 31 {
            der_tlv(&[0xa0 | tag as u8], inner)
        } else {
            // Private constructed tag (Image4 property tag 4CC as base-128).
            let mut hdr = vec![0xffu8];
            let mut chunks = Vec::new();
            let mut v = tag;
            chunks.push((v & 0x7f) as u8);
            v >>= 7;
            while v > 0 {
                chunks.push(((v & 0x7f) as u8) | 0x80);
                v >>= 7;
            }
            chunks.reverse();
            hdr.extend_from_slice(&chunks);
            der_tlv(&hdr, inner)
        }
    }
    fn make_test_fuos_im4m(im4p_hash: &[u8; 48]) -> Vec<u8> {
        let dgst_prop = der_tagged_raw(
            u32::from_be_bytes(*b"DGST"),
            &der_seq(vec![b"\x16\x04DGST".to_vec(), der_tlv(&[0x04], im4p_hash)]),
        );
        let fuos_obj = der_tagged_raw(
            u32::from_be_bytes(*b"fuos"),
            &der_seq(vec![b"\x16\x04fuos".to_vec(), der_set(vec![dgst_prop])]),
        );
        let manb = der_tagged_raw(
            u32::from_be_bytes(*b"MANB"),
            &der_seq(vec![b"\x16\x04MANB".to_vec(), der_set(vec![fuos_obj])]),
        );
        der_seq(vec![
            b"\x16\x04IM4M".to_vec(),
            b"\x02\x01\x00".to_vec(),
            der_set(vec![manb]),
            der_tlv(&[0x04], &[0u8; 4]),
            der_seq(vec![]),
        ])
    }

    #[test]
    fn check_fuos_alignment_refuses_unaligned_for_mboot_26_plus() {
        let err = check_fuos_alignment(1_163_400, None, "27.2", &"AA11BB22".repeat(12)).unwrap_err();
        let msg = err.to_string();
        assert!(msg.contains("not 16 KiB aligned"), "{msg}");
        assert!(msg.contains("1163400 bytes"), "{msg}");
        assert!(msg.contains("kmutil configure-boot"), "{msg}");
        assert!(check_fuos_alignment(1_163_400, None, "26.2", &"AA11BB22".repeat(12)).is_err());

        let comp_err = check_fuos_alignment(702_738, Some(1_163_400), "27.2", &"AA11BB22".repeat(12))
            .unwrap_err()
            .to_string();
        assert!(comp_err.contains("1163400 bytes uncompressed (702738 bytes compressed)"), "{comp_err}");
    }

    #[test]
    fn check_fuos_alignment_allows_aligned_and_pre_26() {
        check_fuos_alignment(1_474_560, None, "27.2", &"CC33DD44".repeat(12))
            .expect("16 KiB aligned raw Stage 1 is accepted for 27.2");
        check_fuos_alignment(702_738, Some(153_190_400), "27.2", &"CC33DD44".repeat(12))
            .expect("compressed Stage 1 with 16 KiB aligned uncompressed size is accepted for 27.2");
        check_fuos_alignment(1_163_400, None, "14.8.3", &"AA11BB22".repeat(12))
            .expect("pre-26 iBoot does not require 16 KiB fuos alignment");
    }
}
