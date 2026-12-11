// SPDX-License-Identifier: MIT OR GPL-2.0-only
//! `create`: create a new Aurora boot stub container from nothing, from Linux.
//!
//! Formats an APFS container on a blank partition or image, creates the four
//! stub volumes (Data and System in one volume group with
//! `VOLGRP_SYSTEM_INO_SPACE`, plus Preboot and Recovery), writes the verified
//! Restore bundle into Preboot, personalizes the stub's firmware from Linux via
//! Apple's TSS (or a pre-fetched `--apticket`) to materialize
//! `Preboot/<vgid>/boot/<nsih>`, `Recovery/<vgid>/boot/<nsih>`, and
//! `boot/active`, writes the paired BaseSystem into Recovery, and populates the
//! armed System volume skeleton (version/support plists, `bootcaches.plist`,
//! `/Restore` symlink, `.IAPhysicalMedia`, and optional Stage 1 / `step2.sh` /
//! recovery app bundle).
//!
//! This command never writes `iSCPreboot`. Paired-recovery LocalPolicy creation
//! (`iSCPreboot/<vgid>/LocalPolicy`) is the separate `aurora-stub policy` command.
//! Permissive Security (`bputil`) and custom Stage 1 (`fuOS`) enrollment
//! (`kmutil configure-boot`) remain One True recoveryOS (1TR) enrollment steps.

use std::collections::BTreeSet;
use std::fs;
use std::os::fd::AsRawFd;
use std::os::unix::fs::{FileTypeExt, MetadataExt};
use std::path::{Path, PathBuf};
use std::sync::Arc;

use apfuse_core::jrec::ino;
use apfuse_core::nx::{NX_DEFAULT_BLOCK_SIZE, NX_MINIMUM_CONTAINER_SIZE};
use apfuse_core::volume::{APFS_VOLNAME_LEN, VolumeRole};
use apfuse_core::volume_select::VolumeSelector;
use apfuse_fs::keybag::{self, Keybag};
use apfuse_fs::{Container, Device, Volume};
use apfuse_fs::manage::{
    FormatOptions, VolumeEncryption, VolumeOptions, create_encrypted_volume, create_volume,
    default_max_file_systems, format_container,
};

use crate::boot::{self, short};
use crate::edit::{self, Content, Op};
use crate::error::{Result, refuse};
use crate::firmware::{self, PlanPolicy, Target};
use crate::keys;
use crate::m1n1::{self, Format};
use crate::plist::{self, Value};
use crate::stage1;
use crate::stub::{self, Kind, Role, Stub, uuid_text};
use crate::system::{APPS, BOOT_BIN, IAPM, IAPM_OFF, Markers, STEP2, SV, SV_OFF, SystemState};
use crate::tss::{self, PersonalizedBoot, TargetIdentity};

/// Minimum volume slots required by an Aurora stub (Data, System, Preboot, Recovery).
const STUB_MIN_VOLUMES: u32 = 4;

/// Compute `nx_max_file_systems` matching Apple's `newfs_apfs` and `apfsck`
/// rule (`ceil(container_bytes / 512 MiB)`), clamped to `[4, 100]` so all four
/// stub volumes fit even on small test images.
pub(crate) fn max_file_systems_for_size(bytes: u64) -> u32 {
    default_max_file_systems(bytes).max(STUB_MIN_VOLUMES)
}

/// Minimum metadata overhead reserved when checking whether a container can
/// hold the planned stub files.
const METADATA_RESERVE: u64 = 8 << 20;

/// Recommended free space remaining after creation so 1TR `kmutil` can write
/// the enrolled Stage 1 `kernelcache.custom.<coih>` (or a second boot dir if
/// policy changes switch from personalized to global ticket).
const RECOMMENDED_1TR_HEADROOM: u64 = 256 << 20;

pub struct CreateArgs {
    pub device: PathBuf,
    pub container_uuid: Option<[u8; 16]>,
    pub replace_container: Option<[u8; 16]>,
    pub vgid: Option<[u8; 16]>,
    pub data: DataMode,
    pub name: String,
    pub ipsw: String,
    pub basesystem: Option<PathBuf>,
    pub device_class: Option<String>,
    pub board_id: Option<String>,
    pub chip_id: Option<String>,
    pub ecid: Option<String>,
    pub security_domain: Option<String>,
    pub ap_nonce: Option<String>,
    pub sep_nonce: Option<String>,
    pub apticket: Option<PathBuf>,
    pub tss_url: Option<String>,
    pub tss_cacert: Option<PathBuf>,
    pub no_personalize: bool,
    pub system_firmware: Option<String>,
    pub isc: Option<PathBuf>,
    pub object: Option<PathBuf>,
    pub format: Format,
    pub esp_uuid: Option<String>,
    pub chainload: Option<String>,
    pub esp: Option<PathBuf>,
    pub step2: Option<PathBuf>,
    pub app_name: String,
    pub app_dir: Option<PathBuf>,
    pub force: bool,
    pub commit: bool,
    /// The Mac owner's files from the macOS install, written into the new
    /// group's Preboot `var/db` so bputil in its 1TR finds the owner.
    pub owner: Option<crate::owner::OwnerFiles>,
}

/// How `create` makes the Data volume.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DataMode {
    /// Encrypted on a partition, plain in an image file.
    Auto,
    /// Under new Secure Enclave keys, as macOS makes a Data volume: what
    /// iBoot needs to use the volume group.
    Encrypted,
    /// Unencrypted: for images and tests.
    Plain,
}

/// Extract a BuildManifest `DeviceClass` (such as `j413ap`) from a NUL-separated
/// Linux device-tree `compatible` property (such as `apple,j413\0apple,t8112\0`).
pub(crate) fn device_class_from_compatible(raw: &[u8]) -> Option<String> {
    for entry in raw.split(|&b| b == 0) {
        let Ok(s) = core::str::from_utf8(entry) else {
            continue;
        };
        let Some(model) = s.strip_prefix("apple,") else {
            continue;
        };
        if model.is_empty() || model == "arm-platform" {
            continue;
        }
        let lower = model.to_ascii_lowercase();
        return Some(if lower.ends_with("ap") {
            lower
        } else {
            format!("{lower}ap")
        });
    }
    None
}

fn detect_device_class() -> Option<String> {
    let raw = fs::read("/proc/device-tree/compatible").ok()?;
    device_class_from_compatible(&raw)
}

/// Build the `.IAPhysicalMedia` XML property list that causes recoveryOS to
/// launch `app_name` on a 1TR boot.
pub(crate) fn iaphysicalmedia_plist(app_name: &str) -> Vec<u8> {
    let doc = Value::Dict(vec![
        ("AppName".into(), Value::String(app_name.to_string())),
        ("ProductBuildVersion".into(), Value::String("00A191".into())),
        ("ProductVersion".into(), Value::String("12.1".into())),
    ]);
    plist::to_xml(&doc)
}

enum AppEntry {
    Dir(String),
    File(String, Vec<u8>, u16),
    Link(String, String),
}

fn collect_app_tree(root: &Path, dest_prefix: &str, out: &mut Vec<AppEntry>) -> Result<()> {
    let meta = fs::symlink_metadata(root)?;
    if !meta.is_dir() {
        refuse!("--app {} is not a directory", root.display());
    }
    out.push(AppEntry::Dir(dest_prefix.to_string()));
    collect_app_dir(root, dest_prefix, out)
}

fn collect_app_dir(dir: &Path, prefix: &str, out: &mut Vec<AppEntry>) -> Result<()> {
    let mut entries: Vec<(String, PathBuf)> = Vec::new();
    for entry in fs::read_dir(dir)? {
        let entry = entry?;
        let name = entry.file_name();
        let Some(name) = name.to_str() else {
            refuse!("--app contains a non-UTF-8 entry under {}", dir.display());
        };
        if name.contains(['/', '\t', '\n', '\0']) {
            refuse!("--app entry {name:?} contains a disallowed character");
        }
        entries.push((name.to_string(), entry.path()));
    }
    entries.sort_by(|a, b| a.0.cmp(&b.0));

    for (name, path) in entries {
        let rel = format!("{prefix}/{name}");
        let meta = fs::symlink_metadata(&path)?;
        let ft = meta.file_type();
        if ft.is_dir() {
            out.push(AppEntry::Dir(rel.clone()));
            collect_app_dir(&path, &rel, out)?;
        } else if ft.is_symlink() {
            let target = fs::read_link(&path)?;
            let Some(target) = target.to_str() else {
                refuse!("symlink {} has a non-UTF-8 target", path.display());
            };
            out.push(AppEntry::Link(rel, target.to_string()));
        } else if ft.is_file() {
            let bytes = fs::read(&path)?;
            let mode = if (meta.mode() & 0o111) != 0 {
                0o755
            } else {
                0o644
            };
            out.push(AppEntry::File(rel, bytes, mode));
        } else {
            refuse!("--app contains a special file at {}", path.display());
        }
    }
    Ok(())
}

fn validate_name(name: &str) -> Result<()> {
    let data_name = format!("{name} - Data");
    if name.is_empty()
        || data_name.len() >= APFS_VOLNAME_LEN
        || name.contains(['/', '\0', '\t', '\n'])
    {
        refuse!("invalid stub volume name {name:?}");
    }
    Ok(())
}

fn prepare_stage1(args: &CreateArgs) -> Result<Option<Vec<u8>>> {
    let Some(object_path) = &args.object else {
        if args.esp_uuid.is_some() || args.chainload.is_some() || args.esp.is_some() {
            refuse!("--esp-uuid, --chainload and --esp require --object");
        }
        return Ok(None);
    };
    let object = fs::read(object_path)?;
    if object.len() > stage1::OBJECT_LIMIT {
        refuse!(
            "{} is {} bytes; a Stage 1 object is at most {}",
            object_path.display(),
            object.len(),
            stage1::OBJECT_LIMIT
        );
    }
    let vars = match &args.esp_uuid {
        Some(raw) => {
            let Some(parsed) = stub::parse_uuid(raw) else {
                refuse!("--esp-uuid {raw:?} is not a UUID");
            };
            let esp_lower = uuid_text(&parsed).to_ascii_lowercase();
            let chainload = args.chainload.as_deref().unwrap_or("m1n1/boot.bin");
            if chainload.is_empty() || chainload.starts_with('/') || chainload.contains(['\n', '\0'])
            {
                refuse!("--chainload {chainload:?} must be a relative path on the ESP");
            }
            vec![
                format!("chosen.asahi,efi-system-partition={esp_lower}"),
                format!("chainload={esp_lower};{chainload}"),
            ]
        }
        None => {
            if args.chainload.is_some() {
                refuse!("--chainload requires --esp-uuid");
            }
            let Some(carried) = m1n1::variables(&object).filter(|v| !v.is_empty()) else {
                refuse!(
                    "{} carries no STACKBOT variables; pass --esp-uuid <uuid> to append them",
                    object_path.display()
                );
            };
            carried
        }
    };
    let prepared = m1n1::prepare(&object, args.format, &vars)?;
    if args.esp.is_some() {
        stage1::check_stage2(&vars, args.esp.as_deref())?;
    }
    println!(
        "Stage 1: {} bytes, m1n1 {}",
        prepared.len(),
        m1n1::version(&prepared).unwrap_or_else(|| "unknown".into())
    );
    println!("  variables: {}", vars.join(" | "));
    Ok(Some(prepared))
}

fn push_parent_dirs(path: &str, created: &mut BTreeSet<String>, ops: &mut Vec<Op>) {
    let mut at = 0;
    while let Some(i) = path[at..].find('/') {
        let dir = &path[..at + i];
        if !dir.is_empty() && created.insert(dir.to_lowercase()) {
            ops.push(Op::Mkdir {
                path: dir.to_string(),
            });
        }
        at += i + 1;
    }
}

fn build_system_ops(
    plan: &firmware::Plan,
    vgid_text: &str,
    preboot_uuid_text: &str,
    args: &CreateArgs,
    app_entries: &[AppEntry],
    stage1_bytes: Option<&[u8]>,
    step2_template: Option<&str>,
) -> Vec<Op> {
    let mut ops = Vec::new();
    let mut dirs = BTreeSet::new();

    // Version metadata (armed: SystemVersion is hidden as SystemVersion-disabled.plist)
    // plus PlatformSupport.plist and usr/standalone/bootcaches.plist.
    for (path, bytes) in &plan.system {
        let dest = if *path == SV { SV_OFF } else { *path };
        push_parent_dirs(dest, &mut dirs, &mut ops);
        ops.push(Op::Write {
            path: dest.to_string(),
            content: Content::Bytes(bytes.clone()),
            mode: 0o644,
        });
    }

    // Standard symlink from the System volume to the configured Restore bundle
    // path on Preboot (`bootcaches.plist` `bless2.RestoreBundlePath`, default `Restore`).
    push_parent_dirs(&plan.restore_path, &mut dirs, &mut ops);
    ops.push(Op::Symlink {
        path: plan.restore_path.clone(),
        target: format!("/Volumes/Preboot/{vgid_text}/{}", plan.restore_path),
    });

    // Optional recovery app bundle copied from --app.
    let override_boot = stage1_bytes.is_some();
    let override_step2 = step2_template.is_some();
    for entry in app_entries {
        match entry {
            AppEntry::Dir(dir) => {
                push_parent_dirs(dir, &mut dirs, &mut ops);
                if dirs.insert(dir.to_lowercase()) {
                    ops.push(Op::Mkdir { path: dir.clone() });
                }
            }
            AppEntry::File(path, bytes, mode) => {
                if (override_boot && path.eq_ignore_ascii_case(BOOT_BIN))
                    || (override_step2 && path.eq_ignore_ascii_case(STEP2))
                {
                    continue;
                }
                push_parent_dirs(path, &mut dirs, &mut ops);
                ops.push(Op::Write {
                    path: path.clone(),
                    content: Content::Bytes(bytes.clone()),
                    mode: *mode,
                });
            }
            AppEntry::Link(path, target) => {
                push_parent_dirs(path, &mut dirs, &mut ops);
                ops.push(Op::Symlink {
                    path: path.clone(),
                    target: target.clone(),
                });
            }
        }
    }

    // Optional Stage 1 boot object and step2.sh under Finish Installation.app.
    if let Some(bytes) = stage1_bytes {
        push_parent_dirs(BOOT_BIN, &mut dirs, &mut ops);
        ops.push(Op::Write {
            path: BOOT_BIN.into(),
            content: Content::Bytes(bytes.to_vec()),
            mode: 0o644,
        });
    }
    if let Some(template) = step2_template {
        let rendered = template
            .replace("##DISTRO##", &args.name)
            .replace("##VGID##", vgid_text)
            .replace("##PREBOOT##", preboot_uuid_text);
        push_parent_dirs(STEP2, &mut dirs, &mut ops);
        ops.push(Op::Write {
            path: STEP2.into(),
            content: Content::Bytes(rendered.into_bytes()),
            mode: 0o755,
        });
    }

    // Recovery marker last: arms Finish Installation for the first 1TR boot.
    ops.push(Op::Write {
        path: IAPM.into(),
        content: Content::Bytes(iaphysicalmedia_plist(&args.app_name)),
        mode: 0o644,
    });

    ops
}

fn extra_bytes(
    block: u64,
    app_entries: &[AppEntry],
    stage1_bytes: Option<&[u8]>,
    step2_template: Option<&str>,
) -> u64 {
    let blocks = |n: u64| n.div_ceil(block) * block + block;
    let app: u64 = app_entries
        .iter()
        .map(|e| match e {
            AppEntry::File(_, b, _) => blocks(b.len() as u64),
            AppEntry::Dir(_) | AppEntry::Link(..) => block,
        })
        .sum();
    let s1 = stage1_bytes.map_or(0, |b| blocks(b.len() as u64));
    let s2 = step2_template.map_or(0, |s| blocks(s.len() as u64));
    app + s1 + s2 + blocks(1024)
}

const PROTECTED_VOLUME_NAMES: [&str; 5] = ["iscpreboot", "hardware", "xart", "vm", "update"];

/// Detect recognized non-APFS filesystem or partition-table magic bytes in a
/// 128 KiB target header probe. These are always refused before `--force`.
fn detect_protected_non_apfs(probe: &[u8]) -> Option<&'static str> {
    if probe.get(32..36) == Some(b"NXSB") {
        return Some("an unreadable APFS container (NXSB magic)");
    }
    if probe.get(512..520) == Some(b"EFI PART") || probe.get(4096..4104) == Some(b"EFI PART") {
        return Some("a GPT partition table");
    }
    if probe.get(0..6) == Some(b"LUKS\xba\xbe") {
        return Some("a LUKS encrypted volume");
    }
    if probe.get(0x10040..0x10048) == Some(b"_BHRfS_M") {
        return Some("a btrfs filesystem");
    }
    if probe.get(1080..1082) == Some(&[0x53, 0xEF]) {
        return Some("an ext2/ext3/ext4 filesystem");
    }
    if probe.get(0..4) == Some(b"XFSB") {
        return Some("an XFS filesystem");
    }
    if matches!(probe.get(1024..1026), Some(b"H+" | b"HX")) {
        return Some("an HFS+ filesystem");
    }
    if probe.get(510..512) == Some(&[0x55, 0xAA])
        && (probe.get(82..90) == Some(b"FAT32   ")
            || matches!(probe.get(54..62), Some(b"FAT16   " | b"FAT12   ")))
    {
        return Some("a FAT filesystem / ESP");
    }
    None
}

/// Inspect `dev` before formatting and before consulting `--force`.
///
/// - Any existing APFS container is inspected unconditionally: protected
///   containers (sealed, snapshotted, non-stub roles, an encrypted volume
///   other than the Data volume, firmware/SFR containers, the currently booted
///   container, or ordinary APFS containers lacking positive Aurora stub
///   markers) are always refused, even with `--force` or
///   `--replace-container`.
/// - Only a positively identified unsealed disposable Aurora stub container
///   (whose Data volume may be encrypted) may be replaced, and only when both
///   `--force` and `--replace-container <exact-existing-uuid>` are given.
/// - Non-APFS targets with recognized filesystem/partition signatures are
///   always refused; arbitrary non-zero scratch bytes require `--force`.
fn check_target_before_format(dev: &Arc<dyn Device>, dev_size: u64, args: &CreateArgs) -> Result<()> {
    if let Ok(existing) = Container::open(Arc::clone(dev)) {
        let existing_uuid = existing.superblock().uuid;
        let existing_uuid_text = uuid_text(&existing_uuid);
        let booted = stub::booted_apfs_uuids();
        if booted.contains(&existing_uuid) {
            refuse!(
                "{} holds currently booted APFS container {existing_uuid_text}; refusing to overwrite",
                args.device.display()
            );
        }

        for (slot, oid) in existing.volume_slots() {
            let sb = match Volume::superblock_of(&existing, oid, existing.xid()) {
                Ok(sb) => sb,
                Err(e) => refuse!(
                    "{} holds existing APFS container {existing_uuid_text} with unreadable volume slot {slot} ({e}); refusing to overwrite",
                    args.device.display()
                ),
            };
            let vol_name = String::from_utf8_lossy(sb.name()).into_owned();
            if booted.contains(&sb.vol_uuid)
                || sb.group_id().is_some_and(|g| booted.contains(g))
            {
                refuse!(
                    "{} holds currently booted APFS volume {vol_name:?} in container {existing_uuid_text}; refusing to overwrite",
                    args.device.display()
                );
            }
            if sb.is_sealed() || sb.integrity_meta_oid.get() != 0 {
                refuse!(
                    "{} holds protected sealed APFS volume {vol_name:?} (container {existing_uuid_text}); refusing to overwrite",
                    args.device.display()
                );
            }
            // A stub's own Data volume is encrypted as macOS makes it (and as
            // `create` makes it), so an encrypted Data volume is allowed here;
            // the container must still carry every positive stub marker below.
            if sb.is_encrypted() && sb.role() != VolumeRole::DATA {
                refuse!(
                    "{} holds protected encrypted APFS volume {vol_name:?} (container {existing_uuid_text}); refusing to overwrite",
                    args.device.display()
                );
            }
            if sb.num_snapshots.get() != 0 {
                refuse!(
                    "{} holds protected APFS volume {vol_name:?} with {} snapshot(s) (container {existing_uuid_text}); refusing to overwrite",
                    args.device.display(),
                    sb.num_snapshots.get()
                );
            }
            if !matches!(
                sb.role(),
                VolumeRole::SYSTEM | VolumeRole::DATA | VolumeRole::PREBOOT | VolumeRole::RECOVERY
            ) {
                refuse!(
                    "{} holds protected APFS volume {vol_name:?} with role {:?} (container {existing_uuid_text}); refusing to overwrite",
                    args.device.display(),
                    sb.role()
                );
            }
            if PROTECTED_VOLUME_NAMES
                .iter()
                .any(|p| vol_name.eq_ignore_ascii_case(p))
            {
                refuse!(
                    "{} holds protected Apple system APFS volume {vol_name:?} (container {existing_uuid_text}); refusing to overwrite",
                    args.device.display()
                );
            }
            if let Ok(vol) = Volume::open(&existing, oid)
                && stub::find(&vol, "SFR")?.is_some()
            {
                refuse!(
                    "{} holds Apple system firmware container {existing_uuid_text} (/SFR present); refusing to overwrite",
                    args.device.display()
                );
            }
        }
        drop(existing);

        // Positively identify an unsealed disposable Aurora stub.
        let Ok(stub) = Stub::open(Arc::clone(dev)) else {
            refuse!(
                "{} holds existing APFS container {existing_uuid_text}, which is not a disposable Aurora stub; refusing to overwrite",
                args.device.display()
            );
        };
        let has_stub_version = [SV, SV_OFF].into_iter().any(|p| {
            stub.read_optional(Role::System, p, 1 << 20)
                .ok()
                .flatten()
                .and_then(|b| plist::parse(&b).ok())
                .and_then(|v| v.string_at(&["ProductUserVisibleVersion"]).map(str::to_string))
                .is_some_and(|ver| ver.ends_with(" (stub)"))
        });
        let has_stub_marker = [IAPM, IAPM_OFF].into_iter().any(|p| {
            stub.read_optional(Role::System, p, 1 << 20)
                .ok()
                .flatten()
                .and_then(|b| plist::parse(&b).ok())
                .and_then(|v| v.string_at(&["AppName"]).map(str::to_string))
                .is_some_and(|app| APPS.contains(&app.as_str()))
        });
        let has_restore_link = (|| -> Option<bool> {
            let restore_path = firmware::configured_restore_path(&stub).ok()?;
            let sys_vol = stub.volume(Role::System).ok()?;
            let node = stub::find(&sys_vol, &restore_path).ok()??;
            if node.kind != Kind::Symlink {
                return Some(false);
            }
            let expected = format!("/Volumes/Preboot/{}/{restore_path}", stub.vgid_text());
            Some(sys_vol.readlink(node.id).ok()?.as_deref() == Some(expected.as_bytes()))
        })()
        .unwrap_or(false);
        drop(stub);

        if !(has_stub_version && has_stub_marker && has_restore_link) {
            refuse!(
                "{} holds existing APFS container {existing_uuid_text} without positive Aurora stub markers; refusing to overwrite",
                args.device.display()
            );
        }

        match (args.force, args.replace_container) {
            (true, Some(want)) if want == existing_uuid => {
                println!(
                    "Replacing positively identified disposable stub container {existing_uuid_text}"
                );
                return Ok(());
            }
            (true, Some(want)) => refuse!(
                "--replace-container {} does not match existing disposable stub container {existing_uuid_text}",
                uuid_text(&want)
            ),
            _ => refuse!(
                "{} already holds disposable stub container {existing_uuid_text}; pass --force --replace-container {existing_uuid_text} to replace it",
                args.device.display()
            ),
        }
    }

    if args.replace_container.is_some() {
        refuse!(
            "--replace-container was given, but {} does not hold an APFS container",
            args.device.display()
        );
    }

    let probe_len = usize::try_from(dev_size.min(128 << 10)).unwrap_or(128 << 10);
    let mut probe = vec![0u8; probe_len];
    dev.read_at(0, &mut probe)?;
    if let Some(what) = detect_protected_non_apfs(&probe) {
        refuse!(
            "{} holds {what}; refusing to overwrite",
            args.device.display()
        );
    }
    if !args.force && probe.iter().any(|&b| b != 0) {
        refuse!(
            "{} is not blank (non-zero bytes in first {} KiB); pass --force to overwrite",
            args.device.display(),
            probe_len >> 10
        );
    }
    Ok(())
}

#[derive(Debug, Clone, PartialEq, Eq)]
struct TargetFirmwareEvidence {
    system_firmware: Option<String>,
    system_iboot: Option<String>,
}

/// The key device for an encrypted Data volume, or `None` for a plain one.
///
/// `--data auto` picks an encrypted Data volume only on a partition of a disk
/// whose inline engine takes wrapped keys (the ANS engine of a Mac); an
/// explicit `--data encrypted` is refused anywhere else.
fn data_keys(args: &CreateArgs) -> Result<Option<keys::Keys>> {
    let partition = fs::metadata(&args.device)?.file_type().is_block_device();
    let engine = partition && stub::has_wrapped_key_engine(&args.device);
    if !wants_encrypted_data(args.data, partition, engine, &args.device)? {
        return Ok(None);
    }
    if !partition {
        refuse!("an encrypted Data volume needs a partition; an image takes --data plain");
    }
    if !engine {
        refuse!(
            "{} has no inline engine for wrapped keys (queue/crypto/hw_wrapped_keys); an encrypted Data volume cannot be written there",
            args.device.display()
        );
    }
    match keys::Keys::open()? {
        Some(k) => Ok(Some(k)),
        None => refuse!(
            "{} is missing: load the APFS module (apfs.ko) with Secure Enclave support, or pass --data plain",
            keys::DEVICE
        ),
    }
}

/// Whether `create` makes the Data volume encrypted.
///
/// A stub on a partition is something a Mac will try to boot, and iBoot
/// does not use a volume group whose Data volume is unencrypted or missing:
/// on 2026-12-05 Startup Options crashed when such a stub (plain Data) was
/// offered, and on 2026-12-07 a Data-less group hung at the Apple logo. So
/// on a partition the Data volume is always encrypted, and `create` refuses
/// rather than make a stub that cannot boot. A plain Data volume is for
/// image files (tests, rehearsals) only.
fn wants_encrypted_data(mode: DataMode, partition: bool, engine: bool, dev: &Path) -> Result<bool> {
    match (mode, partition) {
        (DataMode::Encrypted, _) => Ok(true),
        (DataMode::Plain | DataMode::Auto, false) => Ok(false),
        (DataMode::Auto, true) if engine => Ok(true),
        (DataMode::Auto, true) => refuse!(
            "{} has no inline engine for wrapped keys (queue/crypto/hw_wrapped_keys), so the Data volume cannot be encrypted; iBoot will not boot a stub with an unencrypted Data volume; nothing written",
            dev.display()
        ),
        (DataMode::Plain, true) => refuse!(
            "--data plain on a partition makes a stub iBoot will not boot (unencrypted Data volume); use --data encrypted, or an image file for tests; nothing written"
        ),
    }
}

/// A volume's UUID and its key record, as a container keybag keeps them.
type OldKey = ([u8; 16], Vec<u8>);

/// The volume key records that the container on `dev` keeps for its own
/// volumes, read through its media key before anything is written. None when
/// `dev` holds no container or no keybags.
///
/// Without a key device (`keys` is `None`) the records cannot be read; a note
/// says that they stay registered in the Secure Enclave.
fn old_volume_keys(
    dev: &Arc<dyn Device>,
    keys: Option<&dyn keys::KeySource>,
) -> Result<Vec<OldKey>> {
    let Ok(cx) = Container::open(Arc::clone(dev)) else {
        return Ok(Vec::new());
    };
    let nx = cx.superblock();
    if nx.mkb_locker.is_empty() || nx.keylocker.is_empty() {
        return Ok(Vec::new());
    }
    let Some(keys) = keys else {
        println!(
            "note: without {} the volume keys of the container being replaced cannot be retired; they stay registered in the Secure Enclave",
            keys::DEVICE
        );
        return Ok(Vec::new());
    };
    let mut volumes = Vec::new();
    for (_, oid) in cx.volume_slots() {
        volumes.push(Volume::superblock_of(&cx, oid, cx.xid())?.vol_uuid);
    }
    let read = || -> Result<Vec<OldKey>> {
        let bs = cx.block_size();
        let mut raw = vec![0u8; bs];
        dev.read_at(nx.mkb_locker.start() as u64 * bs as u64, &mut raw)?;
        let media = Keybag::from_blocks(&raw, bs)?;
        let Some(wrapped) = media.all(keybag::tag::MEDIA_KEY).next() else {
            return Ok(Vec::new());
        };
        let io = keys.media_io(&wrapped.data);
        let mut bag = vec![0u8; nx.keylocker.len() as usize * bs];
        for (i, chunk) in bag.chunks_mut(bs).enumerate() {
            io.read_block(nx.keylocker.start() as u64 + i as u64, bs, chunk)?;
        }
        Ok(Keybag::from_blocks(&bag, bs)?
            .all(keybag::tag::VOLUME_KEY)
            .filter(|e| volumes.contains(&e.uuid))
            .map(|e| (e.uuid, e.data.clone()))
            .collect())
    };
    match read() {
        Ok(found) => Ok(found),
        Err(e) => refuse!(
            "cannot read the keybags of the container being replaced ({e}); nothing written"
        ),
    }
}

/// Retire the volume key records of the container that was just replaced,
/// saying how many there were and how many the Secure Enclave let go.
fn retire_old_volume_keys(keys: &dyn keys::KeySource, records: &[OldKey]) {
    if records.is_empty() {
        return;
    }
    let mut retired = 0;
    for (uuid, record) in records {
        match keys.retire_volume_key(uuid, record) {
            Ok(()) => retired += 1,
            Err(e) => {
                eprintln!("warning: retiring a volume key of the replaced container failed: {e}")
            }
        }
    }
    println!(
        "Volume keys of the replaced container: {} found, {retired} retired",
        records.len()
    );
}

/// Format the container with an encrypted Data volume as its first volume:
/// a new media key, a new key for the Data volume, both from the Secure
/// Enclave.
///
/// Everything that can be refused is done before `dev` is written: one block
/// is read through the new media key (a disk the inline engine cannot serve),
/// and the Data volume's key is made (the kernel refuses it, for instance,
/// under `xart_guard=2`). When the new Data volume reuses the UUID of a
/// replaced volume that has a key record, that record is retired first, so
/// the new record never meets it; a refused retire stops here too. The
/// replaced container's other records (`old_keys`) are retired right after
/// the format. A volume key made for a volume that does not come about is
/// retired again.
#[allow(clippy::too_many_arguments)]
fn format_encrypted(
    dev: &Arc<dyn Device>,
    keys: &dyn keys::KeySource,
    mut data: VolumeOptions,
    max_volumes: u32,
    container_uuid: Option<[u8; 16]>,
    build: &str,
    old_keys: &[OldKey],
) -> Result<Arc<Container>> {
    let Some(key_os_version) = keys::key_os_version(build) else {
        refuse!("cannot tell the OS build of {build:?} for the Data volume's keys");
    };
    let container_uuid = match container_uuid {
        Some(u) => u,
        None => random_uuid()?,
    };
    let vgid = match data.uuid {
        Some(u) => u,
        None => random_uuid()?,
    };
    data.uuid = Some(vgid);
    data.volume_group_id = Some(vgid);
    // The media key leaves no record in the enclave: nothing to retire.
    let media = keys.new_media_key(&container_uuid)?;
    let media_io = keys.media_io(&media);
    let mut probe = vec![0u8; NX_DEFAULT_BLOCK_SIZE as usize];
    if let Err(e) = media_io.read_block(0, NX_DEFAULT_BLOCK_SIZE as usize, &mut probe) {
        refuse!("cannot read the target through a new media key ({e}); nothing written");
    }
    let (same, others): (Vec<&OldKey>, Vec<&OldKey>) =
        old_keys.iter().partition(|(uuid, _)| *uuid == vgid);
    for (uuid, record) in &same {
        match keys.retire_volume_key(uuid, record) {
            Ok(()) => println!("Retired the replaced volume's key under the reused Data UUID"),
            Err(crate::Error::Io(e)) if e.raw_os_error() == Some(libc::ENOENT) => {}
            Err(e) => refuse!(
                "cannot retire the replaced volume's key under the reused Data UUID ({e}); nothing written"
            ),
        }
    }
    let record = match keys.new_volume_key(&vgid) {
        Ok(r) => r,
        Err(e) if same.is_empty() => {
            refuse!("the Secure Enclave made no Data volume key ({e}); nothing written")
        }
        Err(e) => refuse!(
            "the Secure Enclave made no Data volume key ({e}); nothing written, but the replaced Data volume's key is already retired"
        ),
    };
    let made = (|| -> Result<Arc<Container>> {
        let cx = format_container(
            Arc::clone(dev),
            FormatOptions {
                block_size: NX_DEFAULT_BLOCK_SIZE,
                block_count: None,
                uuid: Some(container_uuid),
                max_file_systems: Some(max_volumes),
                initial_volume: None,
            },
        )?;
        let others: Vec<OldKey> = others.into_iter().cloned().collect();
        retire_old_volume_keys(keys, &others);
        let volume_io = keys.volume_io(vgid, &record);
        let (_, cx) = create_encrypted_volume(
            &cx,
            data,
            &VolumeEncryption {
                volume_key: &record,
                volume_io: &*volume_io,
                media_io: &*media_io,
                new_media_key: Some(&media),
                key_os_version,
            },
        )?;
        Ok(cx)
    })();
    if made.is_err()
        && let Err(r) = keys.retire_volume_key(&vgid, &record)
    {
        eprintln!("warning: retiring the unused Data volume key failed: {r}");
    }
    made
}

/// A random (version 4) UUID.
fn random_uuid() -> Result<[u8; 16]> {
    let mut u = [0u8; 16];
    let mut f = fs::File::open("/dev/urandom")?;
    std::io::Read::read_exact(&mut f, &mut u)?;
    u[6] = (u[6] & 0x0f) | 0x40;
    u[8] = (u[8] & 0x3f) | 0x80;
    Ok(u)
}

/// Resolve target system firmware and optional Stage 1 iBoot1 versions.
///
/// Target system firmware MUST come from explicit target evidence:
/// `--system-firmware` or `--isc` (`SFR/current/SystemVersion.plist`).
/// Host `/proc/device-tree/chosen/asahi,system-fw-version` is never accepted
/// as target evidence on its own.
///
/// Host `/proc/device-tree/chosen/asahi,iboot1-version` is consulted only as an
/// additional point-release check when `--isc` positively belongs to the
/// running Mac (shares the live boot disk, matches the host DT device class,
/// carries its own matching SFR version, and has no explicit target identity
/// overrides).
#[allow(clippy::too_many_arguments)]
fn resolve_target_firmware(
    args: &CreateArgs,
    target_device_class: &str,
    explicit_sfr: Option<String>,
    isc_sfr: Option<String>,
    isc_on_live_boot_disk: bool,
    host_device_class: Option<&str>,
    chosen_sfr: Option<&str>,
    chosen_iboot: Option<&str>,
) -> TargetFirmwareEvidence {
    let explicit_target_override = args.device_class.is_some()
        || args.ecid.is_some()
        || args.board_id.is_some()
        || args.chip_id.is_some()
        || args.security_domain.is_some()
        || args.apticket.is_some();
    let local_matches_target = host_device_class
        .is_some_and(|local_dc| local_dc.eq_ignore_ascii_case(target_device_class));
    let has_isc_sfr = isc_sfr.is_some();
    let system_firmware = explicit_sfr.or(isc_sfr);

    let same_fw_family = match (chosen_sfr, system_firmware.as_deref()) {
        (Some(c), Some(s)) => {
            c == s || s.strip_prefix(c).is_some_and(|rest| rest.starts_with('.'))
        }
        _ => false,
    };
    let running_mac_isc =
        isc_on_live_boot_disk && has_isc_sfr && local_matches_target && !explicit_target_override;
    let system_iboot = if args.system_firmware.is_none() && running_mac_isc && same_fw_family {
        chosen_iboot.map(str::to_string)
    } else {
        None
    };

    TargetFirmwareEvidence {
        system_firmware,
        system_iboot,
    }
}

pub fn run(args: &CreateArgs) -> Result<()> {
    run_with_output(args, &mut std::io::stdout())
}

fn run_with_output(args: &CreateArgs, out: &mut impl std::io::Write) -> Result<()> {
    validate_name(&args.name)?;
    if !APPS.contains(&args.app_name.as_str()) {
        refuse!(
            "--app-name must be one of {} (got {:?})",
            APPS.join(", "),
            args.app_name
        );
    }

    let host_device_class = detect_device_class();
    let device_class = match &args.device_class {
        Some(c) if !c.is_empty() => c.clone(),
        Some(_) => refuse!("--device-class cannot be empty"),
        None => match host_device_class.clone() {
            Some(c) => {
                println!("Detected device class {c} from /proc/device-tree/compatible");
                c
            }
            None => refuse!(
                "cannot detect device class from /proc/device-tree/compatible; pass --device-class <class>"
            ),
        },
    };

    stub::check_not_live_boot_disk(&args.device)?;
    let file_dev = stub::open_file_device(&args.device, args.commit)?;
    let dev: Arc<dyn Device> = file_dev.clone();
    let Some(dev_size) = dev.size() else {
        refuse!("cannot determine size of {}", args.device.display());
    };
    if dev_size < NX_MINIMUM_CONTAINER_SIZE {
        refuse!(
            "{} is {} bytes, smaller than the minimum APFS container size ({})",
            args.device.display(),
            dev_size,
            NX_MINIMUM_CONTAINER_SIZE
        );
    }
    check_target_before_format(&dev, dev_size, args)?;
    let keys = data_keys(args)?;

    let isc_identity = match &args.isc {
        Some(isc) => Some(tss::identity_from_isc(isc)?),
        None => None,
    };
    let isc_sfr = match &args.isc {
        Some(isc) => firmware::system_firmware_from_isc_only(isc)?,
        None => None,
    };
    let explicit_sfr = match &args.system_firmware {
        Some(v) => Some(firmware::validate_version(v)?),
        None => None,
    };
    if let (Some(from_isc), Some(from_arg)) = (&isc_sfr, &explicit_sfr)
        && from_isc != from_arg
    {
        refuse!(
            "--system-firmware {from_arg} disagrees with iSCPreboot system firmware {from_isc}"
        );
    }
    let chosen_sfr_raw = firmware::system_firmware_from_chosen();
    let chosen_iboot_raw = firmware::system_iboot_from_chosen();
    let isc_on_live_boot_disk = args
        .isc
        .as_deref()
        .is_some_and(stub::is_on_live_boot_disk);
    let TargetFirmwareEvidence {
        system_firmware: sfr,
        system_iboot: sys_iboot,
    } = resolve_target_firmware(
        args,
        &device_class,
        explicit_sfr,
        isc_sfr,
        isc_on_live_boot_disk,
        host_device_class.as_deref(),
        chosen_sfr_raw.as_deref(),
        chosen_iboot_raw.as_deref(),
    );
    let target = Target {
        device_class,
        board: args
            .board_id
            .clone()
            .or_else(|| isc_identity.as_ref().map(|i| format!("{:#x}", i.board_id))),
        chip: args
            .chip_id
            .clone()
            .or_else(|| isc_identity.as_ref().map(|i| format!("{:#x}", i.chip_id))),
    };
    let mut plan = firmware::plan_ipsw(
        &args.ipsw,
        &target,
        args.basesystem.as_deref(),
        &PlanPolicy {
            installed: None,
            system_firmware: sfr.as_deref(),
            system_iboot: sys_iboot.as_deref(),
            require_system_firmware: true,
            check_kernel_os_firmware: false,
            strict_gates: true,
            skip_basesystem: false,
        },
    )?;

    let personalized: Option<PersonalizedBoot> = if args.no_personalize {
        if args.ecid.is_some()
            || args.ap_nonce.is_some()
            || args.sep_nonce.is_some()
            || args.apticket.is_some()
            || args.tss_url.is_some()
            || args.tss_cacert.is_some()
        {
            refuse!(
                "--no-personalize cannot be combined with --ecid, --ap-nonce, --sep-nonce, --apticket, --tss-url or --tss-cacert"
            );
        }
        println!("Personalization: skipped (--no-personalize)");
        None
    } else {
        let apticket_bytes = match &args.apticket {
            Some(path) => Some(fs::read(path)?),
            None => None,
        };
        let ecid = match &args.ecid {
            Some(raw) => Some(tss::parse_u64(raw, "--ecid")?),
            None => isc_identity.as_ref().map(|i| i.ecid),
        };
        let board_override = args
            .board_id
            .as_deref()
            .map(|s| tss::parse_u64(s, "--board-id"))
            .transpose()?
            .or_else(|| isc_identity.as_ref().map(|i| i.board_id));
        let chip_override = args
            .chip_id
            .as_deref()
            .map(|s| tss::parse_u64(s, "--chip-id"))
            .transpose()?
            .or_else(|| isc_identity.as_ref().map(|i| i.chip_id));
        let sdom_override = args
            .security_domain
            .as_deref()
            .map(|s| tss::parse_u64(s, "--security-domain"))
            .transpose()?
            .or_else(|| isc_identity.as_ref().map(|i| i.security_domain));

        let target_id = if let Some(ecid) = ecid {
            let ap_nonce = match &args.ap_nonce {
                Some(h) => tss::parse_hex_array::<32>(h, "--ap-nonce")?,
                None => tss::random_bytes::<32>()?,
            };
            let sep_nonce = match &args.sep_nonce {
                Some(h) => tss::parse_hex_array::<20>(h, "--sep-nonce")?,
                None => tss::random_bytes::<20>()?,
            };
            Some(TargetIdentity {
                ecid,
                board_id: board_override,
                chip_id: chip_override,
                security_domain: sdom_override,
                production_mode: isc_identity
                    .as_ref()
                    .is_none_or(|i| i.production_mode),
                security_mode: isc_identity
                    .as_ref()
                    .is_none_or(|i| i.security_mode),
                ap_nonce,
                sep_nonce,
            })
        } else {
            None
        };
        let tss_url = args.tss_url.as_deref().unwrap_or(tss::DEFAULT_TSS_URL);
        let pb = tss::personalize(
            &plan,
            target_id.as_ref(),
            apticket_bytes.as_deref(),
            tss_url,
            args.tss_cacert.as_deref(),
        )?;
        plan.bundle.push(firmware::Item::File(
            pb.restore_ticket_name(&plan.release.device_class),
            pb.ticket.clone(),
        ));
        if pb.raw_count > 0 {
            println!(
                "  personalized boot/{}…: {} stitched IMG4 objects + {} unstitched objects (Preboot + Recovery)",
                short(&pb.nsih),
                pb.stitched_count,
                pb.raw_count
            );
        } else {
            println!(
                "  personalized boot/{}…: {} stitched IMG4 objects (Preboot + Recovery)",
                short(&pb.nsih),
                pb.stitched_count
            );
        }
        Some(pb)
    };

    let stage1_bytes = prepare_stage1(args)?;
    let step2_template = match &args.step2 {
        Some(path) => {
            let text = fs::read_to_string(path)?;
            if stage1_bytes.is_some() && !m1n1::step2_enrolls(&text, args.format) {
                refuse!(
                    "{} does not enroll a {:?} object (its kmutil flags differ)",
                    path.display(),
                    args.format
                );
            }
            Some(text)
        }
        None => None,
    };

    let mut app_entries = Vec::new();
    if let Some(app_dir) = &args.app_dir {
        collect_app_tree(app_dir, &args.app_name, &mut app_entries)?;
    }

    let block = u64::from(NX_DEFAULT_BLOCK_SIZE);
    let need = firmware::needed(&plan, block)
        + personalized.as_ref().map_or(0, |p| p.needed_bytes(block))
        + extra_bytes(
            block,
            &app_entries,
            stage1_bytes.as_deref(),
            step2_template.as_deref(),
        )
        + METADATA_RESERVE;
    println!(
        "  space: {} MB needed, {} MB container size",
        need >> 20,
        dev_size >> 20
    );
    if dev_size < need {
        refuse!(
            "{} is too small ({} MB) for this stub ({} MB needed)",
            args.device.display(),
            dev_size >> 20,
            need >> 20
        );
    }
    let headroom = dev_size - need;
    if headroom < RECOMMENDED_1TR_HEADROOM {
        println!(
            "  note: only {} MB remains after creation; 1TR enrollment typically needs {} MB+ of headroom",
            headroom >> 20,
            RECOMMENDED_1TR_HEADROOM >> 20
        );
    }

    let data_name = format!("{} - Data", args.name);
    let (bs_source, bs_len) = plan
        .basesystem
        .as_ref()
        .expect("create always requires a BaseSystem");

    let max_volumes = max_file_systems_for_size(dev_size);

    let build_preboot_ops = |vgid_str: &str| -> Vec<Op> {
        let mut ops = vec![Op::Mkdir {
            path: vgid_str.to_string(),
        }];
        let bundle_dir = format!("{vgid_str}/{}", plan.restore_path);
        let mut pre_dirs = BTreeSet::new();
        pre_dirs.insert(vgid_str.to_lowercase());
        push_parent_dirs(&bundle_dir, &mut pre_dirs, &mut ops);
        ops.extend(firmware::bundle_ops(&bundle_dir, &plan.bundle));
        if let Some(pb) = &personalized {
            ops.extend(pb.preboot_ops(vgid_str));
        }
        if let Some(owner) = &args.owner {
            // A new group has no owner files to back up, so nothing can be refused.
            ops.extend(
                crate::owner::sync_ops(vgid_str, (false, false), owner, &[], &[])
                    .expect("a new group has no backups to name"),
            );
        }
        ops
    };

    let build_recovery_ops = |vgid_str: &str| -> Vec<Op> {
        let mut ops = vec![
            Op::Mkdir {
                path: vgid_str.to_string(),
            },
            Op::Mkdir {
                path: format!("{vgid_str}/usr"),
            },
            Op::Mkdir {
                path: format!("{vgid_str}/usr/standalone"),
            },
            Op::Mkdir {
                path: format!("{vgid_str}/usr/standalone/firmware"),
            },
            Op::Write {
                path: format!("{vgid_str}/{}", firmware::BASESYSTEM),
                content: Content::Stream {
                    len: *bs_len,
                    fill: firmware::basesystem_fill(bs_source, args.ipsw.clone()),
                },
                mode: 0o644,
            },
        ];
        if let Some(pb) = &personalized {
            ops.extend(pb.recovery_ops(vgid_str));
        }
        ops
    };

    if !args.commit {
        let vgid_preview = args
            .vgid
            .map(|u| uuid_text(&u))
            .unwrap_or_else(|| "<generated-vgid>".into());
        let preboot_preview = "<generated-preboot-uuid>";
        println!("plan only: nothing is written without --commit");
        println!(
            "  format container {} ({} MB, block size {}, max volumes {})",
            args.container_uuid
                .map(|u| uuid_text(&u))
                .unwrap_or_else(|| "<generated>".into()),
            dev_size >> 20,
            NX_DEFAULT_BLOCK_SIZE,
            max_volumes
        );
        println!(
            "  create volume slot 0: {data_name:?} (role Data, uuid {vgid_preview}, {})",
            if keys.is_some() {
                "encrypted under new Secure Enclave keys, with the container's media key"
            } else {
                "unencrypted"
            }
        );
        println!(
            "  create volume slot 1: {:?} (role System, grouped with slot 0, root 0:0 0755)",
            args.name
        );
        println!("  create volume slot 2: \"Preboot\" (role Preboot)");
        println!("  create volume slot 3: \"Recovery\" (role Recovery)");

        let preboot_ops = build_preboot_ops(&vgid_preview);
        let recovery_ops = build_recovery_ops(&vgid_preview);
        let system_ops = build_system_ops(
            &plan,
            &vgid_preview,
            preboot_preview,
            args,
            &app_entries,
            stage1_bytes.as_deref(),
            step2_template.as_deref(),
        );
        let preboot_label = if personalized.is_some() {
            "populate Restore bundle and personalized boot/<nsih>"
        } else {
            "populate Restore bundle"
        };
        let recovery_label = if personalized.is_some() {
            "populate BaseSystem and personalized boot/<nsih>"
        } else {
            "populate BaseSystem"
        };
        edit::write_plan(out, Role::Preboot, preboot_label, &preboot_ops);
        edit::write_plan(out, Role::Recovery, recovery_label, &recovery_ops);
        edit::write_plan(out, Role::System, "populate System stub (armed)", &system_ops);
        return Ok(());
    }

    // 1. Format the APFS container with Data as the first volume so its UUID
    //    becomes the volume group UUID (matching Apple's convention).
    let mut data_opts = VolumeOptions::new(&data_name);
    data_opts.role = VolumeRole::DATA;
    data_opts.uuid = args.vgid;
    let cx = match &keys {
        None => {
            // A plain Data volume still replaces a container whose volumes
            // may have keys in the enclave: retire them when the key device
            // is there (a partition only; keyed reads need one).
            let partition = fs::metadata(&args.device)?.file_type().is_block_device();
            let key_dev = if partition { keys::Keys::open()? } else { None };
            let key_src = key_dev.as_ref().map(|keys| keys::KeysOn {
                keys,
                fd: file_dev.as_raw_fd(),
            });
            let old_keys = if partition {
                old_volume_keys(&dev, key_src.as_ref().map(|k| k as &dyn keys::KeySource))?
            } else {
                Vec::new()
            };
            let cx = format_container(
                Arc::clone(&dev),
                FormatOptions {
                    block_size: NX_DEFAULT_BLOCK_SIZE,
                    block_count: None,
                    uuid: args.container_uuid,
                    max_file_systems: Some(max_volumes),
                    initial_volume: Some(data_opts),
                },
            )?;
            if let Some(k) = &key_src {
                retire_old_volume_keys(k, &old_keys);
            }
            cx
        }
        Some(keys) => {
            // Read before the format; format_encrypted retires them (the one
            // under a reused Data UUID before its new key is made).
            let src = keys::KeysOn {
                keys,
                fd: file_dev.as_raw_fd(),
            };
            let old_keys = old_volume_keys(&dev, Some(&src))?;
            format_encrypted(
                &dev,
                &src,
                data_opts,
                max_volumes,
                args.container_uuid,
                &plan.release.build,
                &old_keys,
            )?
        }
    };

    // 2. Create System joined to Data's volume group (sets VOLGRP_SYSTEM_INO_SPACE
    //    on both, starts System at SYSTEM_INO_SPACE_BASE + FIRST_USER_ID, and
    //    leaves System's root inode root:wheel 0755).
    let mut sys_opts = VolumeOptions::new(&args.name);
    sys_opts.role = VolumeRole::SYSTEM;
    sys_opts.group_with = Some(VolumeSelector {
        slot: Some(0),
        uuid: None,
    });
    let (sys_oid, cx) = create_volume(&cx, sys_opts)?;

    // 3. Create Preboot and Recovery volumes.
    let mut pre_opts = VolumeOptions::new("Preboot");
    pre_opts.role = VolumeRole::PREBOOT;
    let (pre_oid, cx) = create_volume(&cx, pre_opts)?;

    let mut rec_opts = VolumeOptions::new("Recovery");
    rec_opts.role = VolumeRole::RECOVERY;
    let (rec_oid, cx) = create_volume(&cx, rec_opts)?;

    let data_sb = apfuse_fs::Volume::superblock_in_slot(&cx, 0)?;
    let pre_sb = apfuse_fs::Volume::superblock_in_slot(&cx, 2)?;
    let vgid_text = uuid_text(&data_sb.volume_group_id);
    let preboot_uuid_text = uuid_text(&pre_sb.vol_uuid);
    let container_uuid_text = uuid_text(&cx.superblock().uuid);

    println!(
        "Formatted container {container_uuid_text} (volume group {vgid_text}, checkpoint {})",
        cx.xid()
    );

    // 4. Populate Preboot: /<vgid>/Restore/... and (when personalized) /<vgid>/boot/<nsih>/... + boot/active.
    let preboot_ops = build_preboot_ops(&vgid_text);
    let preboot_label = if personalized.is_some() {
        "populate Restore bundle and personalized boot/<nsih>"
    } else {
        "populate Restore bundle"
    };
    edit::write_plan(out, Role::Preboot, preboot_label, &preboot_ops);
    let (xid, cx, _) = edit::apply_volume(&dev, &cx, Role::Preboot, pre_oid, &preboot_ops)?;
    let _ = writeln!(out, "    committed as checkpoint {xid} and read back");

    // 5. Populate Recovery: BaseSystem and (when personalized) /<vgid>/boot/<nsih>/... + symlink + boot/active.
    let recovery_ops = build_recovery_ops(&vgid_text);
    let recovery_label = if personalized.is_some() {
        "populate BaseSystem and personalized boot/<nsih>"
    } else {
        "populate BaseSystem"
    };
    edit::write_plan(out, Role::Recovery, recovery_label, &recovery_ops);
    let (xid, cx, _) = edit::apply_volume(&dev, &cx, Role::Recovery, rec_oid, &recovery_ops)?;
    let _ = writeln!(out, "    committed as checkpoint {xid} and read back");

    // 6. Populate System: plists, bootcaches, /Restore symlink, optional Stage 1
    //    / step2.sh / app bundle, and armed .IAPhysicalMedia.
    let system_ops = build_system_ops(
        &plan,
        &vgid_text,
        &preboot_uuid_text,
        args,
        &app_entries,
        stage1_bytes.as_deref(),
        step2_template.as_deref(),
    );
    edit::write_plan(out, Role::System, "populate System stub (armed)", &system_ops);
    let (xid, _, _) = edit::apply_volume(&dev, &cx, Role::System, sys_oid, &system_ops)?;
    let _ = writeln!(out, "    committed as checkpoint {xid} and read back");

    // 7. Reopen through Stub::open and verify all stub invariants end to end.
    let stub = Stub::open(dev)?;
    let sys_vol = stub.volume(Role::System)?;
    let root_ino = sys_vol.inode_required(ino::ROOT_DIR)?;
    let root_stat = sys_vol.stat(&root_ino)?;
    if root_stat.uid != 0 || root_stat.gid != 0 || (root_stat.mode & 0o7777) != 0o755 {
        return Err(crate::Error::Verify(format!(
            "System volume root is {}:{} {:04o}, expected 0:0 0755",
            root_stat.uid,
            root_stat.gid,
            root_stat.mode & 0o7777
        )));
    }
    let bundle_rel = format!("{vgid_text}/{}", plan.restore_path);
    firmware::check_bundle(&stub, &bundle_rel, &plan)?;
    let expected_restore_target = format!("/Volumes/Preboot/{bundle_rel}");
    let Some(restore_link) = stub::find(&sys_vol, &plan.restore_path)? else {
        return Err(crate::Error::Verify(format!(
            "System:/{} Restore symlink missing",
            plan.restore_path
        )));
    };
    if restore_link.kind != Kind::Symlink
        || sys_vol.readlink(restore_link.id)?.as_deref()
            != Some(expected_restore_target.as_bytes())
    {
        return Err(crate::Error::Verify(format!(
            "System:/{} Restore symlink target mismatch (expected {expected_restore_target})",
            plan.restore_path
        )));
    }
    if let Some(pb) = &personalized {
        for role in [Role::Preboot, Role::Recovery] {
            let active = boot::active(&stub, role)?;
            if active.as_deref() != Some(pb.nsih.as_str()) {
                return Err(crate::Error::Verify(format!(
                    "{}:/{vgid_text}/boot/active is {:?}, expected {}",
                    role.name(),
                    active,
                    pb.nsih
                )));
            }
            let check = boot::check_dir_with_layout(&stub, role, &pb.nsih, &pb.layout)?;
            if !check.named_by_ticket
                || !check.mismatched.is_empty()
                || check.objects != pb.stitched_count
                || check.raw_objects != pb.raw_count
            {
                return Err(crate::Error::Verify(format!(
                    "{}:/{vgid_text}/boot/{} failed check (named_by_ticket={}, objects={}/{}, raw_objects={}/{}, mismatched={:?})",
                    role.name(),
                    short(&pb.nsih),
                    check.named_by_ticket,
                    check.objects,
                    pb.stitched_count,
                    check.raw_objects,
                    pb.raw_count,
                    check.mismatched
                )));
            }
        }
        let rec_vol = stub.volume(Role::Recovery)?;
        let link_path = format!("{vgid_text}/boot/{}/{}", pb.nsih, firmware::BASESYSTEM);
        let Some(link_node) = stub::find(&rec_vol, &link_path)? else {
            return Err(crate::Error::Verify(format!(
                "Recovery:/{link_path} BaseSystem symlink missing"
            )));
        };
        if link_node.kind != Kind::Symlink
            || rec_vol.readlink(link_node.id)?.as_deref()
                != Some(tss::RECOVERY_BASESYSTEM_LINK.as_bytes())
        {
            return Err(crate::Error::Verify(format!(
                "Recovery:/{link_path} BaseSystem symlink target mismatch"
            )));
        }
    }
    let sys_state = SystemState::read(&stub)?;
    if sys_state.markers() != Markers::Armed {
        return Err(crate::Error::Verify(format!(
            "new stub markers are {:?}, expected Armed",
            sys_state.markers()
        )));
    }
    apfuse_fs::allocator::Allocator::check_allocation(&stub.cx)
        .map_err(|e| crate::Error::Verify(format!("allocation maps: {e}")))?;

    if let Some(pb) = &personalized {
        println!(
            "\nCreated personalized stub container {} (volume group {}) for macOS {} ({}), boot nsih {} ({} IMG4 objects).",
            uuid_text(&stub.uuid),
            vgid_text,
            plan.release.version,
            plan.release.build,
            short(&pb.nsih),
            pb.stitched_count
        );
    } else {
        println!(
            "\nCreated unpersonalized stub container {} (volume group {}) for macOS {} ({}), global ticket nsih {}.",
            uuid_text(&stub.uuid),
            vgid_text,
            plan.release.version,
            plan.release.build,
            short(&plan.nsih)
        );
    }
    println!("  Data     {}", uuid_text(&stub.vol(Role::Data).uuid));
    println!("  System   {}", uuid_text(&stub.vol(Role::System).uuid));
    println!("  Preboot  {}", uuid_text(&stub.vol(Role::Preboot).uuid));
    println!("  Recovery {}", uuid_text(&stub.vol(Role::Recovery).uuid));
    print_handoff_steps(&args.name, &vgid_text, personalized.is_some(), args.owner.is_some());
    Ok(())
}

fn handoff_steps_text(name: &str, vgid: &str, personalized: bool, owner_written: bool) -> String {
    let owner = if owner_written {
        format!(
            "\n  Owner files written from the macOS install (Preboot/{vgid}/var/db). If the macOS owner\n  \
             changes before Finish Installation, re-run `aurora-stub owner-sync`."
        )
    } else {
        "\n  Owner files NOT written: run `aurora-stub owner-sync` (--owner-container <macOS container>\n  \
         --owner-mount <its Preboot, mounted read only>) before Finish Installation, so bputil in the\n  \
         stub's 1TR finds the Mac owner; run it again if the macOS owner changes."
            .to_string()
    };
    let steps = if personalized {
        format!(
            "\nNext steps (container creation and Linux TSS personalization complete):\n  \
             1. Ensure the partition's GPT type GUID is 7C3457EF-0000-11AA-AA11-00306543ECAC (Apple APFS).\n  \
             2. Create the paired-recovery LocalPolicy (`iSCPreboot/{vgid}/LocalPolicy`) from Linux with the\n     \
                separate `aurora-stub policy` command; `aurora-stub create` does not write `iSCPreboot`.\n  \
             3. Once the stub has a paired-recovery LocalPolicy, complete One True recoveryOS (1TR)\n     \
                enrollment for \"{name}\" (shut down, wait 25 seconds, press and hold the power button\n     \
                until \"Loading startup options...\" appears, select \"{name}\", and authenticate as a\n     \
                Mac owner via Finish Installation / step2.sh) to:\n     \
                - set Permissive Security (`bputil -nc -v {vgid}` or `bputil -nca -v {vgid}`),\n     \
                - enroll Stage 1 (`kmutil configure-boot -c <stage1> -v \"/Volumes/{name}\"`,\n       \
                  adding `--compress` on chips with an execute window), and\n     \
                - flip `.IAPhysicalMedia` -> `IAPhysicalMedia-disabled.plist` and\n       \
                  `SystemVersion-disabled.plist` -> `SystemVersion.plist`.\n  \
             Note: pick the stub once in the boot picker first (its \"verify startup disk\" authorization\n  \
             writes the main policy). Its own 1TR opens only while it is the default startup disk (a\n  \
             picker pick or a one-shot opens the default's 1TR), so make it the default only for the\n  \
             enrollment, with `bless --mount /Volumes/\"{name}\" --setBoot` (Startup Disk refuses a stub that\n  \
             is awaiting installation), and restore the previous default right after kmutil or on any failure."
        )
    } else {
        format!(
            "\nNote: --no-personalize was set, so Preboot/{vgid}/boot/<nsih> and Recovery/{vgid}/boot/<nsih>\n  \
             were not materialized. Re-run with --isc <iSCPreboot>, --ecid <hex>, or --apticket <im4m>\n  \
             to personalize the stub's boot objects from Linux before LocalPolicy creation and 1TR enrollment."
        )
    };
    steps + &owner
}

fn print_handoff_steps(name: &str, vgid: &str, personalized: bool, owner_written: bool) {
    println!("{}", handoff_steps_text(name, vgid, personalized, owner_written));
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::io::{BufRead, BufReader, Read, Write};
    use std::net::TcpListener;
    use std::sync::atomic::{AtomicU64, Ordering};
    use std::thread;

    use apfuse_core::volume::feature;
    use apfuse_fs::FileDevice;

    const SYSTEM_INO_SPACE_BASE: u64 = 0x0fff_ffff_0000_0000;
    const TEST_ECID: u64 = 0x0012_3456_789A_BCDE;
    const TEST_BOARD_ID: u64 = 0x0a;
    const TEST_CHIP_ID: u64 = 0x8112;
    const TEST_SECURITY_DOMAIN: u64 = 1;

    use crate::hash::{hex_upper, sha384};
    use crate::image4::tests::{boolean, im4m, im4p, im4p_with_desc, int, int_u64, octets};
    use crate::inspect;
    use crate::session::{Options, Session};
    use crate::zip::tests::archive;

    static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

    struct TempDir(PathBuf);

    impl TempDir {
        fn new(tag: &str) -> Self {
            let id = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
            let dir = std::env::temp_dir().join(format!(
                "aurora-stub-create-test-{}-{}-{tag}",
                std::process::id(),
                id
            ));
            let _ = fs::remove_dir_all(&dir);
            fs::create_dir_all(&dir).expect("create temp test dir");
            Self(dir)
        }

        fn path(&self) -> &Path {
            &self.0
        }
    }

    impl Drop for TempDir {
        fn drop(&mut self) {
            let _ = fs::remove_dir_all(&self.0);
        }
    }

    fn udif_bytes(total_len: usize) -> Vec<u8> {
        let mut out = vec![0x5au8; total_len.max(1024)];
        let koly_at = out.len() - 512;
        out[koly_at..koly_at + 4].copy_from_slice(b"koly");
        out
    }

    #[derive(Default)]
    struct FixtureOpts {
        personalize_ecid: bool,
        tamper_ibss: bool,
        bad_basesystem: bool,
        ota_marker: bool,
        restore_bundle_path: Option<Value>,
        /// Optional extra `iBSS` BootObjects entry `(DestinationPath, ManifestRule)`.
        ibss_boot_object: Option<(&'static str, i128)>,
        /// Optional extra absent-component BootObjects entries `(key, DestinationPath, ManifestRule)`.
        absent_boot_objects: Vec<(&'static str, &'static str, i128)>,
        /// Include a non-IM4P `Ap,ExclaveOS` (`.dmg.aea`, `ManifestRule = 0`) plus
        /// its three IM4P sidecars (`.integrity_catalog`, `.trustcache`, `.root_hash`).
        include_exclave_os: bool,
        /// Include T6050-style `Wireless1,*` members that all name one raw,
        /// non-IM4P `ftab.bin` (`WIRELESS_FTAB`). Only `Wireless1,RTKitOS`
        /// can be a BootObject; see `wireless_rtkitos_boot_object`.
        wireless_ftab_members: bool,
        /// With `wireless_ftab_members`: declare `Wireless1,RTKitOS` as a
        /// `ManifestRule = 0` BootObject, as the T6050 `bootcaches.plist` does.
        wireless_rtkitos_boot_object: bool,
        product_version: Option<&'static str>,
        build_version: Option<&'static str>,
        iboot_desc: Option<&'static [u8]>,
    }

    /// The one raw file every T6050 `Wireless1,*` identity member names.
    const WIRELESS_FTAB: &str = "Firmware/t2026macG1/Release/ftab.bin";
    const WIRELESS_FTAB_BYTES: &[u8] = b"rkosftab\x00\x00\x00\x00synthetic-wireless-ftab";

    struct SyntheticDigests {
        ibss: [u8; 48],
        ibot: [u8; 48],
        dcp2: [u8; 48],
        extra: Vec<([u8; 4], [u8; 48])>,
    }

    fn write_synthetic_ipsw(path: &Path, opts: &FixtureOpts) -> SyntheticDigests {
        let mut ibss = im4p(b"ibss", b"synthetic-ibss-firmware");
        let ibss_digest = sha384(&ibss);
        let ibot = match opts.iboot_desc {
            Some(desc) => im4p_with_desc(b"ibot", desc, b"synthetic-iboot-firmware"),
            None => im4p(b"ibot", b"synthetic-iboot-firmware"),
        };
        let ibot_digest = sha384(&ibot);
        let dcpf = im4p(b"dcpf", b"synthetic-dcp-firmware");
        let dcp2_digest = crate::image4::Im4p::parse(&dcpf)
            .unwrap()
            .digest_as(*b"dcp2");

        let mut extra_digests: Vec<([u8; 4], [u8; 48])> = Vec::new();
        let exclave_aea = b"AEA1\x00\x00\x00\x00synthetic-exclaveos-dmg-aea-payload".to_vec();
        let exclave_ic = im4p(b"exic", b"synthetic-exclave-integrity-catalog");
        let exclave_tc = im4p(b"extc", b"synthetic-exclave-trustcache");
        let exclave_rv = im4p(b"exrv", b"synthetic-exclave-root-hash");
        let exclave_ic_d = sha384(&exclave_ic);
        let exclave_tc_d = sha384(&exclave_tc);
        let exclave_rv_d = sha384(&exclave_rv);
        if opts.include_exclave_os {
            extra_digests.push((*b"exic", exclave_ic_d));
            extra_digests.push((*b"extc", exclave_tc_d));
            extra_digests.push((*b"exrv", exclave_rv_d));
        }

        let mut manp: Vec<(&[u8; 4], Vec<u8>)> = vec![
            (b"BORD", int_u64(TEST_BOARD_ID)),
            (b"CHIP", int_u64(TEST_CHIP_ID)),
            (b"SDOM", int_u64(TEST_SECURITY_DOMAIN)),
        ];
        if opts.personalize_ecid {
            manp.push((b"ECID", int(0x42)));
        }
        let mut ticket_objs: Vec<(&[u8; 4], [u8; 48])> = vec![
            (b"ibss", ibss_digest),
            (b"ibot", ibot_digest),
            (b"dcp2", dcp2_digest),
        ];
        for (tag, d) in &extra_digests {
            ticket_objs.push((tag, *d));
        }
        let ticket = im4m(&manp, &ticket_objs);
        if opts.tamper_ibss {
            let last = ibss.len() - 1;
            ibss[last] ^= 0xff;
        }

        let prod_ver = opts.product_version.unwrap_or("13.5");
        let build_ver = opts.build_version.unwrap_or("22G74");
        let mut manifest_entries = vec![
            (
                "iBSS".into(),
                Value::Dict(vec![
                    ("Digest".into(), Value::Data(ibss_digest.to_vec())),
                    ("Trusted".into(), Value::Bool(true)),
                    (
                        "Info".into(),
                        Value::Dict(vec![(
                            "Path".into(),
                            Value::String("Firmware/dfu/iBSS.im4p".into()),
                        )]),
                    ),
                ]),
            ),
            (
                "iBoot".into(),
                Value::Dict(vec![
                    ("Digest".into(), Value::Data(ibot_digest.to_vec())),
                    ("Trusted".into(), Value::Bool(true)),
                    (
                        "Info".into(),
                        Value::Dict(vec![(
                            "Path".into(),
                            Value::String("Firmware/all_flash/iBoot.j413.RELEASE.im4p".into()),
                        )]),
                    ),
                ]),
            ),
            (
                "Ap,DCP2".into(),
                Value::Dict(vec![
                    ("Digest".into(), Value::Data(dcp2_digest.to_vec())),
                    ("Trusted".into(), Value::Bool(true)),
                    (
                        "Info".into(),
                        Value::Dict(vec![
                            ("Path".into(), Value::String("Firmware/dcp/dcp.im4p".into())),
                            ("Img4PayloadType".into(), Value::String("dcp2".into())),
                        ]),
                    ),
                ]),
            ),
            (
                "BaseSystem".into(),
                Value::Dict(vec![(
                    "Info".into(),
                    Value::Dict(vec![(
                        "Path".into(),
                        Value::String("012-34567-001.dmg".into()),
                    )]),
                )]),
            ),
        ];
        if opts.include_exclave_os {
            manifest_entries.extend([
                (
                    "Ap,ExclaveOS".into(),
                    Value::Dict(vec![
                        ("Digest".into(), Value::Data(vec![0xaa; 48])),
                        ("Trusted".into(), Value::Bool(true)),
                        (
                            "Info".into(),
                            Value::Dict(vec![(
                                "Path".into(),
                                Value::String("141-12144-174.dmg.aea".into()),
                            )]),
                        ),
                    ]),
                ),
                (
                    "Ap,ExclaveOSIntegrityCatalog".into(),
                    Value::Dict(vec![
                        ("Digest".into(), Value::Data(exclave_ic_d.to_vec())),
                        ("Trusted".into(), Value::Bool(true)),
                        (
                            "Info".into(),
                            Value::Dict(vec![(
                                "Path".into(),
                                Value::String(
                                    "Firmware/141-12144-174.dmg.aea.integrity_catalog".into(),
                                ),
                            )]),
                        ),
                    ]),
                ),
                (
                    "Ap,ExclaveOSTrustCache".into(),
                    Value::Dict(vec![
                        ("Digest".into(), Value::Data(exclave_tc_d.to_vec())),
                        ("Trusted".into(), Value::Bool(true)),
                        (
                            "Info".into(),
                            Value::Dict(vec![(
                                "Path".into(),
                                Value::String("Firmware/141-12144-174.dmg.aea.trustcache".into()),
                            )]),
                        ),
                    ]),
                ),
                (
                    "Ap,ExclaveOSVolume".into(),
                    Value::Dict(vec![
                        ("Digest".into(), Value::Data(exclave_rv_d.to_vec())),
                        ("Trusted".into(), Value::Bool(true)),
                        (
                            "Info".into(),
                            Value::Dict(vec![(
                                "Path".into(),
                                Value::String("Firmware/141-12144-174.dmg.aea.root_hash".into()),
                            )]),
                        ),
                    ]),
                ),
            ]);
        }
        if opts.wireless_ftab_members {
            // As in the T6050 identities: every `Wireless1,*` member names the
            // same raw ftab, and `Wireless1,RTKitOS` is the only BootObject.
            for key in ["Wireless1,ACIBT", "Wireless1,RTKitOS", "Wireless1,ACIWIFI"] {
                manifest_entries.push((
                    key.into(),
                    Value::Dict(vec![
                        ("Digest".into(), Value::Data(vec![0xbb; 48])),
                        ("Trusted".into(), Value::Bool(true)),
                        (
                            "Info".into(),
                            Value::Dict(vec![("Path".into(), Value::String(WIRELESS_FTAB.into()))]),
                        ),
                    ]),
                ));
            }
        }
        let manifest = Value::Dict(vec![
            ("ProductVersion".into(), Value::String(prod_ver.into())),
            ("ProductBuildVersion".into(), Value::String(build_ver.into())),
            (
                "BuildIdentities".into(),
                Value::Array(vec![
                    Value::Dict(vec![
                        ("ApBoardID".into(), Value::String("0x0a".into())),
                        ("ApChipID".into(), Value::String("0x8112".into())),
                        ("ApSecurityDomain".into(), Value::String("0x1".into())),
                        (
                            "Info".into(),
                            Value::Dict(vec![
                                ("DeviceClass".into(), Value::String("j413ap".into())),
                                ("RestoreBehavior".into(), Value::String("Erase".into())),
                                ("Variant".into(), Value::String("macOS Customer".into())),
                            ]),
                        ),
                        ("Manifest".into(), Value::Dict(manifest_entries)),
                    ]),
                    // Second identity for another board to ensure reduction to 1 identity.
                    Value::Dict(vec![
                        ("ApBoardID".into(), Value::String("0x04".into())),
                        ("ApChipID".into(), Value::String("0x8112".into())),
                        ("ApSecurityDomain".into(), Value::String("0x1".into())),
                        (
                            "Info".into(),
                            Value::Dict(vec![
                                ("DeviceClass".into(), Value::String("j274ap".into())),
                                ("RestoreBehavior".into(), Value::String("Erase".into())),
                                ("Variant".into(), Value::String("macOS Customer".into())),
                            ]),
                        ),
                        ("Manifest".into(), Value::Dict(vec![])),
                    ]),
                ]),
            ),
        ]);
        let manifest_xml = plist::to_xml(&manifest);

        let sys_ver = plist::to_xml(&Value::Dict(vec![
            ("ProductBuildVersion".into(), Value::String(build_ver.into())),
            ("ProductName".into(), Value::String("macOS".into())),
            ("ProductUserVisibleVersion".into(), Value::String(prod_ver.into())),
            ("ProductVersion".into(), Value::String(prod_ver.into())),
        ]));
        let restore_ver = plist::to_xml(&Value::Dict(vec![(
            "ProductBuildVersion".into(),
            Value::String(build_ver.into()),
        )]));
        let platform = plist::to_xml(&Value::Dict(vec![(
            "SupportedModelProperties".into(),
            Value::Array(vec![Value::String("j413ap".into())]),
        )]));
        let mut boot_objects = vec![
            (
                "iBoot".into(),
                Value::Dict(vec![
                    (
                        "DestinationPath".into(),
                        Value::String("./usr/standalone/firmware/iBoot.img4".into()),
                    ),
                    ("ManifestRule".into(), Value::Integer(1)),
                ]),
            ),
            (
                "Ap,DCP2".into(),
                Value::Dict(vec![
                    (
                        "DestinationPath".into(),
                        Value::String("./usr/standalone/firmware/FUD/DCP.img4".into()),
                    ),
                    ("ManifestRule".into(), Value::Integer(1)),
                ]),
            ),
        ];
        if let Some((dest_path, rule)) = opts.ibss_boot_object {
            boot_objects.push((
                "iBSS".into(),
                Value::Dict(vec![
                    ("DestinationPath".into(), Value::String(dest_path.into())),
                    ("ManifestRule".into(), Value::Integer(rule)),
                ]),
            ));
        }
        for &(key, dest_path, rule) in &opts.absent_boot_objects {
            boot_objects.push((
                key.into(),
                Value::Dict(vec![
                    ("DestinationPath".into(), Value::String(dest_path.into())),
                    ("ManifestRule".into(), Value::Integer(rule)),
                ]),
            ));
        }
        if opts.wireless_ftab_members && opts.wireless_rtkitos_boot_object {
            boot_objects.push((
                "Wireless1,RTKitOS".into(),
                Value::Dict(vec![
                    (
                        "DestinationPath".into(),
                        Value::String("./usr/standalone/firmware/Centauri/ftab.bin".into()),
                    ),
                    ("ManifestRule".into(), Value::Integer(0)),
                ]),
            ));
        }
        if opts.include_exclave_os {
            boot_objects.extend([
                (
                    "Ap,ExclaveOS".into(),
                    Value::Dict(vec![
                        (
                            "DestinationPath".into(),
                            Value::String("./usr/standalone/firmware/FUD/Ap,ExclaveOS.dmg".into()),
                        ),
                        ("ManifestRule".into(), Value::Integer(0)),
                    ]),
                ),
                (
                    "Ap,ExclaveOSIntegrityCatalog".into(),
                    Value::Dict(vec![
                        (
                            "DestinationPath".into(),
                            Value::String(
                                "./usr/standalone/firmware/FUD/Ap,ExclaveOSIntegrityCatalog.img4"
                                    .into(),
                            ),
                        ),
                        ("ManifestRule".into(), Value::Integer(1)),
                    ]),
                ),
                (
                    "Ap,ExclaveOSTrustCache".into(),
                    Value::Dict(vec![
                        (
                            "DestinationPath".into(),
                            Value::String(
                                "./usr/standalone/firmware/FUD/Ap,ExclaveOSTrustCache.img4".into(),
                            ),
                        ),
                        ("ManifestRule".into(), Value::Integer(1)),
                    ]),
                ),
                (
                    "Ap,ExclaveOSVolume".into(),
                    Value::Dict(vec![
                        (
                            "DestinationPath".into(),
                            Value::String(
                                "./usr/standalone/firmware/FUD/Ap,ExclaveOSVolume.img4".into(),
                            ),
                        ),
                        ("ManifestRule".into(), Value::Integer(1)),
                    ]),
                ),
            ]);
        }
        let mut bless2_entries = vec![("BootObjects".into(), Value::Dict(boot_objects))];
        if let Some(rbp) = &opts.restore_bundle_path {
            bless2_entries.push(("RestoreBundlePath".into(), rbp.clone()));
        }
        let bootcaches = plist::to_xml(&Value::Dict(vec![(
            "bless2".into(),
            Value::Dict(bless2_entries),
        )]));
        let basesystem = if opts.bad_basesystem {
            vec![0u8; 4096]
        } else {
            udif_bytes(16 * 1024)
        };

        let mut members: Vec<(&str, &[u8], u32)> = vec![
            ("BuildManifest.plist", &manifest_xml, 0o100644),
            ("SystemVersion.plist", &sys_ver, 0o100644),
            ("RestoreVersion.plist", &restore_ver, 0o100644),
            ("PlatformSupport.plist", &platform, 0o100644),
            ("usr/standalone/bootcaches.plist", &bootcaches, 0o100644),
            ("Firmware/dfu/iBSS.im4p", &ibss, 0o100644),
            ("Firmware/all_flash/iBoot.j413.RELEASE.im4p", &ibot, 0o100644),
            ("Firmware/dcp/dcp.im4p", &dcpf, 0o100644),
            (
                "Firmware/Manifests/restore/macOS Customer/apticket.j413ap.im4m",
                &ticket,
                0o100644,
            ),
            ("BootabilityBundle/Restore/Bootability/", b"", 0o040755),
            (
                "BootabilityBundle/Restore/Bootability/Bootability.framework/",
                b"",
                0o040755,
            ),
            (
                "BootabilityBundle/Restore/Bootability/Bootability.framework/Versions/",
                b"",
                0o040755,
            ),
            (
                "BootabilityBundle/Restore/Bootability/Bootability.framework/Versions/A/",
                b"",
                0o040755,
            ),
            (
                "BootabilityBundle/Restore/Bootability/Bootability.framework/Versions/A/Bootability",
                b"bootability-bin",
                0o100755,
            ),
            (
                "BootabilityBundle/Restore/Bootability/Bootability.framework/Versions/Current",
                b"A",
                0o120755,
            ),
            (
                "BootabilityBundle/Restore/Firmware/Bootability.dmg.trustcache",
                b"trustcache-bytes",
                0o100644,
            ),
            ("012-34567-001.dmg", &basesystem, 0o100644),
        ];
        if opts.include_exclave_os {
            members.extend([
                ("141-12144-174.dmg.aea", exclave_aea.as_slice(), 0o100644),
                (
                    "Firmware/141-12144-174.dmg.aea.integrity_catalog",
                    exclave_ic.as_slice(),
                    0o100644,
                ),
                (
                    "Firmware/141-12144-174.dmg.aea.trustcache",
                    exclave_tc.as_slice(),
                    0o100644,
                ),
                (
                    "Firmware/141-12144-174.dmg.aea.root_hash",
                    exclave_rv.as_slice(),
                    0o100644,
                ),
            ]);
        }
        if opts.wireless_ftab_members {
            members.push((WIRELESS_FTAB, WIRELESS_FTAB_BYTES, 0o100644));
        }
        if opts.ota_marker {
            members.push(("AssetData/boot/BuildManifest.plist", &manifest_xml, 0o100644));
        }
        let zip_bytes = archive(&members);
        fs::write(path, zip_bytes).expect("write synthetic ipsw");
        SyntheticDigests {
            ibss: ibss_digest,
            ibot: ibot_digest,
            dcp2: dcp2_digest,
            extra: extra_digests,
        }
    }

    fn blank_image(path: &Path, size: u64) {
        let f = fs::File::create(path).expect("create image");
        f.set_len(size).expect("size image");
    }

    /// Copy `src` to a fresh inode at `dst` (removing `src`) so no earlier
    /// `FileDevice` `LOCK_EX` descriptor can transiently collide with a
    /// concurrent test thread's `fork`/`exec` of `curl`.
    fn refresh_inode(path: &Path) {
        let tmp = path.with_extension("fresh");
        fs::copy(path, &tmp).expect("copy to fresh inode");
        fs::rename(&tmp, path).expect("replace with fresh inode");
    }

    /// Build a synthetic `iSCPreboot` APFS container image containing
    /// `SFR/current/apticket.der` with the given hardware identity.
    fn write_synthetic_isc(path: &Path, ecid: u64, board_id: u64, chip_id: u64, sdom: u64) {
        use apfuse_fs::ops::NewFile;
        use apfuse_fs::write::VolumeWriter;

        // Build into a staging file and copy to `path` so the returned inode
        // never held an exclusive flock across another test thread's fork/exec.
        let stage = path.with_extension("staging");
        blank_image(&stage, 4 << 20);
        {
            let dev: Arc<dyn apfuse_fs::Device> =
                Arc::new(FileDevice::open(&stage, false).unwrap());
            let mut isc_opts = VolumeOptions::new("iSCPreboot");
            isc_opts.role = VolumeRole::PREBOOT;
            let cx = format_container(
                dev,
                FormatOptions {
                    block_size: NX_DEFAULT_BLOCK_SIZE,
                    block_count: None,
                    uuid: None,
                    max_file_systems: Some(4),
                    initial_volume: Some(isc_opts),
                },
            )
            .unwrap();

            let sfr_ticket = im4m(
                &[
                    (b"ECID", int_u64(ecid)),
                    (b"BORD", int_u64(board_id)),
                    (b"CHIP", int_u64(chip_id)),
                    (b"SDOM", int_u64(sdom)),
                    (b"CPRO", boolean(true)),
                    (b"CSEC", boolean(true)),
                ],
                &[],
            );
            let vol_oid = cx.volume_slots()[0].1;
            let (mut w, mut txn) = VolumeWriter::begin(&cx, vol_oid).unwrap();
            let dir_attrs = NewFile {
                mode: 0o040755,
                uid: 0,
                gid: 0,
                rdev: 0,
            };
            let file_attrs = NewFile {
                mode: 0o100644,
                uid: 0,
                gid: 0,
                rdev: 0,
            };
            let sfr_id = w.create(&mut txn, ino::ROOT_DIR, b"SFR", dir_attrs).unwrap();
            let cur_id = w.create(&mut txn, sfr_id, b"current", dir_attrs).unwrap();
            let file_id = w
                .create(&mut txn, cur_id, b"apticket.der", file_attrs)
                .unwrap();
            w.write_at(&mut txn, file_id, 0, &sfr_ticket).unwrap();
            let sfr_sv = plist::to_xml(&Value::Dict(vec![(
                "ProductVersion".into(),
                Value::String("14.0".into()),
            )]));
            let sv_id = w
                .create(&mut txn, cur_id, b"SystemVersion.plist", file_attrs)
                .unwrap();
            w.write_at(&mut txn, sv_id, 0, &sfr_sv).unwrap();
            let (oid, paddr) = w.finish(&mut txn).unwrap();
            txn.container_omap_put(oid, paddr).unwrap();
            txn.commit().unwrap();
        }
        fs::copy(&stage, path).unwrap();
        let _ = fs::remove_file(&stage);
    }

    struct MockTssServer {
        url: String,
        cacert: PathBuf,
        proxy: tss::test_tls::TlsProxy,
        handle: thread::JoinHandle<()>,
    }

    impl MockTssServer {
        fn join(self) {
            self.proxy.join();
            self.handle.join().unwrap();
        }
    }

    /// Spawn a one-shot local HTTPS mock TSS server that reads the client's XML
    /// plist request over TLS, signs the requested `ApNonce`/`ApECID`/`ApBoardID`/`ApChipID`
    /// into a synthetic `ApImg4Ticket`, and returns a valid TSS response.
    fn spawn_mock_tss_server(
        digests: SyntheticDigests,
        override_ecid: Option<u64>,
        override_nonce: Option<[u8; 32]>,
        status_error: Option<&'static str>,
    ) -> MockTssServer {
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let addr = listener.local_addr().unwrap();
        let handle = thread::spawn(move || {
            let (mut stream, _) = listener.accept().unwrap();
            let mut reader = BufReader::new(stream.try_clone().unwrap());
            let mut content_len = 0usize;
            let mut line = String::new();
            loop {
                line.clear();
                let n = reader.read_line(&mut line).unwrap();
                if n == 0 || line == "\r\n" || line == "\n" {
                    break;
                }
                if let Some((k, v)) = line.split_once(':')
                    && k.eq_ignore_ascii_case("content-length")
                {
                    content_len = v.trim().parse().unwrap();
                }
            }
            let mut body = vec![0u8; content_len];
            reader.read_exact(&mut body).unwrap();
            let req = plist::parse(&body).unwrap();

            let resp_body = if let Some(err_body) = status_error {
                err_body.to_string()
            } else {
                let ecid = override_ecid.unwrap_or_else(|| {
                    u64::try_from(req.get("ApECID").and_then(Value::as_int).unwrap()).unwrap()
                });
                let bord = u64::try_from(req.get("ApBoardID").and_then(Value::as_int).unwrap())
                    .unwrap();
                let chip =
                    u64::try_from(req.get("ApChipID").and_then(Value::as_int).unwrap()).unwrap();
                let sdom =
                    u64::try_from(req.get("ApSecurityDomain").and_then(Value::as_int).unwrap())
                        .unwrap();
                let nonce = override_nonce
                    .map(|n| n.to_vec())
                    .unwrap_or_else(|| req.get("ApNonce").and_then(Value::as_data).unwrap().to_vec());

                let mut objs: Vec<(&[u8; 4], [u8; 48])> = vec![
                    (b"ibss", digests.ibss),
                    (b"ibot", digests.ibot),
                    (b"dcp2", digests.dcp2),
                ];
                for (tag, d) in &digests.extra {
                    objs.push((tag, *d));
                }
                let ticket = im4m(
                    &[
                        (b"ECID", int_u64(ecid)),
                        (b"BORD", int_u64(bord)),
                        (b"CHIP", int_u64(chip)),
                        (b"SDOM", int_u64(sdom)),
                        (b"BNCH", octets(&nonce)),
                        (b"CPRO", boolean(true)),
                        (b"CSEC", boolean(true)),
                    ],
                    &objs,
                );
                let resp_xml = String::from_utf8(plist::to_xml(&Value::Dict(vec![(
                    "ApImg4Ticket".into(),
                    Value::Data(ticket),
                )])))
                .unwrap();
                format!("STATUS=0&MESSAGE=SUCCESS&REQUEST_STRING={resp_xml}")
            };
            let http = format!(
                "HTTP/1.1 200 OK\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{resp_body}",
                resp_body.len()
            );
            stream.write_all(http.as_bytes()).unwrap();
        });
        let proxy = tss::test_tls::TlsProxy::start(Some(addr));
        let url = proxy.url.clone();
        let cacert = proxy.ca_cert().to_path_buf();
        MockTssServer {
            url,
            cacert,
            proxy,
            handle,
        }
    }

    fn base_args(device: PathBuf, ipsw: &Path) -> CreateArgs {
        CreateArgs {
            device,
            container_uuid: None,
            replace_container: None,
            vgid: None,
            data: DataMode::Plain,
            name: "Aurora Linux".into(),
            ipsw: ipsw.to_string_lossy().into_owned(),
            basesystem: None,
            device_class: Some("j413ap".into()),
            board_id: None,
            chip_id: None,
            ecid: None,
            security_domain: None,
            ap_nonce: None,
            sep_nonce: None,
            apticket: None,
            tss_url: None,
            tss_cacert: None,
            no_personalize: false,
            system_firmware: Some("13.5".into()),
            isc: None,
            object: None,
            format: Format::Raw,
            esp_uuid: None,
            chainload: None,
            esp: None,
            step2: None,
            app_name: "Finish Installation.app".into(),
            app_dir: None,
            force: false,
            commit: false,
            owner: None,
        }
    }

    #[test]
    fn parses_device_class_from_dt_compatible() {
        assert_eq!(
            device_class_from_compatible(b"apple,j413\0apple,t8112\0apple,arm-platform\0")
                .as_deref(),
            Some("j413ap")
        );
        assert_eq!(
            device_class_from_compatible(b"apple,j414s\0apple,t6020\0").as_deref(),
            Some("j414sap")
        );
        assert_eq!(
            device_class_from_compatible(b"apple,j615ap\0").as_deref(),
            Some("j615ap")
        );
        assert_eq!(
            device_class_from_compatible(b"apple,arm-platform\0"),
            None
        );
    }

    #[test]
    fn computes_max_file_systems_matching_newfs_apfs() {
        assert_eq!(max_file_systems_for_size(32 << 20), 4);
        assert_eq!(max_file_systems_for_size(2048 << 20), 4);
        assert_eq!(max_file_systems_for_size(2500 << 20), 5);
        assert_eq!(max_file_systems_for_size(2560 << 20), 5);
        assert_eq!(max_file_systems_for_size(5800 << 20), 12);
        assert_eq!(max_file_systems_for_size(100 << 30), 100);
    }

    #[test]
    fn iaphysicalmedia_roundtrips() {
        let xml = iaphysicalmedia_plist("Finish Installation.app");
        let parsed = plist::parse(&xml).expect("valid xml plist");
        assert_eq!(
            parsed.string_at(&["AppName"]),
            Some("Finish Installation.app")
        );
        assert_eq!(parsed.string_at(&["ProductBuildVersion"]), Some("00A191"));
        assert_eq!(parsed.string_at(&["ProductVersion"]), Some("12.1"));
    }

    #[test]
    fn dry_run_leaves_image_untouched() {
        let tmp = TempDir::new("dry-run");
        let ipsw = tmp.path().join("test.ipsw");
        let img = tmp.path().join("stub.img");
        let digests = write_synthetic_ipsw(&ipsw, &FixtureOpts::default());
        blank_image(&img, 32 << 20);

        let server = spawn_mock_tss_server(digests, None, None, None);
        let mut args = base_args(img.clone(), &ipsw);
        args.ecid = Some(format!("0x{TEST_ECID:x}"));
        args.tss_url = Some(server.url.clone());
        args.tss_cacert = Some(server.cacert.clone());
        run(&args).expect("dry-run create succeeds");
        server.join();

        let bytes = fs::read(&img).unwrap();
        assert!(
            bytes.iter().all(|&b| b == 0),
            "dry-run must not write a single byte"
        );
    }

    #[test]
    fn create_end_to_end_personalized_with_isc_and_lifecycle() {
        let tmp = TempDir::new("e2e");
        let ipsw = tmp.path().join("test.ipsw");
        let isc_img = tmp.path().join("isc.img");
        let img = tmp.path().join("stub.img");
        let digests = write_synthetic_ipsw(&ipsw, &FixtureOpts::default());
        write_synthetic_isc(
            &isc_img,
            TEST_ECID,
            TEST_BOARD_ID,
            TEST_CHIP_ID,
            TEST_SECURITY_DOMAIN,
        );
        blank_image(&img, 32 << 20);

        let server = spawn_mock_tss_server(digests, None, None, None);

        // Prepare a raw m1n1 object with STACKBOT marker, step2 template, and a tiny app bundle.
        let m1n1_path = tmp.path().join("m1n1.bin");
        let mut m1n1_bytes = b"m1n1-hdr##m1n1_ver##v1.4.20\0payload-body".to_vec();
        m1n1_bytes.extend_from_slice(b"STACKBOT");
        fs::write(&m1n1_path, &m1n1_bytes).unwrap();

        let step2_path = tmp.path().join("step2.sh");
        fs::write(
            &step2_path,
            "#!/bin/sh\nVGID=##VGID##\nPREBOOT=##PREBOOT##\nDISTRO=\"##DISTRO##\"\nkmutil configure-boot -c boot.bin --raw -v /Volumes/System\n",
        )
        .unwrap();

        let esp_dir = tmp.path().join("esp");
        fs::create_dir_all(esp_dir.join("m1n1")).unwrap();
        fs::write(esp_dir.join("m1n1/boot.bin"), b"stage2-m1n1").unwrap();

        let app_dir = tmp.path().join("Finish Installation.app");
        fs::create_dir_all(app_dir.join("Contents/MacOS")).unwrap();
        fs::write(app_dir.join("Contents/Info.plist"), b"<plist/>").unwrap();
        fs::write(app_dir.join("Contents/MacOS/run"), b"#!/bin/sh\n").unwrap();
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt;
            fs::set_permissions(
                app_dir.join("Contents/MacOS/run"),
                fs::Permissions::from_mode(0o755),
            )
            .unwrap();
            std::os::unix::fs::symlink("Info.plist", app_dir.join("Contents/Link.plist")).unwrap();
        }

        let container_uuid = stub::parse_uuid("11111111-2222-3333-4444-555555555555").unwrap();
        let vgid = stub::parse_uuid("AAAAAAAA-BBBB-CCCC-DDDD-EEEEEEEEEEEE").unwrap();
        let mut args = base_args(img.clone(), &ipsw);
        args.container_uuid = Some(container_uuid);
        args.vgid = Some(vgid);
        args.system_firmware = None;
        args.isc = Some(isc_img.clone());
        args.tss_url = Some(server.url.clone());
        args.tss_cacert = Some(server.cacert.clone());
        args.object = Some(m1n1_path);
        args.esp_uuid = Some("99999999-8888-7777-6666-555555555555".into());
        args.esp = Some(esp_dir);
        args.step2 = Some(step2_path);
        args.app_dir = Some(app_dir);
        args.commit = true;

        run(&args).expect("create --commit succeeds");
        server.join();
        refresh_inode(&img);

        // Verify on-disk container and volume group invariants directly.
        let dev: Arc<dyn apfuse_fs::Device> = Arc::new(FileDevice::open(&img, true).unwrap());
        let stub = Stub::open(dev).expect("Stub::open succeeds on freshly created stub");
        assert_eq!(stub.uuid, container_uuid);
        assert_eq!(stub.vgid, vgid);
        assert_eq!(stub.volumes.len(), 4);

        let data_sb = apfuse_fs::Volume::superblock_in_slot(&stub.cx, 0).unwrap();
        let sys_sb = apfuse_fs::Volume::superblock_in_slot(&stub.cx, 1).unwrap();
        let pre_sb = apfuse_fs::Volume::superblock_in_slot(&stub.cx, 2).unwrap();
        let rec_sb = apfuse_fs::Volume::superblock_in_slot(&stub.cx, 3).unwrap();
        assert_eq!(VolumeRole(data_sb.role.get()), VolumeRole::DATA);
        assert_eq!(VolumeRole(sys_sb.role.get()), VolumeRole::SYSTEM);
        assert_eq!(VolumeRole(pre_sb.role.get()), VolumeRole::PREBOOT);
        assert_eq!(VolumeRole(rec_sb.role.get()), VolumeRole::RECOVERY);
        assert_eq!(data_sb.vol_uuid, vgid);
        assert_eq!(data_sb.volume_group_id, vgid);
        assert_eq!(sys_sb.volume_group_id, vgid);
        assert_ne!(
            data_sb.features.get() & feature::VOLGRP_SYSTEM_INO_SPACE,
            0,
            "Data volume must set VOLGRP_SYSTEM_INO_SPACE"
        );
        assert_ne!(
            sys_sb.features.get() & feature::VOLGRP_SYSTEM_INO_SPACE,
            0,
            "System volume must set VOLGRP_SYSTEM_INO_SPACE"
        );

        let sys_vol = stub.volume(Role::System).unwrap();
        let root = sys_vol.inode_required(ino::ROOT_DIR).unwrap();
        let root_stat = sys_vol.stat(&root).unwrap();
        assert_eq!(
            (root_stat.uid, root_stat.gid, root_stat.mode & 0o7777),
            (0, 0, 0o755)
        );

        let restore_link = stub
            .find(Role::System, "Restore")
            .unwrap()
            .expect("/Restore exists");
        assert_eq!(restore_link.kind, crate::stub::Kind::Symlink);
        assert!(
            restore_link.id >= SYSTEM_INO_SPACE_BASE,
            "System volume inodes must live in SYSTEM_INO_SPACE_BASE"
        );
        assert_eq!(
            sys_vol.readlink(restore_link.id).unwrap().as_deref(),
            Some(b"/Volumes/Preboot/AAAAAAAA-BBBB-CCCC-DDDD-EEEEEEEEEEEE/Restore".as_slice())
        );

        // Verify personalized Preboot + Recovery boot/<nsih>, boot/active, stitched IMG4s,
        // Recovery BaseSystem symlink, and Restore personalized ticket copy.
        let active_pre = boot::active(&stub, Role::Preboot)
            .unwrap()
            .expect("Preboot boot/active must exist");
        let active_rec = boot::active(&stub, Role::Recovery)
            .unwrap()
            .expect("Recovery boot/active must exist");
        assert_eq!(active_pre, active_rec);
        assert_eq!(active_pre.len(), 96);

        let pre_dir = format!("AAAAAAAA-BBBB-CCCC-DDDD-EEEEEEEEEEEE/boot/{active_pre}");
        let rec_dir = format!("AAAAAAAA-BBBB-CCCC-DDDD-EEEEEEEEEEEE/boot/{active_rec}");
        let pre_check = boot::check_dir(&stub, Role::Preboot, &active_pre)
            .expect("Preboot boot/<nsih> clean");
        assert!(pre_check.named_by_ticket && pre_check.mismatched.is_empty());
        let rec_check = boot::check_dir(&stub, Role::Recovery, &active_rec)
            .expect("Recovery boot/<nsih> clean");
        assert!(rec_check.named_by_ticket && rec_check.mismatched.is_empty());

        let dcp_img4 = stub
            .read(
                Role::Preboot,
                &format!("{pre_dir}/usr/standalone/firmware/FUD/DCP.img4"),
                1 << 20,
            )
            .unwrap();
        let parsed_dcp = crate::image4::Img4::parse(&dcp_img4).unwrap();
        assert_eq!(&parsed_dcp.im4p.kind, b"dcp2");
        assert_eq!(hex_upper(&sha384(parsed_dcp.im4m)), active_pre);

        let restore_ticket = stub
            .read(
                Role::Preboot,
                &format!(
                    "AAAAAAAA-BBBB-CCCC-DDDD-EEEEEEEEEEEE/Restore/apticket.j413ap.{TEST_ECID:X}.im4m"
                ),
                1 << 20,
            )
            .unwrap();
        assert_eq!(restore_ticket, parsed_dcp.im4m);
        // The global ticket stays at the class name, the ECID one beside it.
        assert_eq!(
            crate::firmware::ticket_layout(&stub).unwrap(),
            Vec::<String>::new()
        );

        let rec_vol = stub.volume(Role::Recovery).unwrap();
        let bs_link = stub
            .find(
                Role::Recovery,
                &format!("{rec_dir}/{}", firmware::BASESYSTEM),
            )
            .unwrap()
            .expect("Recovery boot/<nsih> BaseSystem symlink must exist");
        assert_eq!(bs_link.kind, Kind::Symlink);
        assert_eq!(
            rec_vol.readlink(bs_link.id).unwrap().as_deref(),
            Some(tss::RECOVERY_BASESYSTEM_LINK.as_bytes())
        );

        // Verify Stage 1 variables and step2.sh placeholder substitution.
        let boot_bin = stub.read(Role::System, BOOT_BIN, 1 << 20).unwrap();
        assert_eq!(boot_bin.len() % m1n1::PAGE, 0);
        assert_eq!(
            m1n1::variables(&boot_bin).unwrap(),
            vec![
                "chosen.asahi,efi-system-partition=99999999-8888-7777-6666-555555555555",
                "chainload=99999999-8888-7777-6666-555555555555;m1n1/boot.bin",
            ]
        );
        let step2 = String::from_utf8(stub.read(Role::System, STEP2, 1 << 20).unwrap()).unwrap();
        assert!(step2.contains("VGID=AAAAAAAA-BBBB-CCCC-DDDD-EEEEEEEEEEEE"));
        assert!(step2.contains(&format!("PREBOOT={}", uuid_text(&pre_sb.vol_uuid))));
        assert!(step2.contains("DISTRO=\"Aurora Linux\""));
        assert!(!step2.contains("##"));

        // Verify SystemVersion-disabled.plist carries "(stub)" suffix and Preboot BuildManifest has 1 identity.
        let sv_off = plist::parse(&stub.read(Role::System, SV_OFF, 1 << 20).unwrap()).unwrap();
        assert_eq!(
            sv_off.string_at(&["ProductUserVisibleVersion"]),
            Some("13.5 (stub)")
        );
        let reduced_bm = plist::parse(
            &stub
                .read(
                    Role::Preboot,
                    "AAAAAAAA-BBBB-CCCC-DDDD-EEEEEEEEEEEE/Restore/BuildManifest.plist",
                    1 << 20,
                )
                .unwrap(),
        )
        .unwrap();
        assert_eq!(
            reduced_bm
                .get("BuildIdentities")
                .and_then(Value::as_array)
                .map(|a| a.len()),
            Some(1)
        );
        assert!(
            stub.find(
                Role::Recovery,
                "AAAAAAAA-BBBB-CCCC-DDDD-EEEEEEEEEEEE/usr/standalone/firmware/arm64eBaseSystem.dmg"
            )
            .unwrap()
            .is_some()
        );
        apfuse_fs::allocator::Allocator::check_allocation(&stub.cx)
            .expect("allocation maps clean");
        drop(stub);

        // Verify follow-on commands work against the created stub: inspect, disarm, arm-finish.
        let journal = tmp.path().join("stub.journal");
        let inspect_s = Session::open(
            Options {
                device: img.clone(),
                container: None,
                journal: Some(journal.clone()),
                isc: Some(isc_img),
                commit: false,
            },
            false,
        )
        .unwrap();
        inspect::run(&inspect_s, false).expect("inspect works on newly created personalized stub");
        drop(inspect_s);

        refresh_inode(&img);
        let mut disarm_s = Session::open(
            Options {
                device: img.clone(),
                container: Some(container_uuid),
                journal: Some(journal.clone()),
                isc: None,
                commit: true,
            },
            true,
        )
        .unwrap();
        stage1::disarm(&mut disarm_s).expect("disarm works on newly created stub");
        assert_eq!(
            SystemState::read(&disarm_s.stub).unwrap().markers(),
            Markers::Installed
        );
        // The existence-only reader the policy gate uses agrees, and so does
        // the listing-only enrolment check.
        assert_eq!(
            crate::system::read_markers(&disarm_s.stub).unwrap(),
            Markers::Installed
        );
        assert_eq!(
            crate::boot::has_enrolled(&disarm_s.stub).unwrap(),
            crate::boot::enrolled(&disarm_s.stub).unwrap().is_some()
        );
        drop(disarm_s);

        refresh_inode(&img);
        let mut arm_s = Session::open(
            Options {
                device: img.clone(),
                container: Some(container_uuid),
                journal: Some(journal),
                isc: None,
                commit: true,
            },
            true,
        )
        .unwrap();
        stage1::arm(&mut arm_s).expect("arm-finish works on newly created stub");
        assert_eq!(
            SystemState::read(&arm_s.stub).unwrap().markers(),
            Markers::Armed
        );
        assert_eq!(
            crate::system::read_markers(&arm_s.stub).unwrap(),
            Markers::Armed
        );

        // owner-sync: a stub made from Linux has no var/db; it gets the macOS
        // install's owner files, read back intact, and a second run is a no-op.
        let owner = crate::stub::parse_uuid("92C97846-0000-4000-8000-000000000001").unwrap();
        let src = tmp.path().join("macos-var-db");
        fs::create_dir_all(&src).unwrap();
        for name in crate::owner::OWNER_FILES {
            fs::write(
                src.join(name),
                crate::owner::test_owner_plist(name, &[&uuid_text(&owner)]),
            )
            .unwrap();
        }
        let files = crate::owner::OwnerFiles::read(&src, owner).unwrap();
        crate::owner::sync(&mut arm_s, &files).expect("owner-sync commits");
        let vgid = arm_s.stub.vgid_text();
        for name in crate::owner::OWNER_FILES {
            assert_eq!(
                arm_s
                    .stub
                    .read(Role::Preboot, &format!("{vgid}/var/db/{name}"), 1 << 20)
                    .unwrap(),
                fs::read(src.join(name)).unwrap()
            );
        }
        let steps = arm_s.journal.steps.len();
        crate::owner::sync(&mut arm_s, &files).expect("owner-sync again");
        assert_eq!(arm_s.journal.steps.len(), steps, "second owner-sync wrote nothing");

        // A -> B -> A -> B on one file: every sync commits, none collides on
        // the backup name it used before.
        let admin = crate::owner::OWNER_FILES[0];
        let other = "0AA8170B-0000-4000-8000-000000000002";
        let a = crate::owner::test_owner_plist(admin, &[&uuid_text(&owner)]);
        let b = crate::owner::test_owner_plist(admin, &[other, &uuid_text(&owner)]);
        for (round, bytes) in [&b, &a, &b].into_iter().enumerate() {
            fs::write(src.join(admin), bytes).unwrap();
            let files = crate::owner::OwnerFiles::read(&src, owner).unwrap();
            crate::owner::sync(&mut arm_s, &files)
                .unwrap_or_else(|e| panic!("owner-sync round {round}: {e}"));
            assert_eq!(
                &arm_s
                    .stub
                    .read(Role::Preboot, &format!("{vgid}/var/db/{admin}"), 1 << 20)
                    .unwrap(),
                bytes
            );
        }
        let dir = arm_s
            .stub
            .find(Role::Preboot, &format!("{vgid}/var/db"))
            .unwrap()
            .unwrap();
        let mut backups: Vec<String> = crate::stub::list(&arm_s.stub.volume(Role::Preboot).unwrap(), &dir)
            .unwrap()
            .into_iter()
            .map(|(n, _)| n)
            .filter(|n| n.starts_with(&format!("{admin}.prev-")))
            .collect();
        backups.sort();
        let (sa, sb) = (crate::boot::sha8(&a), crate::boot::sha8(&b));
        let mut want = vec![
            format!("{admin}.prev-{sa}"),
            format!("{admin}.prev-{sb}"),
            format!("{admin}.prev-{sa}-2"),
        ];
        want.sort();
        assert_eq!(backups, want);

        // A bad owner source refuses `create` before anything is written: the
        // macOS Preboot lacks CryptoUserInfo.plist, and even a forced
        // replace of this (pre-filled) stub leaves its bytes as they were.
        drop(arm_s);
        let mnt = tmp.path().join("macos-preboot");
        let mnt_db = mnt.join(&vgid).join("var/db");
        fs::create_dir_all(&mnt_db).unwrap();
        for name in &crate::owner::OWNER_FILES[..2] {
            fs::copy(src.join(name), mnt_db.join(name)).unwrap();
        }
        let before = fs::read(&img).unwrap();
        // The stub itself is not a macOS install, whatever its Preboot holds.
        let stub_as_source = [
            "create".to_string(),
            format!("--device={}", img.display()),
            format!("--ipsw={}", ipsw.display()),
            format!("--owner-container={}", img.display()),
            format!("--owner-mount={}", mnt.display()),
            "--owner".into(),
            uuid_text(&owner),
        ];
        let e = crate::run(crate::parse(stub_as_source.into_iter()).unwrap())
            .expect_err("a stub is not an owner source");
        assert!(e.to_string().contains("is an Aurora stub"), "{e}");
        assert!(fs::read(&img).unwrap() == before, "target untouched");
        // A stand-in for the macOS container: a copy with the markers gone.
        let macos = tmp.path().join("macos.img");
        fs::copy(&img, &macos).unwrap();
        {
            let mut m = Session::open(
                Options {
                    device: macos.clone(),
                    container: Some(container_uuid),
                    journal: Some(tmp.path().join("macos.journal")),
                    isc: None,
                    commit: true,
                },
                true,
            )
            .unwrap();
            let mut ops = Vec::new();
            for marker in [crate::system::IAPM, crate::system::IAPM_OFF, crate::system::SV_OFF]
                .into_iter()
                .chain(crate::system::APPS)
            {
                if m.stub.find(Role::System, marker).unwrap().is_some() {
                    ops.push(crate::edit::Op::Remove { path: format!("/{marker}") });
                }
            }
            assert!(!ops.is_empty());
            m.step(Role::System, "strip stub markers", ops).unwrap();
        }
        let argv = [
            "create".to_string(),
            format!("--device={}", img.display()),
            format!("--ipsw={}", ipsw.display()),
            format!("--owner-container={}", macos.display()),
            format!("--owner-mount={}", mnt.display()),
            "--force".into(),
            format!("--replace-container={}", uuid_text(&container_uuid)),
            "--commit".into(),
        ];
        for owner_flag in [None, Some(format!("--owner={}", uuid_text(&owner)))] {
            let a = crate::parse(argv.iter().cloned().chain(owner_flag)).unwrap();
            let e = crate::run(a).expect_err("create refuses a bad owner source");
            assert!(e.to_string().contains("CryptoUserInfo.plist"), "{e}");
            assert!(fs::read(&img).unwrap() == before, "target untouched");
        }
    }

    #[test]
    fn a_stub_on_a_partition_always_gets_an_encrypted_data_volume() {
        let d = Path::new("/dev/nvme0n1p12");
        // Image files: plain is the default and allowed (rehearsals, tests).
        assert!(!wants_encrypted_data(DataMode::Plain, false, false, d).unwrap());
        assert!(!wants_encrypted_data(DataMode::Auto, false, false, d).unwrap());
        // Partitions: encrypted, or refused before anything is written.
        assert!(wants_encrypted_data(DataMode::Encrypted, true, true, d).unwrap());
        assert!(wants_encrypted_data(DataMode::Auto, true, true, d).unwrap());
        for (mode, engine) in [(DataMode::Plain, true), (DataMode::Plain, false), (DataMode::Auto, false)] {
            let err = wants_encrypted_data(mode, true, engine, d).expect_err("unbootable stub refused");
            assert!(matches!(err, crate::Error::Refused(_)), "{err}");
            assert!(err.to_string().contains("nothing written"), "{err}");
        }
    }

    #[test]
    fn a_data_less_group_is_refused_by_name() {
        let tmp = TempDir::new("data-less");
        let ipsw = tmp.path().join("test.ipsw");
        write_synthetic_ipsw(&ipsw, &FixtureOpts::default());
        let img = tmp.path().join("stub.img");
        blank_image(&img, 32 << 20);
        let mut a = base_args(img.clone(), &ipsw);
        a.no_personalize = true;
        a.commit = true;
        run(&a).expect("create succeeds");
        refresh_inode(&img);
        let dev: Arc<dyn apfuse_fs::Device> = Arc::new(FileDevice::open(&img, false).unwrap());
        let stub = Stub::open(Arc::clone(&dev)).expect("a stub with its Data volume opens");
        let data_slot = stub.vol(Role::Data).slot;
        drop(stub);
        // What the Neo's 2026-12-07 stub had: the Data volume deleted by hand.
        let cx = Arc::new(apfuse_fs::keybag::open(Arc::clone(&dev)).unwrap());
        apfuse_fs::manage::delete_volume(
            &cx,
            apfuse_fs::core::volume_select::VolumeSelector {
                slot: Some(data_slot as usize),
                uuid: None,
            },
        )
        .unwrap();
        drop(cx);
        refresh_inode(&img);
        let dev: Arc<dyn apfuse_fs::Device> = Arc::new(FileDevice::open(&img, true).unwrap());
        let err = Stub::open(dev).err().expect("a Data-less group is refused");
        assert!(matches!(err, crate::Error::Refused(_)), "{err}");
        assert!(err.to_string().contains("Data-less volume group does not boot"), "{err}");
    }

    #[test]
    fn create_supports_offline_apticket_and_no_personalize() {
        let tmp = TempDir::new("offline-and-nopers");
        let ipsw = tmp.path().join("test.ipsw");
        let digests = write_synthetic_ipsw(&ipsw, &FixtureOpts::default());

        // 1. Offline pre-fetched --apticket mode (no TSS server needed).
        let ticket = im4m(
            &[
                (b"ECID", int_u64(TEST_ECID)),
                (b"BORD", int_u64(TEST_BOARD_ID)),
                (b"CHIP", int_u64(TEST_CHIP_ID)),
                (b"SDOM", int_u64(TEST_SECURITY_DOMAIN)),
                (b"BNCH", octets(&[0x33; 32])),
            ],
            &[
                (b"ibss", digests.ibss),
                (b"ibot", digests.ibot),
                (b"dcp2", digests.dcp2),
            ],
        );
        let ticket_path = tmp.path().join("fetched.im4m");
        fs::write(&ticket_path, &ticket).unwrap();

        let img_offline = tmp.path().join("offline.img");
        blank_image(&img_offline, 32 << 20);
        let mut a = base_args(img_offline.clone(), &ipsw);
        a.apticket = Some(ticket_path);
        a.commit = true;
        // With the owner's files from the macOS install (as --owner-container/--owner-mount).
        let owner = crate::stub::parse_uuid("92C97846-0000-4000-8000-000000000001").unwrap();
        let owner_plist = |name: &str| crate::owner::test_owner_plist(name, &[&uuid_text(&owner)]);
        a.owner = Some(
            crate::owner::OwnerFiles::new(
                owner,
                crate::owner::OWNER_FILES
                    .iter()
                    .map(|n| (*n, owner_plist(n)))
                    .collect(),
            )
            .unwrap(),
        );
        run(&a).expect("offline --apticket create succeeds");
        refresh_inode(&img_offline);

        let dev: Arc<dyn apfuse_fs::Device> = Arc::new(FileDevice::open(&img_offline, true).unwrap());
        let stub = Stub::open(dev).unwrap();
        assert_eq!(
            boot::active(&stub, Role::Preboot).unwrap().as_deref(),
            Some(hex_upper(&sha384(&ticket)).as_str())
        );
        assert_eq!(
            boot::active(&stub, Role::Recovery).unwrap().as_deref(),
            Some(hex_upper(&sha384(&ticket)).as_str())
        );
        for name in crate::owner::OWNER_FILES {
            assert_eq!(
                stub.read(
                    Role::Preboot,
                    &format!("{}/var/db/{name}", stub.vgid_text()),
                    1 << 20
                )
                .unwrap(),
                owner_plist(name)
            );
        }
        drop(stub);

        // 2. Explicit --no-personalize skips boot/<nsih> and boot/active.
        let img_nopers = tmp.path().join("nopers.img");
        blank_image(&img_nopers, 32 << 20);
        let mut b = base_args(img_nopers.clone(), &ipsw);
        b.no_personalize = true;
        b.commit = true;
        run(&b).expect("--no-personalize create succeeds");
        refresh_inode(&img_nopers);

        let dev: Arc<dyn apfuse_fs::Device> = Arc::new(FileDevice::open(&img_nopers, true).unwrap());
        let stub = Stub::open(dev).unwrap();
        assert_eq!(boot::active(&stub, Role::Preboot).unwrap(), None);
        assert_eq!(boot::active(&stub, Role::Recovery).unwrap(), None);
    }

    #[test]
    fn refuses_unsafe_inputs_and_respects_force() {
        let tmp = TempDir::new("refusals");
        let good_ipsw = tmp.path().join("good.ipsw");
        let digests = write_synthetic_ipsw(&good_ipsw, &FixtureOpts::default());

        // 1. Non-blank image refused without --force, allowed with --force.
        let dirty_img = tmp.path().join("dirty.img");
        blank_image(&dirty_img, 32 << 20);
        {
            let mut f = fs::OpenOptions::new().write(true).open(&dirty_img).unwrap();
            f.write_all(b"EXT4-MOCK-SUPERBLOCK").unwrap();
        }
        let mut args = base_args(dirty_img.clone(), &good_ipsw);
        args.no_personalize = true;
        args.commit = true;
        assert!(
            run(&args).is_err(),
            "non-blank image must be refused without --force"
        );
        refresh_inode(&dirty_img);
        args.force = true;
        run(&args).expect("--force allows overwriting non-blank image");
        refresh_inode(&dirty_img);

        // 2. Existing disposable stub container: refused without --force,
        //    refused with --force alone, refused with wrong --replace-container,
        //    and replaced only with --force --replace-container <exact-uuid>.
        let old_uuid = {
            let dev: Arc<dyn Device> = Arc::new(FileDevice::open(&dirty_img, true).unwrap());
            Container::open(dev).unwrap().superblock().uuid
        };
        refresh_inode(&dirty_img);
        args.force = false;
        let err = run(&args).unwrap_err();
        assert!(
            err.to_string().contains("already holds disposable stub container"),
            "unexpected error: {err}"
        );
        refresh_inode(&dirty_img);
        args.force = true;
        let err = run(&args).unwrap_err();
        assert!(
            err.to_string().contains("--replace-container"),
            "expected --replace-container requirement: {err}"
        );
        refresh_inode(&dirty_img);
        args.replace_container = Some([0x99; 16]);
        let err = run(&args).unwrap_err();
        assert!(
            err.to_string().contains("does not match existing disposable stub"),
            "expected mismatch refusal: {err}"
        );
        refresh_inode(&dirty_img);
        args.replace_container = Some(old_uuid);
        let replacement_uuid = stub::parse_uuid("22222222-3333-4444-5555-666666666666").unwrap();
        args.container_uuid = Some(replacement_uuid);
        run(&args).expect("--force --replace-container <exact-uuid> replaces disposable stub");
        refresh_inode(&dirty_img);
        let new_uuid = {
            let dev: Arc<dyn Device> = Arc::new(FileDevice::open(&dirty_img, true).unwrap());
            Container::open(dev).unwrap().superblock().uuid
        };
        assert_eq!(new_uuid, replacement_uuid);
        args.replace_container = None;
        args.container_uuid = None;

        // 3. Undersized image refused before writing anything.
        let tiny_img = tmp.path().join("tiny.img");
        blank_image(&tiny_img, 2 << 20);
        let mut tiny_args = base_args(tiny_img.clone(), &good_ipsw);
        tiny_args.no_personalize = true;
        tiny_args.commit = true;
        assert!(run(&tiny_args).is_err());
        assert!(fs::read(&tiny_img).unwrap().iter().all(|&b| b == 0));

        // 4. Personalized ECID ticket, tampered member, non-UDIF BaseSystem, and OTA archive all refused.
        for (name, opts) in [
            (
                "ecid",
                FixtureOpts {
                    personalize_ecid: true,
                    ..Default::default()
                },
            ),
            (
                "tamper",
                FixtureOpts {
                    tamper_ibss: true,
                    ..Default::default()
                },
            ),
            (
                "bad-bs",
                FixtureOpts {
                    bad_basesystem: true,
                    ..Default::default()
                },
            ),
            (
                "ota",
                FixtureOpts {
                    ota_marker: true,
                    ..Default::default()
                },
            ),
        ] {
            let bad_ipsw = tmp.path().join(format!("{name}.ipsw"));
            let img = tmp.path().join(format!("{name}.img"));
            write_synthetic_ipsw(&bad_ipsw, &opts);
            blank_image(&img, 32 << 20);
            let mut a = base_args(img.clone(), &bad_ipsw);
            a.no_personalize = true;
            a.commit = true;
            assert!(run(&a).is_err(), "expected refusal for {name}");
            assert!(
                fs::read(&img).unwrap().iter().all(|&b| b == 0),
                "{name} refusal must not touch target image"
            );
        }

        // 5. Missing ECID/isc/apticket (without --no-personalize) refused before touching image.
        let no_ecid_img = tmp.path().join("no-ecid.img");
        blank_image(&no_ecid_img, 32 << 20);
        let mut a = base_args(no_ecid_img.clone(), &good_ipsw);
        a.commit = true;
        let err = run(&a).unwrap_err();
        assert!(err.to_string().contains("--ecid"));
        assert!(fs::read(&no_ecid_img).unwrap().iter().all(|&b| b == 0));

        // 6. --no-personalize combined with --ecid is refused.
        let conflict_img = tmp.path().join("conflict.img");
        blank_image(&conflict_img, 32 << 20);
        let mut a = base_args(conflict_img.clone(), &good_ipsw);
        a.no_personalize = true;
        a.ecid = Some(format!("0x{TEST_ECID:x}"));
        a.commit = true;
        assert!(run(&a).is_err());
        assert!(fs::read(&conflict_img).unwrap().iter().all(|&b| b == 0));

        // 7. TSS STATUS=94 and mismatched ECID/BNCH tickets refused before touching image.
        for (tag, override_ecid, override_nonce, status_err) in [
            (
                "tss-94",
                None,
                None,
                Some("STATUS=94&MESSAGE=This device isn't eligible for the requested build."),
            ),
            ("wrong-ecid", Some(TEST_ECID + 1), None, None),
            ("wrong-bnch", None, Some([0xee; 32]), None),
        ] {
            let img = tmp.path().join(format!("{tag}.img"));
            blank_image(&img, 32 << 20);
            let server = spawn_mock_tss_server(
                SyntheticDigests {
                    ibss: digests.ibss,
                    ibot: digests.ibot,
                    dcp2: digests.dcp2,
                    extra: Vec::new(),
                },
                override_ecid,
                override_nonce,
                status_err,
            );
            let mut a = base_args(img.clone(), &good_ipsw);
            a.ecid = Some(format!("0x{TEST_ECID:x}"));
            a.tss_url = Some(server.url.clone());
            a.tss_cacert = Some(server.cacert.clone());
            a.commit = true;
            assert!(run(&a).is_err(), "{tag} must be refused");
            server.join();
            assert!(
                fs::read(&img).unwrap().iter().all(|&b| b == 0),
                "{tag} refusal must not touch target image"
            );
        }

        // 8. Mismatched step2.sh kmutil flags refused.
        let img = tmp.path().join("bad-step2.img");
        blank_image(&img, 32 << 20);
        let m1n1_path = tmp.path().join("m1n1-raw.bin");
        fs::write(&m1n1_path, b"raw-m1n1STACKBOT").unwrap();
        let bad_step2 = tmp.path().join("step2-macho.sh");
        fs::write(
            &bad_step2,
            "#!/bin/sh\nkmutil configure-boot -c boot.bin -v /Volumes/System\n",
        )
        .unwrap();
        let mut a = base_args(img.clone(), &good_ipsw);
        a.no_personalize = true;
        a.object = Some(m1n1_path);
        a.esp_uuid = Some("99999999-8888-7777-6666-555555555555".into());
        a.step2 = Some(bad_step2);
        a.format = Format::Raw;
        a.commit = true;
        assert!(
            run(&a).is_err(),
            "mismatched step2 kmutil flags must be refused"
        );
        assert!(fs::read(&img).unwrap().iter().all(|&b| b == 0));
    }

    #[test]
    fn refuses_protected_and_ordinary_apfs_containers_even_with_force() {
        let tmp = TempDir::new("protected-containers");
        let ipsw = tmp.path().join("good.ipsw");
        write_synthetic_ipsw(&ipsw, &FixtureOpts::default());

        // 1. Ordinary APFS System/Data container (no stub markers) must be refused
        //    even with --force and --replace-container <exact-uuid>, leaving its
        //    container UUID and both volumes untouched.
        let ordinary_img = tmp.path().join("ordinary-sys-data.img");
        let orig_uuid = stub::parse_uuid("DEADBEEF-1111-2222-3333-444444444444").unwrap();
        blank_image(&ordinary_img, 32 << 20);
        {
            let dev: Arc<dyn Device> = Arc::new(FileDevice::open(&ordinary_img, false).unwrap());
            let mut data_opts = VolumeOptions::new("Macintosh HD - Data");
            data_opts.role = VolumeRole::DATA;
            let cx = format_container(
                dev,
                FormatOptions {
                    block_size: NX_DEFAULT_BLOCK_SIZE,
                    block_count: None,
                    uuid: Some(orig_uuid),
                    max_file_systems: Some(4),
                    initial_volume: Some(data_opts),
                },
            )
            .unwrap();
            let mut sys_opts = VolumeOptions::new("Macintosh HD");
            sys_opts.role = VolumeRole::SYSTEM;
            sys_opts.group_with = Some(VolumeSelector {
                slot: Some(0),
                uuid: None,
            });
            let _ = create_volume(&cx, sys_opts).unwrap();
        }
        refresh_inode(&ordinary_img);

        for replace in [None, Some(orig_uuid)] {
            refresh_inode(&ordinary_img);
            let mut args = base_args(ordinary_img.clone(), &ipsw);
            args.no_personalize = true;
            args.force = true;
            args.replace_container = replace;
            args.commit = true;
            let err = run(&args).expect_err("ordinary System/Data container must be refused");
            assert!(
                err.to_string().contains("refusing to overwrite"),
                "unexpected error: {err}"
            );
        }
        // Confirm container UUID and both volumes remain intact.
        refresh_inode(&ordinary_img);
        {
            let dev: Arc<dyn Device> = Arc::new(FileDevice::open(&ordinary_img, true).unwrap());
            let cx = Container::open(dev).unwrap();
            assert_eq!(cx.superblock().uuid, orig_uuid);
            assert_eq!(cx.volume_slots().len(), 2);
            let sb0 = Volume::superblock_in_slot(&cx, 0).unwrap();
            let sb1 = Volume::superblock_in_slot(&cx, 1).unwrap();
            assert_eq!(sb0.name(), b"Macintosh HD - Data");
            assert_eq!(sb1.name(), b"Macintosh HD");
        }

        // 2. iSCPreboot container (/SFR present) must be refused even with --force.
        let isc_img = tmp.path().join("isc.img");
        write_synthetic_isc(
            &isc_img,
            TEST_ECID,
            TEST_BOARD_ID,
            TEST_CHIP_ID,
            TEST_SECURITY_DOMAIN,
        );
        let isc_uuid = {
            let dev: Arc<dyn Device> = Arc::new(FileDevice::open(&isc_img, true).unwrap());
            Container::open(dev).unwrap().superblock().uuid
        };
        refresh_inode(&isc_img);
        let mut isc_args = base_args(isc_img.clone(), &ipsw);
        isc_args.no_personalize = true;
        isc_args.force = true;
        isc_args.replace_container = Some(isc_uuid);
        isc_args.commit = true;
        assert!(
            run(&isc_args).is_err(),
            "iSCPreboot container must be refused even with --force"
        );

        // 3. Container with non-stub role (VM) must be refused even with --force.
        let vm_img = tmp.path().join("vm.img");
        blank_image(&vm_img, 32 << 20);
        let vm_uuid = {
            let dev: Arc<dyn Device> = Arc::new(FileDevice::open(&vm_img, false).unwrap());
            let mut vm_opts = VolumeOptions::new("VM");
            vm_opts.role = VolumeRole::VM;
            let cx = format_container(
                dev,
                FormatOptions {
                    block_size: NX_DEFAULT_BLOCK_SIZE,
                    block_count: None,
                    uuid: None,
                    max_file_systems: Some(4),
                    initial_volume: Some(vm_opts),
                },
            )
            .unwrap();
            cx.superblock().uuid
        };
        refresh_inode(&vm_img);
        let mut vm_args = base_args(vm_img.clone(), &ipsw);
        vm_args.no_personalize = true;
        vm_args.force = true;
        vm_args.replace_container = Some(vm_uuid);
        vm_args.commit = true;
        assert!(
            run(&vm_args).is_err(),
            "non-stub VM APFS container must be refused even with --force"
        );

        // 4. Protected non-APFS signatures (corrupt NXSB, GPT, LUKS, ext4, btrfs, FAT32)
        //    must be refused even with --force.
        for (tag, write_sig) in [
            ("nxsb", Box::new(|buf: &mut [u8]| buf[32..36].copy_from_slice(b"NXSB")) as Box<dyn Fn(&mut [u8])>),
            ("gpt", Box::new(|buf: &mut [u8]| buf[512..520].copy_from_slice(b"EFI PART"))),
            ("luks", Box::new(|buf: &mut [u8]| buf[0..6].copy_from_slice(b"LUKS\xba\xbe"))),
            ("ext4", Box::new(|buf: &mut [u8]| buf[1080..1082].copy_from_slice(&[0x53, 0xEF]))),
            ("btrfs", Box::new(|buf: &mut [u8]| buf[0x10040..0x10048].copy_from_slice(b"_BHRfS_M"))),
            (
                "fat32",
                Box::new(|buf: &mut [u8]| {
                    buf[82..90].copy_from_slice(b"FAT32   ");
                    buf[510..512].copy_from_slice(&[0x55, 0xAA]);
                }),
            ),
        ] {
            let img = tmp.path().join(format!("sig-{tag}.img"));
            blank_image(&img, 32 << 20);
            let mut hdr = vec![0u8; 128 << 10];
            write_sig(&mut hdr);
            {
                let mut f = fs::OpenOptions::new().write(true).open(&img).unwrap();
                f.write_all(&hdr).unwrap();
            }
            let mut a = base_args(img.clone(), &ipsw);
            a.no_personalize = true;
            a.force = true;
            a.commit = true;
            let err = run(&a).expect_err(&format!("{tag} signature must be refused even with --force"));
            assert!(
                err.to_string().contains("refusing to overwrite"),
                "{tag} unexpected error: {err}"
            );
        }

        // 5. --replace-container on a blank image must be refused.
        let blank = tmp.path().join("blank.img");
        blank_image(&blank, 32 << 20);
        let mut a = base_args(blank.clone(), &ipsw);
        a.no_personalize = true;
        a.force = true;
        a.replace_container = Some(orig_uuid);
        a.commit = true;
        assert!(run(&a).is_err());
        assert!(fs::read(&blank).unwrap().iter().all(|&b| b == 0));
    }

    #[test]
    fn honors_configured_restore_bundle_path_and_rejects_invalid_paths() {
        let tmp = TempDir::new("restore-bundle-path");

        // 1. IPSW with bless2.RestoreBundlePath = "./System/Restore":
        //    must write Preboot/<vgid>/System/Restore, link System:/System/Restore
        //    -> /Volumes/Preboot/<vgid>/System/Restore, pass read-back and inspect,
        //    and NOT publish at /<vgid>/Restore or /Restore.
        let custom_ipsw = tmp.path().join("custom-rbp.ipsw");
        let digests = write_synthetic_ipsw(
            &custom_ipsw,
            &FixtureOpts {
                restore_bundle_path: Some(Value::String("./System/Restore".into())),
                ..Default::default()
            },
        );
        let img = tmp.path().join("custom-rbp.img");
        blank_image(&img, 32 << 20);

        let server = spawn_mock_tss_server(digests, None, None, None);
        let container_uuid = stub::parse_uuid("33333333-4444-5555-6666-777777777777").unwrap();
        let vgid = stub::parse_uuid("BBBBBBBB-CCCC-DDDD-EEEE-FFFFFFFFFFFF").unwrap();
        let mut args = base_args(img.clone(), &custom_ipsw);
        args.container_uuid = Some(container_uuid);
        args.vgid = Some(vgid);
        args.ecid = Some(format!("0x{TEST_ECID:x}"));
        args.tss_url = Some(server.url.clone());
        args.tss_cacert = Some(server.cacert.clone());
        args.commit = true;
        run(&args).expect("create with RestoreBundlePath=./System/Restore succeeds");
        server.join();
        refresh_inode(&img);

        let dev: Arc<dyn Device> = Arc::new(FileDevice::open(&img, true).unwrap());
        let stub = Stub::open(dev).unwrap();
        let vgid_str = stub.vgid_text();
        assert!(
            stub.find(Role::Preboot, &format!("{vgid_str}/System/Restore/BuildManifest.plist"))
                .unwrap()
                .is_some(),
            "Preboot/<vgid>/System/Restore/BuildManifest.plist must exist"
        );
        assert!(
            stub.find(
                Role::Preboot,
                &format!("{vgid_str}/System/Restore/apticket.j413ap.{TEST_ECID:X}.im4m")
            )
            .unwrap()
            .is_some(),
            "personalized ticket must live under configured System/Restore"
        );
        assert!(
            stub.find(Role::Preboot, &format!("{vgid_str}/Restore"))
                .unwrap()
                .is_none(),
            "default Preboot/<vgid>/Restore must not be created when RestoreBundlePath=./System/Restore"
        );
        assert!(
            stub.find(Role::System, "Restore").unwrap().is_none(),
            "default System:/Restore symlink must not be created when RestoreBundlePath=./System/Restore"
        );
        let sys_vol = stub.volume(Role::System).unwrap();
        let link = stub
            .find(Role::System, "System/Restore")
            .unwrap()
            .expect("System:/System/Restore symlink must exist");
        assert_eq!(link.kind, Kind::Symlink);
        assert_eq!(
            sys_vol.readlink(link.id).unwrap().as_deref(),
            Some(format!("/Volumes/Preboot/{vgid_str}/System/Restore").as_bytes())
        );
        drop(stub);

        // inspect must also work cleanly with configured RestoreBundlePath.
        let journal = tmp.path().join("custom.journal");
        let inspect_s = Session::open(
            Options {
                device: img.clone(),
                container: None,
                journal: Some(journal),
                isc: None,
                commit: false,
            },
            false,
        )
        .unwrap();
        inspect::run(&inspect_s, false).expect("inspect succeeds on custom RestoreBundlePath stub");
        drop(inspect_s);

        // Replacing this custom-path disposable stub requires --force --replace-container <exact-uuid>.
        refresh_inode(&img);
        let mut replace_args = base_args(img.clone(), &custom_ipsw);
        replace_args.no_personalize = true;
        replace_args.force = true;
        replace_args.replace_container = Some(container_uuid);
        replace_args.commit = true;
        run(&replace_args).expect("custom-path disposable stub can be explicitly replaced");

        // 2. Invalid or colliding RestoreBundlePath values must be rejected BEFORE formatting.
        for (tag, val) in [
            ("parent-escape", Value::String("../Restore".into())),
            ("nested-parent", Value::String("./System/../Restore".into())),
            ("absolute", Value::String("/System/Restore".into())),
            ("empty", Value::String("".into())),
            ("dot", Value::String(".".into())),
            ("boot-collision", Value::String("./boot".into())),
            ("system-root", Value::String("./System".into())),
            ("system-lib", Value::String("./System/Library/Restore".into())),
            ("usr-collision", Value::String("./usr/Restore".into())),
            ("non-string", Value::Integer(42)),
        ] {
            let bad_ipsw = tmp.path().join(format!("rbp-{tag}.ipsw"));
            let bad_img = tmp.path().join(format!("rbp-{tag}.img"));
            write_synthetic_ipsw(
                &bad_ipsw,
                &FixtureOpts {
                    restore_bundle_path: Some(val),
                    ..Default::default()
                },
            );
            blank_image(&bad_img, 32 << 20);
            let mut a = base_args(bad_img.clone(), &bad_ipsw);
            a.no_personalize = true;
            a.commit = true;
            assert!(
                run(&a).is_err(),
                "invalid RestoreBundlePath {tag} must be refused"
            );
            assert!(
                fs::read(&bad_img).unwrap().iter().all(|&b| b == 0),
                "invalid RestoreBundlePath {tag} must be rejected before formatting"
            );
        }
    }

    #[test]
    fn create_handles_manifest_rule_zero_boot_object_and_rejects_unknown_rule() {
        let tmp = TempDir::new("manifest-rule-zero");

        // 1. A ManifestRule 0 BootObject with a non-.dmg / non-ftab.bin destination
        //    must copy raw bytes into boot/<nsih> AND pass final create verification
        //    and follow-on inspect without being miscounted as an IMG4.
        let ipsw = tmp.path().join("rule0.ipsw");
        let digests = write_synthetic_ipsw(
            &ipsw,
            &FixtureOpts {
                ibss_boot_object: Some(("./usr/standalone/firmware/iBSS.im4p", 0)),
                ..Default::default()
            },
        );
        let img = tmp.path().join("rule0.img");
        blank_image(&img, 32 << 20);

        let server = spawn_mock_tss_server(digests, None, None, None);
        let mut args = base_args(img.clone(), &ipsw);
        args.ecid = Some(format!("0x{TEST_ECID:x}"));
        args.tss_url = Some(server.url.clone());
        args.tss_cacert = Some(server.cacert.clone());
        args.commit = true;
        run(&args).expect("create with ManifestRule 0 BootObject must succeed");
        server.join();
        refresh_inode(&img);

        let dev: Arc<dyn Device> = Arc::new(FileDevice::open(&img, true).unwrap());
        let stub = Stub::open(dev).unwrap();
        let vgid_str = stub.vgid_text();
        let active = boot::active(&stub, Role::Preboot)
            .unwrap()
            .expect("boot/active present");
        let expected_ibss = im4p(b"ibss", b"synthetic-ibss-firmware");
        for role in [Role::Preboot, Role::Recovery] {
            let raw_path = format!("{vgid_str}/boot/{active}/usr/standalone/firmware/iBSS.im4p");
            let got = stub.read(role, &raw_path, 1 << 20).unwrap();
            assert_eq!(got, expected_ibss, "{}:/{raw_path} raw bytes mismatch", role.name());
            let check = boot::check_dir(&stub, role, &active).unwrap();
            assert!(check.named_by_ticket);
            assert!(check.mismatched.is_empty(), "mismatched: {:?}", check.mismatched);
            assert_eq!(check.objects, 2, "only ManifestRule 1 objects count as IMG4");
            assert_eq!(check.raw_objects, 1, "ManifestRule 0 BootObject counted as raw");
        }
        drop(stub);

        let inspect_s = Session::open(
            Options {
                device: img.clone(),
                container: None,
                journal: Some(tmp.path().join("rule0.journal")),
                isc: None,
                commit: false,
            },
            false,
        )
        .unwrap();
        inspect::run(&inspect_s, false).expect("inspect succeeds on ManifestRule 0 stub");
        drop(inspect_s);

        // 2. An unsupported ManifestRule (e.g. 2) must be rejected BEFORE TSS or formatting.
        let bad_ipsw = tmp.path().join("rule2.ipsw");
        write_synthetic_ipsw(
            &bad_ipsw,
            &FixtureOpts {
                ibss_boot_object: Some(("./usr/standalone/firmware/iBSS.im4p", 2)),
                ..Default::default()
            },
        );
        let bad_img = tmp.path().join("rule2.img");
        blank_image(&bad_img, 32 << 20);
        let mut bad_args = base_args(bad_img.clone(), &bad_ipsw);
        bad_args.no_personalize = true;
        bad_args.commit = true;
        let err = run(&bad_args).unwrap_err();
        assert!(
            err.to_string().contains("ManifestRule 2"),
            "unexpected error: {err}"
        );
        assert!(
            fs::read(&bad_img).unwrap().iter().all(|&b| b == 0),
            "unsupported ManifestRule must fail before formatting"
        );
    }

    #[test]
    fn create_gives_members_sharing_a_rule_zero_path_the_same_rule() {
        let tmp = TempDir::new("shared-rule0-path");

        // 1. T6050: `Wireless1,ACIBT` and `Wireless1,ACIWIFI` are not
        //    BootObjects but name the raw ftab that the `Wireless1,RTKitOS`
        //    ManifestRule 0 BootObject copies. They take that rule: the ftab
        //    is copied once, raw, and the boot directories pass the final
        //    check and inspect.
        let ipsw = tmp.path().join("shared-ftab.ipsw");
        let digests = write_synthetic_ipsw(
            &ipsw,
            &FixtureOpts {
                wireless_ftab_members: true,
                wireless_rtkitos_boot_object: true,
                ..Default::default()
            },
        );
        let img = tmp.path().join("shared-ftab.img");
        blank_image(&img, 32 << 20);

        let server = spawn_mock_tss_server(digests, None, None, None);
        let mut args = base_args(img.clone(), &ipsw);
        args.ecid = Some(format!("0x{TEST_ECID:x}"));
        args.tss_url = Some(server.url.clone());
        args.tss_cacert = Some(server.cacert.clone());
        args.commit = true;
        run(&args)
            .expect("members sharing a ManifestRule 0 BootObject's raw path must be accepted");
        server.join();
        refresh_inode(&img);

        let dev: Arc<dyn Device> = Arc::new(FileDevice::open(&img, true).unwrap());
        let stub = Stub::open(dev).unwrap();
        let vgid_str = stub.vgid_text();
        assert_eq!(
            stub.read(
                Role::Preboot,
                &format!("{vgid_str}/Restore/{WIRELESS_FTAB}"),
                1 << 20
            )
            .unwrap(),
            WIRELESS_FTAB_BYTES
        );
        let active = boot::active(&stub, Role::Preboot)
            .unwrap()
            .expect("boot/active present");
        for role in [Role::Preboot, Role::Recovery] {
            let raw_path =
                format!("{vgid_str}/boot/{active}/usr/standalone/firmware/Centauri/ftab.bin");
            let got = stub.read(role, &raw_path, 1 << 20).unwrap();
            assert_eq!(
                got,
                WIRELESS_FTAB_BYTES,
                "{}:/{raw_path} raw bytes mismatch",
                role.name()
            );
            let check = boot::check_dir(&stub, role, &active).unwrap();
            assert!(check.named_by_ticket);
            assert!(
                check.mismatched.is_empty(),
                "mismatched: {:?}",
                check.mismatched
            );
            assert_eq!(
                check.objects, 2,
                "only ManifestRule 1 objects count as IMG4"
            );
            assert_eq!(
                check.raw_objects, 1,
                "the shared ftab is one raw BootObject"
            );
        }
        drop(stub);

        let inspect_s = Session::open(
            Options {
                device: img,
                container: None,
                journal: Some(tmp.path().join("shared-ftab.journal")),
                isc: None,
                commit: false,
            },
            false,
        )
        .unwrap();
        inspect::run(&inspect_s, false).expect("inspect succeeds with the shared raw ftab");
        drop(inspect_s);

        // 2. Without a ManifestRule 0 BootObject for that path, the same raw
        //    members are still refused, before anything is formatted.
        let bare_ipsw = tmp.path().join("bare-ftab.ipsw");
        write_synthetic_ipsw(
            &bare_ipsw,
            &FixtureOpts {
                wireless_ftab_members: true,
                ..Default::default()
            },
        );
        let bare_img = tmp.path().join("bare-ftab.img");
        blank_image(&bare_img, 32 << 20);
        let mut bare_args = base_args(bare_img.clone(), &bare_ipsw);
        bare_args.no_personalize = true;
        bare_args.commit = true;
        let err = run(&bare_args).unwrap_err();
        assert!(
            err.to_string()
                .contains(&format!("{WIRELESS_FTAB} is not an Image4 payload")),
            "unexpected error: {err}"
        );
        assert!(
            fs::read(&bare_img).unwrap().iter().all(|&b| b == 0),
            "a raw member with no ManifestRule 0 BootObject must fail before formatting"
        );
    }

    #[test]
    fn create_redacts_ecid_in_emitted_output_and_errors_while_preserving_on_disk_name() {
        let tmp = TempDir::new("ecid-redact");
        let ipsw = tmp.path().join("test.ipsw");
        let img = tmp.path().join("stub.img");
        let digests = write_synthetic_ipsw(&ipsw, &FixtureOpts::default());
        blank_image(&img, 32 << 20);

        let ecid_upper = format!("{TEST_ECID:X}");
        let ecid_lower = format!("{TEST_ECID:x}");
        let ecid_dec = format!("{TEST_ECID}");
        let assert_no_ecid = |label: &str, text: &str| {
            assert!(
                !text.contains(&ecid_upper)
                    && !text.contains(&ecid_lower)
                    && !text.contains(&ecid_dec),
                "{label} leaked ECID in output:\n{text}"
            );
        };

        // 1. Dry-run emitted plan must redact ECID while showing the redacted apticket entry.
        let server = spawn_mock_tss_server(
            SyntheticDigests {
                ibss: digests.ibss,
                ibot: digests.ibot,
                dcp2: digests.dcp2,
                extra: Vec::new(),
            },
            None,
            None,
            None,
        );
        let mut args = base_args(img.clone(), &ipsw);
        args.ecid = Some(format!("0x{TEST_ECID:x}"));
        args.tss_url = Some(server.url.clone());
        args.tss_cacert = Some(server.cacert.clone());
        let mut dry_out = Vec::new();
        run_with_output(&args, &mut dry_out).expect("dry-run succeeds");
        server.join();
        let dry_text = String::from_utf8(dry_out).unwrap();
        assert!(
            dry_text.contains("apticket.j413ap.<redacted>.im4m"),
            "dry-run output should show redacted apticket:\n{dry_text}"
        );
        assert_no_ecid("dry-run", &dry_text);
        refresh_inode(&img);

        // 2. Commit emitted plan must redact ECID while writing the exact on-disk filename.
        let server = spawn_mock_tss_server(digests, None, None, None);
        args.tss_url = Some(server.url.clone());
        args.tss_cacert = Some(server.cacert.clone());
        args.commit = true;
        let mut commit_out = Vec::new();
        run_with_output(&args, &mut commit_out).expect("commit succeeds");
        server.join();
        let commit_text = String::from_utf8(commit_out).unwrap();
        assert!(
            commit_text.contains("apticket.j413ap.<redacted>.im4m"),
            "commit output should show redacted apticket:\n{commit_text}"
        );
        assert_no_ecid("commit", &commit_text);

        // 3. Exact on-disk filename must preserve the unredacted ECID.
        refresh_inode(&img);
        let dev: Arc<dyn Device> = Arc::new(FileDevice::open(&img, false).unwrap());
        let mut stub = Stub::open(dev).unwrap();
        let vgid_str = stub.vgid_text();
        let on_disk_path = format!("{vgid_str}/Restore/apticket.j413ap.{TEST_ECID:X}.im4m");
        assert!(
            stub.find(Role::Preboot, &on_disk_path).unwrap().is_some(),
            "exact on-disk path {on_disk_path} must exist"
        );

        // 4. Error messages touching the ECID-bearing path must also redact the ECID.
        let dup_ops = vec![Op::Write {
            path: on_disk_path,
            content: Content::Bytes(b"dup".to_vec()),
            mode: 0o644,
        }];
        let err = edit::apply(&mut stub, Role::Preboot, &dup_ops, |_| Ok(())).unwrap_err();
        let err_text = err.to_string();
        assert!(
            err_text.contains("apticket.j413ap.<redacted>.im4m"),
            "error should show redacted path: {err_text}"
        );
        assert_no_ecid("edit error", &err_text);

        // 5. Ticket layout on the image: right as created; the personalized
        // ticket at the global name, then no global ticket at all, are
        // reported without the ECID (inspect needs no global ticket for it).
        assert_eq!(crate::firmware::ticket_layout(&stub).unwrap(), Vec::<String>::new());
        let global = format!("{vgid_str}/Restore/apticket.j413ap.im4m");
        let personal = format!("{vgid_str}/Restore/apticket.j413ap.{TEST_ECID:X}.im4m");
        let swap = vec![
            Op::Rename {
                from: global.clone(),
                to: format!("{global}.orig"),
            },
            Op::Rename {
                from: personal.clone(),
                to: global.clone(),
            },
        ];
        edit::apply(&mut stub, Role::Preboot, &swap, |_| Ok(())).unwrap();
        let p = crate::firmware::ticket_layout(&stub).unwrap();
        assert_eq!(p.len(), 1, "{p:?}");
        assert!(p[0].contains("apticket.j413ap.im4m is personalized"), "{p:?}");
        assert_no_ecid("swapped layout", &p.join("\n"));
        let drop_global = vec![Op::Rename {
            from: global.clone(),
            to: personal.clone(),
        }];
        edit::apply(&mut stub, Role::Preboot, &drop_global, |_| Ok(())).unwrap();
        let p = crate::firmware::ticket_layout(&stub).unwrap();
        assert_eq!(p, vec!["apticket.j413ap.im4m (the global ticket) is missing".to_string()]);
    }

    #[test]
    fn update_firmware_refuses_restore_bundle_path_change_before_staging() {
        let tmp = TempDir::new("fw-rbp-mismatch");
        let isc_img = tmp.path().join("isc.img");
        write_synthetic_isc(
            &isc_img,
            TEST_ECID,
            TEST_BOARD_ID,
            TEST_CHIP_ID,
            TEST_SECURITY_DOMAIN,
        );

        let ipsw_v1 = tmp.path().join("v1-default-rbp.ipsw");
        write_synthetic_ipsw(&ipsw_v1, &FixtureOpts::default());

        let ipsw_v2_changed = tmp.path().join("v2-system-restore.ipsw");
        write_synthetic_ipsw(
            &ipsw_v2_changed,
            &FixtureOpts {
                restore_bundle_path: Some(Value::String("./System/Restore".into())),
                build_version: Some("22G99"),
                ..Default::default()
            },
        );

        let app_dir = tmp.path().join("Finish Installation.app");
        fs::create_dir_all(app_dir.join("Contents/MacOS")).unwrap();
        fs::write(app_dir.join("Contents/Info.plist"), b"<plist/>").unwrap();
        fs::write(app_dir.join("Contents/MacOS/run"), b"#!/bin/sh\n").unwrap();

        let m1n1_path = tmp.path().join("m1n1.bin");
        let mut m1n1_bytes = b"m1n1-hdr##m1n1_ver##v1.4.20\0payload-body".to_vec();
        m1n1_bytes.extend_from_slice(b"STACKBOT");
        fs::write(&m1n1_path, &m1n1_bytes).unwrap();

        let step2_path = tmp.path().join("step2.sh");
        fs::write(
            &step2_path,
            "#!/bin/sh\nVGID=##VGID##\nPREBOOT=##PREBOOT##\nDISTRO=\"##DISTRO##\"\nkmutil configure-boot -c boot.bin --raw -v /Volumes/System\n",
        )
        .unwrap();

        let img = tmp.path().join("stub.img");
        blank_image(&img, 32 << 20);
        let container_uuid = stub::parse_uuid("44444444-5555-6666-7777-888888888888").unwrap();
        let mut create_args = base_args(img.clone(), &ipsw_v1);
        create_args.container_uuid = Some(container_uuid);
        create_args.no_personalize = true;
        create_args.object = Some(m1n1_path);
        create_args.esp_uuid = Some("99999999-8888-7777-6666-555555555555".into());
        create_args.step2 = Some(step2_path);
        create_args.app_dir = Some(app_dir);
        create_args.commit = true;
        run(&create_args).expect("initial stub create succeeds");
        refresh_inode(&img);

        // Disarm so the stub is in Installed state for update-firmware --stage.
        let disarm_journal = tmp.path().join("disarm.journal");
        let mut s = Session::open(
            Options {
                device: img.clone(),
                container: Some(container_uuid),
                journal: Some(disarm_journal),
                isc: Some(isc_img.clone()),
                commit: true,
            },
            true,
        )
        .unwrap();
        stage1::disarm(&mut s).expect("disarm succeeds");
        let xid_before = s.stub.cx.xid();
        drop(s);
        refresh_inode(&img);

        // 1. update-firmware --dry-run must refuse the RestoreBundlePath change.
        let mut dry_s = Session::open(
            Options {
                device: img.clone(),
                container: Some(container_uuid),
                journal: Some(tmp.path().join("fw-dry.journal")),
                isc: Some(isc_img.clone()),
                commit: false,
            },
            false,
        )
        .unwrap();
        let err = firmware::run(
            &mut dry_s,
            &firmware::Args {
                ipsw: Some(ipsw_v2_changed.to_string_lossy().into_owned()),
                basesystem: None,
                mode: firmware::Mode::DryRun,
            },
        )
        .unwrap_err();
        assert!(
            err.to_string().contains("RestoreBundlePath"),
            "dry-run refusal should explain RestoreBundlePath mismatch: {err}"
        );
        drop(dry_s);
        refresh_inode(&img);

        // 2. update-firmware --stage --commit must refuse BEFORE writing anything.
        let stage_journal = tmp.path().join("fw-stage.journal");
        let mut stage_s = Session::open(
            Options {
                device: img.clone(),
                container: Some(container_uuid),
                journal: Some(stage_journal.clone()),
                isc: Some(isc_img.clone()),
                commit: true,
            },
            true,
        )
        .unwrap();
        let err = firmware::run(
            &mut stage_s,
            &firmware::Args {
                ipsw: Some(ipsw_v2_changed.to_string_lossy().into_owned()),
                basesystem: None,
                mode: firmware::Mode::Stage,
            },
        )
        .unwrap_err();
        assert!(
            err.to_string().contains("RestoreBundlePath"),
            "stage refusal should explain RestoreBundlePath mismatch: {err}"
        );
        assert_eq!(
            stage_s.stub.cx.xid(),
            xid_before,
            "refused stage must not commit any transaction"
        );
        assert!(
            stage_s.journal.is_empty() && !stage_journal.exists(),
            "refused stage must leave journal untouched"
        );
        drop(stage_s);
        refresh_inode(&img);

        // 3. Follow-on dry-run with a matching RestoreBundlePath IPSW still succeeds cleanly.
        let mut ok_s = Session::open(
            Options {
                device: img,
                container: Some(container_uuid),
                journal: Some(tmp.path().join("fw-ok.journal")),
                isc: Some(isc_img),
                commit: false,
            },
            false,
        )
        .unwrap();
        firmware::run(
            &mut ok_s,
            &firmware::Args {
                ipsw: Some(ipsw_v1.to_string_lossy().into_owned()),
                basesystem: None,
                mode: firmware::Mode::DryRun,
            },
        )
        .expect("follow-on dry-run with matching RestoreBundlePath must succeed");
    }

    /// An installer-shaped synthetic stub, with an offline ECID ticket and
    /// an execute-window-sized object. No hardware, TSS or Apple bytes.
    fn upgrade_fixture(tmp: &TempDir, size: u64) -> (PathBuf, PathBuf, PathBuf) {
        let ipsw = tmp.path().join("old.ipsw");
        let digests = write_synthetic_ipsw(&ipsw, &FixtureOpts::default());
        let ticket = im4m(
            &[
                (b"ECID", int_u64(TEST_ECID)),
                (b"BORD", int_u64(TEST_BOARD_ID)),
                (b"CHIP", int_u64(TEST_CHIP_ID)),
                (b"SDOM", int_u64(TEST_SECURITY_DOMAIN)),
            ],
            &[
                (b"ibss", digests.ibss),
                (b"ibot", digests.ibot),
                (b"dcp2", digests.dcp2),
            ],
        );
        let ticket_path = tmp.path().join("offline.im4m");
        fs::write(&ticket_path, ticket).unwrap();
        let object = tmp.path().join("padded.macho");
        let mut bytes = b"\xcf\xfa\xed\xfe synthetic Mach-O STACKBOTchainload=99999999-8888-7777-6666-555555555555;m1n1/boot.bin\n\0\0\0\0".to_vec();
        bytes.resize(20 << 20, 0); // Greater than the former 16 MiB state reader limit.
        fs::write(&object, bytes).unwrap();
        let step2 = tmp.path().join("step2.sh");
        fs::write(&step2, "#!/bin/sh\nVGID=\"##VGID##\"\nPREBOOT=\"##PREBOOT##\"\nkmutil configure-boot -c boot.bin -v /Volumes/System\n").unwrap();
        let app = tmp.path().join("Finish Installation.app");
        fs::create_dir_all(app.join("Contents/MacOS")).unwrap();
        fs::write(app.join("Contents/MacOS/run"), b"#!/bin/sh\n").unwrap();
        let img = tmp.path().join("stub.img");
        blank_image(&img, size);
        let mut args = base_args(img.clone(), &ipsw);
        args.apticket = Some(ticket_path);
        args.object = Some(object);
        args.format = Format::MachO;
        args.step2 = Some(step2);
        args.app_dir = Some(app);
        args.commit = true;
        run(&args).unwrap();
        refresh_inode(&img);
        let isc = tmp.path().join("isc.img");
        write_synthetic_isc(
            &isc,
            TEST_ECID,
            TEST_BOARD_ID,
            TEST_CHIP_ID,
            TEST_SECURITY_DOMAIN,
        );
        (img, ipsw, isc)
    }

    fn upgrade_session(tmp: &TempDir, img: &Path, isc: &Path, commit: bool) -> Session {
        let container = Stub::open(Arc::new(FileDevice::open(img, true).unwrap())).unwrap().uuid;
        Session::open(
            Options {
                device: img.to_owned(),
                container: Some(container),
                journal: Some(tmp.path().join("firmware.journal")),
                isc: Some(isc.to_owned()),
                commit,
            },
            commit,
        )
        .unwrap()
    }

    fn snapshot_image(path: &Path) -> PathBuf {
        let before = path.with_extension("before");
        fs::copy(path, &before).unwrap();
        before
    }

    fn assert_image_unchanged(path: &Path, before: &Path) {
        let mut actual = fs::File::open(path).unwrap();
        let mut expected = fs::File::open(before).unwrap();
        assert_eq!(actual.metadata().unwrap().len(), expected.metadata().unwrap().len());
        let mut a = vec![0; 1 << 20];
        let mut b = vec![0; 1 << 20];
        loop {
            let n = actual.read(&mut a).unwrap();
            if n == 0 { break; }
            expected.read_exact(&mut b[..n]).unwrap();
            assert_eq!(&a[..n], &b[..n], "dry-run changed image bytes");
        }
    }

    #[test]
    fn firmware_upgrade_preserves_group_owners_padded_stage1_and_rolls_back() {
        let tmp = TempDir::new("firmware-preserve");
        // Sparse headroom keeps the real space policy active during the test.
        let (img, _, isc) = upgrade_fixture(&tmp, 1200 << 20);
        let incoming = tmp.path().join("new.ipsw");
        write_synthetic_ipsw(
            &incoming,
            &FixtureOpts {
                build_version: Some("22G99"),
                iboot_desc: Some(b"iBoot-999.1"),
                ..Default::default()
            },
        );
        let mut s = upgrade_session(&tmp, &img, &isc, true);
        let vgid = s.stub.vgid_text();
        // Owner-sync is separately implemented; the updater must preserve its
        // output without parsing, printing, or replacing account records.
        let owner_names = [
            "AdminUserRecoveryInfo.plist",
            "AllUsersInfo.plist",
            "CryptoUserInfo.plist",
        ];
        let mut ops = vec![
            Op::Mkdir {
                path: format!("{vgid}/var"),
            },
            Op::Mkdir {
                path: format!("{vgid}/var/db"),
            },
        ];
        for name in owner_names {
            ops.push(Op::Write {
                path: format!("{vgid}/var/db/{name}"),
                content: crate::edit::Content::Bytes(b"synthetic private owner record".to_vec()),
                mode: 0o600,
            });
        }
        crate::edit::apply(&mut s.stub, Role::Preboot, &ops, |_| Ok(())).unwrap();
        stage1::disarm(&mut s).unwrap();
        // The disarm setup is not part of the firmware update's journal.
        fs::remove_file(tmp.path().join("firmware.journal")).unwrap();
        drop(s);
        refresh_inode(&img);
        let mut dry = upgrade_session(&tmp, &img, &isc, false);
        let sys = SystemState::read(&dry.stub).unwrap();
        assert_eq!(sys.boot_bin.as_ref().unwrap().len(), 20 << 20);
        let report = firmware::recipe_report(&dry.stub, &sys).unwrap();
        assert!(report.contains("freshness requires owner-sync"));
        assert!(!report.contains("synthetic private owner record"));
        assert!(report.contains("preserved byte-for-byte"));
        let uuids: Vec<_> = dry.stub.volumes.iter().map(|v| (v.role, v.uuid)).collect();
        let data_sb = dry.stub.volume(Role::Data).unwrap().superblock().clone();
        let boot_before = boot::active(&dry.stub, Role::Preboot).unwrap();
        let old_ticket_name = format!("{vgid}/Restore/apticket.j413ap.{TEST_ECID:X}.im4m");
        let old_ticket = dry
            .stub
            .read(Role::Preboot, &old_ticket_name, 1 << 20)
            .unwrap();
        let original_sv = dry.stub.read(Role::System, SV, 1 << 20).unwrap();
        let original_bs = dry
            .stub
            .read(
                Role::Recovery,
                &format!("{vgid}/{}", firmware::BASESYSTEM),
                1 << 20,
            )
            .unwrap();
        let before = snapshot_image(&img);
        let fw_args = |mode| firmware::Args {
            ipsw: Some(incoming.to_string_lossy().into_owned()),
            basesystem: None,
            mode,
        };
        firmware::run(&mut dry, &fw_args(firmware::Mode::DryRun)).unwrap();
        assert_image_unchanged(&img, &before);
        assert!(!tmp.path().join("firmware.journal").exists());
        drop(dry);
        refresh_inode(&img);
        let mut s = upgrade_session(&tmp, &img, &isc, true);
        firmware::run(&mut s, &fw_args(firmware::Mode::Stage)).unwrap();
        let armed = SystemState::read(&s.stub).unwrap();
        assert_eq!(armed.markers(), Markers::Armed);
        assert_eq!(armed.build(), Some("22G99"));
        assert_eq!(armed.boot_bin, sys.boot_bin);
        assert_eq!(armed.step2, sys.step2);
        assert!(s.stub.find(Role::System, SV).unwrap().is_none());
        assert!(s.stub.find(Role::System, IAPM).unwrap().is_some());
        assert_eq!(s.stub.vgid_text(), vgid);
        assert_eq!(s.stub.vgid, s.stub.vol(Role::Data).uuid);
        assert_eq!(
            s.stub
                .volumes
                .iter()
                .map(|v| (v.role, v.uuid))
                .collect::<Vec<_>>(),
            uuids
        );
        let data_after = s.stub.volume(Role::Data).unwrap().superblock().clone();
        assert_eq!(data_after.fs_flags, data_sb.fs_flags);
        assert_eq!(data_after.omap_oid, data_sb.omap_oid);
        assert_eq!(data_after.root_tree_oid, data_sb.root_tree_oid);
        assert_eq!(boot::active(&s.stub, Role::Preboot).unwrap(), boot_before);
        for name in owner_names {
            let n = s
                .stub
                .find(Role::Preboot, &format!("{vgid}/var/db/{name}"))
                .unwrap()
                .unwrap();
            assert_eq!(n.mode, 0o600);
            assert_eq!((n.uid, n.gid), (crate::edit::STUB_OWNER.uid, crate::edit::STUB_OWNER.gid));
            assert_eq!(
                s.stub
                    .read(Role::Preboot, &format!("{vgid}/var/db/{name}"), 1 << 20)
                    .unwrap(),
                b"synthetic private owner record"
            );
        }
        assert_eq!(
            s.stub
                .read(
                    Role::Preboot,
                    &old_ticket_name.replace("/Restore/", "/Restore.prev-22G74/"),
                    1 << 20
                )
                .unwrap(),
            old_ticket
        );
        let new_global = s
            .stub
            .read(
                Role::Preboot,
                &format!("{vgid}/Restore/apticket.j413ap.im4m"),
                1 << 20,
            )
            .unwrap();
        assert!(
            crate::image4::Manifest::parse(&new_global)
                .unwrap()
                .property("ECID")
                .is_none()
        );
        assert!(
            s.stub
                .find(Role::Preboot, &old_ticket_name)
                .unwrap()
                .is_none()
        );
        stage1::rollback(&mut s).unwrap();
        let restored = SystemState::read(&s.stub).unwrap();
        assert_eq!(restored.markers(), Markers::Installed);
        assert_eq!(restored.boot_bin, sys.boot_bin);
        assert_eq!(restored.step2, sys.step2);
        assert_eq!(s.stub.read(Role::System, SV, 1 << 20).unwrap(), original_sv);
        assert_eq!(
            s.stub
                .read(
                    Role::Recovery,
                    &format!("{vgid}/{}", firmware::BASESYSTEM),
                    1 << 20
                )
                .unwrap(),
            original_bs
        );
        assert_eq!(
            s.stub
                .read(Role::Preboot, &old_ticket_name, 1 << 20)
                .unwrap(),
            old_ticket
        );
        assert!(s.journal.is_empty());
    }

    #[test]
    fn firmware_dry_run_refuses_armed_or_staged_stage1_without_writes() {
        let tmp = TempDir::new("firmware-preconditions");
        let (img, ipsw, isc) = upgrade_fixture(&tmp, 64 << 20);
        let args = firmware::Args {
            ipsw: Some(ipsw.to_string_lossy().into_owned()),
            basesystem: None,
            mode: firmware::Mode::DryRun,
        };
        let mut s = upgrade_session(&tmp, &img, &isc, false);
        let before = snapshot_image(&img);
        assert!(
            firmware::run(&mut s, &args)
                .unwrap_err()
                .to_string()
                .contains("installed stub")
        );
        assert_image_unchanged(&img, &before);
        drop(s);
        refresh_inode(&img);
        let mut s = upgrade_session(&tmp, &img, &isc, true);
        stage1::disarm(&mut s).unwrap();
        crate::edit::apply(
            &mut s.stub,
            Role::System,
            &[Op::Write {
                path: format!("{BOOT_BIN}.next"),
                content: crate::edit::Content::Bytes(b"different Stage 1".to_vec()),
                mode: 0o644,
            }],
            |_| Ok(()),
        )
        .unwrap();
        let before = snapshot_image(&img);
        for mode in [firmware::Mode::DryRun, firmware::Mode::Stage] {
            let args = firmware::Args {
                ipsw: args.ipsw.clone(),
                basesystem: None,
                mode,
            };
            assert!(
                firmware::run(&mut s, &args)
                    .unwrap_err()
                    .to_string()
                    .contains("Stage 1 files are already staged")
            );
        }
        assert_image_unchanged(&img, &before);
    }

    #[test]
    fn firmware_finalize_accepts_personalized_ticket_and_rejects_old_generation() {
        let tmp = TempDir::new("firmware-finalize-ticket");
        let (img, _, isc) = upgrade_fixture(&tmp, 64 << 20);
        let mut s = upgrade_session(&tmp, &img, &isc, true);
        // Global remains global while boot/active names its ECID sibling.
        firmware::verify_staged_boot(&s.stub).unwrap();
        let new_ipsw = tmp.path().join("new.ipsw");
        let new_digests = write_synthetic_ipsw(
            &new_ipsw,
            &FixtureOpts {
                iboot_desc: Some(b"iBoot-999.1"),
                build_version: Some("22G99"),
                ..Default::default()
            },
        );
        let vgid = s.stub.vgid_text();
        let global_path = format!("{vgid}/Restore/apticket.j413ap.im4m");
        let new_global = im4m(
            &[
                (b"BORD", int_u64(TEST_BOARD_ID)),
                (b"CHIP", int_u64(TEST_CHIP_ID)),
            ],
            &[
                (b"ibss", new_digests.ibss),
                (b"ibot", new_digests.ibot),
                (b"dcp2", new_digests.dcp2),
            ],
        );
        crate::edit::apply(
            &mut s.stub,
            Role::Preboot,
            &[
                Op::Rename {
                    from: global_path.clone(),
                    to: format!("{global_path}.old"),
                },
                Op::Write {
                    path: global_path,
                    content: crate::edit::Content::Bytes(new_global),
                    mode: 0o644,
                },
            ],
            |_| Ok(()),
        )
        .unwrap();
        let err = firmware::verify_staged_boot(&s.stub)
            .unwrap_err()
            .to_string();
        assert!(err.contains("digest is not the staged release"), "{err}");
        assert!(!err.contains(&format!("{TEST_ECID:X}")));
    }

    #[test]
    fn create_resolves_alternate_identity_boot_object_collision() {
        let tmp = TempDir::new("alt-identity-collision");
        // Selected identity has `iBSS` (ManifestRule 0, raw), while an absent
        // alternate component (`AltImg4Obj`, ManifestRule 1) names the exact
        // same DestinationPath. Planner, final check_dir_with_layout, and
        // follow-on `inspect` must all agree on the selected identity's rule.
        let ipsw = tmp.path().join("alt-rule.ipsw");
        let digests = write_synthetic_ipsw(
            &ipsw,
            &FixtureOpts {
                ibss_boot_object: Some(("./usr/standalone/firmware/shared-object.bin", 0)),
                absent_boot_objects: vec![(
                    "AltImg4Obj",
                    "./usr/standalone/firmware/shared-object.bin",
                    1,
                )],
                ..Default::default()
            },
        );
        let img = tmp.path().join("alt-rule.img");
        blank_image(&img, 32 << 20);

        let server = spawn_mock_tss_server(digests, None, None, None);
        let mut args = base_args(img.clone(), &ipsw);
        args.ecid = Some(format!("0x{TEST_ECID:x}"));
        args.tss_url = Some(server.url.clone());
        args.tss_cacert = Some(server.cacert.clone());
        args.commit = true;
        run(&args).expect("alternate absent BootObject rule must not break create verification");
        server.join();
        refresh_inode(&img);

        let dev: Arc<dyn Device> = Arc::new(FileDevice::open(&img, true).unwrap());
        let stub = Stub::open(dev).unwrap();
        let active = boot::active(&stub, Role::Preboot).unwrap().unwrap();
        for role in [Role::Preboot, Role::Recovery] {
            let check = boot::check_dir(&stub, role, &active).unwrap();
            assert!(check.named_by_ticket);
            assert!(check.mismatched.is_empty(), "mismatched: {:?}", check.mismatched);
            assert_eq!(check.objects, 2);
            assert_eq!(check.raw_objects, 1);
        }
        drop(stub);

        let inspect_s = Session::open(
            Options {
                device: img,
                container: None,
                journal: Some(tmp.path().join("alt-inspect.journal")),
                isc: None,
                commit: false,
            },
            false,
        )
        .unwrap();
        inspect::run(&inspect_s, false).expect("inspect agrees with selected identity layout");
    }

    #[test]
    fn create_handles_non_im4p_exclaveos_and_sidecars() {
        let tmp = TempDir::new("exclaveos");
        let ipsw = tmp.path().join("exclaveos.ipsw");
        let digests = write_synthetic_ipsw(
            &ipsw,
            &FixtureOpts {
                include_exclave_os: true,
                ..Default::default()
            },
        );

        // 1. --no-personalize mode (matches offline loop-image rehearsals).
        let img_nopers = tmp.path().join("exclave-nopers.img");
        blank_image(&img_nopers, 32 << 20);
        let mut args_np = base_args(img_nopers.clone(), &ipsw);
        args_np.no_personalize = true;
        args_np.commit = true;
        run(&args_np).expect("create --no-personalize must accept non-IM4P Ap,ExclaveOS");
        refresh_inode(&img_nopers);

        // 2. Personalized mode: Ap,ExclaveOS.dmg copied raw (ManifestRule 0),
        //    its 3 IM4P sidecars stitched (ManifestRule 1), and both stitched
        //    and raw counts verified in Preboot + Recovery + inspect.
        let img = tmp.path().join("exclave-pers.img");
        blank_image(&img, 32 << 20);
        let server = spawn_mock_tss_server(digests, None, None, None);
        let mut args = base_args(img.clone(), &ipsw);
        args.ecid = Some(format!("0x{TEST_ECID:x}"));
        args.tss_url = Some(server.url.clone());
        args.tss_cacert = Some(server.cacert.clone());
        args.commit = true;
        run(&args).expect("personalized create must handle Ap,ExclaveOS + 3 sidecars");
        server.join();
        refresh_inode(&img);

        let dev: Arc<dyn Device> = Arc::new(FileDevice::open(&img, true).unwrap());
        let stub = Stub::open(dev).unwrap();
        let vgid_str = stub.vgid_text();
        let active = boot::active(&stub, Role::Preboot).unwrap().unwrap();
        let expected_aea = b"AEA1\x00\x00\x00\x00synthetic-exclaveos-dmg-aea-payload";
        assert_eq!(
            stub.read(
                Role::Preboot,
                &format!("{vgid_str}/Restore/141-12144-174.dmg.aea"),
                1 << 20
            )
            .unwrap(),
            expected_aea
        );
        for role in [Role::Preboot, Role::Recovery] {
            let boot_aea = stub
                .read(
                    role,
                    &format!("{vgid_str}/boot/{active}/usr/standalone/firmware/FUD/Ap,ExclaveOS.dmg"),
                    1 << 20,
                )
                .unwrap();
            assert_eq!(boot_aea, expected_aea);
            let check = boot::check_dir(&stub, role, &active).unwrap();
            assert!(check.named_by_ticket);
            assert!(check.mismatched.is_empty(), "mismatched: {:?}", check.mismatched);
            // 2 base objects (iBoot, Ap,DCP2) + 3 ExclaveOS IM4P sidecars = 5 stitched IMG4s
            assert_eq!(check.objects, 5);
            // 1 raw ManifestRule 0 BootObject (Ap,ExclaveOS.dmg)
            assert_eq!(check.raw_objects, 1);
        }
        drop(stub);

        let inspect_s = Session::open(
            Options {
                device: img,
                container: None,
                journal: Some(tmp.path().join("exclave-inspect.journal")),
                isc: None,
                commit: false,
            },
            false,
        )
        .unwrap();
        inspect::run(&inspect_s, false).expect("inspect succeeds on ExclaveOS stub");
    }

    #[test]
    fn create_enforces_strict_system_firmware_and_dual_remediation() {
        let tmp = TempDir::new("strict-sfr");
        let ipsw = tmp.path().join("ipsw-27.2.ipsw");
        write_synthetic_ipsw(
            &ipsw,
            &FixtureOpts {
                product_version: Some("27.2"),
                build_version: Some("26B123"),
                iboot_desc: Some(b"mBoot-20457.80.1"),
                ..Default::default()
            },
        );
        let img = tmp.path().join("sfr.img");
        blank_image(&img, 32 << 20);

        // 1. Offline / cross-provisioning build with explicit --device-class and
        //    neither --isc nor --system-firmware must refuse in BOTH dry-run and
        //    --commit, even on an Apple Silicon host where /chosen is present.
        for commit in [false, true] {
            let case_img = tmp.path().join(format!("sfr-missing-{commit}.img"));
            blank_image(&case_img, 32 << 20);
            let mut args = base_args(case_img.clone(), &ipsw);
            args.system_firmware = None;
            args.no_personalize = true;
            args.commit = commit;
            let err = run(&args).unwrap_err();
            let msg = err.to_string();
            assert!(
                msg.contains("--isc") && msg.contains("--system-firmware"),
                "missing system firmware refusal should mention both flags (commit={commit}): {msg}"
            );
            assert!(fs::read(&case_img).unwrap().iter().all(|&b| b == 0));
        }

        // 2. Older --system-firmware must refuse with BOTH fixes named:
        //    updating macOS OR non-erase DFU revive (`idevicerestore` update mode).
        let old_img = tmp.path().join("sfr-old.img");
        blank_image(&old_img, 32 << 20);
        let mut old_args = base_args(old_img.clone(), &ipsw);
        old_args.system_firmware = Some("26.2".into());
        old_args.no_personalize = true;
        old_args.commit = true;
        let err = run(&old_args).unwrap_err();
        let msg = err.to_string();
        assert!(msg.contains("27.2") && msg.contains("26.2"), "got: {msg}");
        assert!(msg.contains("update macOS"), "must mention updating macOS: {msg}");
        assert!(
            msg.contains("DFU revive") && msg.contains("idevicerestore"),
            "must mention non-erase DFU revive with idevicerestore: {msg}"
        );
        assert!(fs::read(&old_img).unwrap().iter().all(|&b| b == 0));

        // 3. Invalid --system-firmware string is refused before formatting.
        let bad_img = tmp.path().join("sfr-bad.img");
        blank_image(&bad_img, 32 << 20);
        let mut bad_args = base_args(bad_img, &ipsw);
        bad_args.system_firmware = Some("not-a-version".into());
        bad_args.no_personalize = true;
        let err = run(&bad_args).unwrap_err();
        assert!(err.to_string().contains("--system-firmware"), "got: {err}");

        // 4. --system-firmware disagreeing with --isc is refused.
        let isc_img = tmp.path().join("isc.img");
        write_synthetic_isc(&isc_img, TEST_ECID, 0x0a, 0x8112, 1); // SFR ProductVersion = "14.0"
        let conflict_img = tmp.path().join("sfr-conflict.img");
        blank_image(&conflict_img, 32 << 20);
        let mut conflict = base_args(conflict_img, &ipsw);
        conflict.isc = Some(isc_img);
        conflict.system_firmware = Some("27.2".into());
        conflict.no_personalize = true;
        let err = run(&conflict).unwrap_err();
        assert!(err.to_string().contains("disagrees"), "got: {err}");

        // 5. Point-release iBoot1 mismatch on matching macOS version (27.2) is caught.
        let target = Target {
            device_class: "j413ap".into(),
            board: Some("0x0a".into()),
            chip: Some("0x8112".into()),
        };
        let err = firmware::plan_ipsw(
            &ipsw.to_string_lossy(),
            &target,
            None,
            &PlanPolicy {
                installed: None,
                system_firmware: Some("27.2"),
                system_iboot: Some("mBoot-20457.41.3"),
                require_system_firmware: true,
                check_kernel_os_firmware: false,
                strict_gates: true,
                skip_basesystem: false,
            },
        )
        .err()
        .expect("newer target iBoot must be refused");
        let msg = err.to_string();
        assert!(
            msg.contains("mBoot-20457.80.1")
                && msg.contains("mBoot-20457.41.3")
                && msg.contains("idevicerestore"),
            "unexpected iBoot refusal: {msg}"
        );

        // Matching iBoot version passes cleanly.
        firmware::plan_ipsw(
            &ipsw.to_string_lossy(),
            &target,
            None,
            &PlanPolicy {
                installed: None,
                system_firmware: Some("27.2"),
                system_iboot: Some("mBoot-20457.80.1"),
                require_system_firmware: true,
                check_kernel_os_firmware: false,
                strict_gates: true,
                skip_basesystem: false,
            },
        )
        .expect("matching iBoot version must pass");

        // 6. Matching --system-firmware 27.2 allows offline create --commit.
        let mut ok_args = base_args(img, &ipsw);
        ok_args.system_firmware = Some("27.2".into());
        ok_args.no_personalize = true;
        ok_args.commit = true;
        run(&ok_args).expect("offline create with matching --system-firmware succeeds");
    }

    #[test]
    fn cross_provisioning_never_borrows_host_chosen_firmware() {
        let tmp = TempDir::new("chosen-sfr-scope");
        let ipsw = tmp.path().join("dummy.ipsw");
        let img = tmp.path().join("stub.img");
        let make_local = || {
            let mut a = base_args(img.clone(), &ipsw);
            a.device_class = None;
            a.system_firmware = None;
            a
        };

        // Omitting all target flags and --isc (e.g. regular image with
        // --no-personalize on an Apple Silicon host) must NEVER borrow host
        // /chosen firmware or iBoot1 as target evidence.
        let local = make_local();
        assert_eq!(
            resolve_target_firmware(
                &local,
                "j413ap",
                None,
                None,
                false,
                Some("j413ap"),
                Some("27.2"),
                Some("mBoot-20457.80.1"),
            ),
            TargetFirmwareEvidence {
                system_firmware: None,
                system_iboot: None,
            }
        );

        // Even an --isc on the live boot disk without an SFR SystemVersion.plist
        // must NOT fall back to host /chosen firmware.
        let mut local_isc = make_local();
        local_isc.isc = Some(PathBuf::from("/dev/nvme0n1p1"));
        assert_eq!(
            resolve_target_firmware(
                &local_isc,
                "j413ap",
                None,
                None,
                true,
                Some("j413ap"),
                Some("27.2"),
                Some("mBoot-20457.80.1"),
            ),
            TargetFirmwareEvidence {
                system_firmware: None,
                system_iboot: None,
            }
        );

        // Local Mac with live-boot-disk --isc carrying SFR SystemVersion.plist
        // uses iSC SFR and checks /chosen iBoot1 for point-release mismatches.
        let ev = resolve_target_firmware(
            &local_isc,
            "j413ap",
            None,
            Some("27.2.1".into()),
            true,
            Some("j413ap"),
            Some("27.2"),
            Some("mBoot-20457.80.1"),
        );
        assert_eq!(ev.system_firmware.as_deref(), Some("27.2.1"));
        assert_eq!(ev.system_iboot.as_deref(), Some("mBoot-20457.80.1"));

        // Non-live-boot-disk block --isc (e.g. USB disk or loopback from another
        // Mac) uses only its own SFR plist, never host /chosen iBoot1 or SFR.
        assert_eq!(
            resolve_target_firmware(
                &local_isc,
                "j413ap",
                None,
                Some("27.2".into()),
                false,
                Some("j413ap"),
                Some("27.2"),
                Some("mBoot-20457.80.1"),
            ),
            TargetFirmwareEvidence {
                system_firmware: Some("27.2".into()),
                system_iboot: None,
            }
        );
        assert_eq!(
            resolve_target_firmware(
                &local_isc,
                "j413ap",
                None,
                None,
                false,
                Some("j413ap"),
                Some("27.2"),
                Some("mBoot-20457.80.1"),
            ),
            TargetFirmwareEvidence {
                system_firmware: None,
                system_iboot: None,
            }
        );

        // Cross-provisioning for a different device class on an Apple Silicon host
        // must NOT borrow host /chosen firmware or iBoot1.
        let mut other_class = make_local();
        other_class.device_class = Some("j516sap".into());
        assert_eq!(
            resolve_target_firmware(
                &other_class,
                "j516sap",
                None,
                None,
                false,
                Some("j413ap"),
                Some("27.2"),
                Some("mBoot-20457.80.1"),
            ),
            TargetFirmwareEvidence {
                system_firmware: None,
                system_iboot: None,
            }
        );

        // Explicit target overrides (--device-class, --ecid, --apticket) also
        // never borrow host /chosen iBoot1 even when --isc is on live boot disk.
        let mut with_ecid = make_local();
        with_ecid.isc = Some(PathBuf::from("/dev/nvme0n1p1"));
        with_ecid.ecid = Some("0x123456789abcde".into());
        assert_eq!(
            resolve_target_firmware(
                &with_ecid,
                "j413ap",
                None,
                Some("27.2".into()),
                true,
                Some("j413ap"),
                Some("27.2"),
                Some("mBoot-20457.80.1"),
            ),
            TargetFirmwareEvidence {
                system_firmware: Some("27.2".into()),
                system_iboot: None,
            }
        );

        let mut with_ticket = make_local();
        with_ticket.apticket = Some(tmp.path().join("other.im4m"));
        assert_eq!(
            resolve_target_firmware(
                &with_ticket,
                "j413ap",
                None,
                None,
                false,
                Some("j413ap"),
                Some("27.2"),
                Some("mBoot-20457.80.1"),
            ),
            TargetFirmwareEvidence {
                system_firmware: None,
                system_iboot: None,
            }
        );

        // Cross-provisioning with explicit --system-firmware uses target evidence only.
        let mut explicit = other_class;
        explicit.system_firmware = Some("26.2".into());
        assert_eq!(
            resolve_target_firmware(
                &explicit,
                "j516sap",
                Some("26.2".into()),
                None,
                false,
                Some("j413ap"),
                Some("27.2"),
                Some("mBoot-20457.80.1"),
            ),
            TargetFirmwareEvidence {
                system_firmware: Some("26.2".into()),
                system_iboot: None,
            }
        );

        // Handoff text keeps paired-recovery LocalPolicy creation as its own
        // Linux command, distinct from 1TR enrollment.
        let handoff = handoff_steps_text("Aurora Linux", "11111111-2222-3333-4444-555555555555", true, false);
        assert!(handoff.contains("separate") && handoff.contains("aurora-stub policy"));
        assert!(!handoff.contains("Until that lands"));
        assert!(handoff.contains("Owner files NOT written") && handoff.contains("aurora-stub owner-sync"));
        let written = handoff_steps_text("Aurora Linux", "11111111-2222-3333-4444-555555555555", true, true);
        assert!(written.contains("Owner files written from the macOS install"));
        assert!(written.contains("Preboot/11111111-2222-3333-4444-555555555555/var/db"));
        assert!(written.contains("re-run `aurora-stub owner-sync`"));
    }

    /// Mark the volume in `slot` encrypted the way its superblock says it:
    /// clear APFS_FS_UNENCRYPTED and reseal the block in place.
    /// A key source with no enclave: blocks are XORed under their number,
    /// records are made up, and every call is logged. `refuse_new` and
    /// `refuse_retire` answer EPERM, as the kernel does under xart_guard=2.
    struct StandInKeys {
        dev: Arc<dyn Device>,
        refuse_new: bool,
        refuse_retire: bool,
        log: std::sync::Mutex<Vec<String>>,
    }

    struct StandInIo {
        dev: Arc<dyn Device>,
        key: u8,
    }

    impl StandInIo {
        fn cipher(&self, block: u64, buf: &mut [u8]) {
            for (i, chunk) in buf.chunks_mut(4096).enumerate() {
                let t = (block + i as u64).to_le_bytes();
                for (j, b) in chunk.iter_mut().enumerate() {
                    *b ^= self.key ^ t[j % 8] ^ (j as u8);
                }
            }
        }
    }

    impl apfuse_fs::device::KeyedIo for StandInIo {
        fn read_block(&self, paddr: u64, bs: usize, buf: &mut [u8]) -> std::io::Result<()> {
            self.dev.read_at(paddr * bs as u64, buf)?;
            self.cipher(paddr, buf);
            Ok(())
        }
        fn writes(&self) -> bool {
            true
        }
        fn write_volume_blocks(&self, paddr: u64, tweak: u64, buf: &[u8]) -> std::io::Result<()> {
            let mut sealed = buf.to_vec();
            self.cipher(tweak, &mut sealed);
            self.dev.write_at(paddr * 4096, &sealed)
        }
    }

    impl StandInKeys {
        fn new(dev: &Arc<dyn Device>) -> Self {
            StandInKeys {
                dev: Arc::clone(dev),
                refuse_new: false,
                refuse_retire: false,
                log: std::sync::Mutex::new(Vec::new()),
            }
        }
        fn note(&self, what: &str) {
            self.log.lock().unwrap().push(what.to_string());
        }
        fn calls(&self) -> Vec<String> {
            self.log.lock().unwrap().clone()
        }
    }

    fn eperm() -> crate::Error {
        crate::Error::Io(std::io::Error::from_raw_os_error(libc::EPERM))
    }

    impl keys::KeySource for StandInKeys {
        fn new_volume_key(&self, _uuid: &[u8; 16]) -> Result<Vec<u8>> {
            self.note("new_volume_key");
            if self.refuse_new {
                return Err(eperm());
            }
            Ok(vec![0x30; 346])
        }
        fn new_media_key(&self, _uuid: &[u8; 16]) -> Result<[u8; keys::MEDIA_KEY_LEN]> {
            self.note("new_media_key");
            Ok([0x77; keys::MEDIA_KEY_LEN])
        }
        fn retire_volume_key(&self, _uuid: &[u8; 16], _record: &[u8]) -> Result<()> {
            self.note("retire_volume_key");
            if self.refuse_retire {
                return Err(eperm());
            }
            Ok(())
        }
        fn media_io<'a>(&'a self, _w: &[u8]) -> Box<dyn apfuse_fs::device::KeyedIo + 'a> {
            Box::new(StandInIo {
                dev: Arc::clone(&self.dev),
                key: 0x5a,
            })
        }
        fn volume_io<'a>(
            &'a self,
            _uuid: [u8; 16],
            _record: &[u8],
        ) -> Box<dyn apfuse_fs::device::KeyedIo + 'a> {
            Box::new(StandInIo {
                dev: Arc::clone(&self.dev),
                key: 0xc3,
            })
        }
    }

    /// A one-volume container on a fresh image: the device, its UUID and the
    /// UUID of its volume.
    fn container_to_replace(tmp: &TempDir) -> (Arc<dyn Device>, [u8; 16], [u8; 16]) {
        let img = tmp.path().join("old.img");
        blank_image(&img, 64 << 20);
        let dev: Arc<dyn Device> = Arc::new(FileDevice::open(&img, false).unwrap());
        let mut data = VolumeOptions::new("Old - Data");
        data.role = VolumeRole::DATA;
        let cx = format_container(
            Arc::clone(&dev),
            FormatOptions {
                block_size: NX_DEFAULT_BLOCK_SIZE,
                block_count: None,
                uuid: None,
                max_file_systems: Some(4),
                initial_volume: Some(data),
            },
        )
        .unwrap();
        let vol = apfuse_fs::Volume::superblock_in_slot(&cx, 0).unwrap().vol_uuid;
        (dev, cx.superblock().uuid, vol)
    }

    fn data_opts(uuid: Option<[u8; 16]>) -> VolumeOptions {
        let mut o = VolumeOptions::new("Aurora - Data");
        o.role = VolumeRole::DATA;
        o.uuid = uuid;
        o
    }

    fn still_the_old_container(dev: &Arc<dyn Device>, uuid: [u8; 16]) {
        let cx = Container::open(Arc::clone(dev)).expect("the old container is still there");
        assert_eq!(cx.superblock().uuid, uuid);
        assert_eq!(cx.volume_slots().len(), 1);
    }

    #[test]
    fn a_refused_volume_key_leaves_the_old_container_unchanged() {
        let tmp = TempDir::new("refused-volume-key");
        let (dev, old, _) = container_to_replace(&tmp);
        let mut keys = StandInKeys::new(&dev);
        keys.refuse_new = true;
        let err = format_encrypted(&dev, &keys, data_opts(None), 4, None, "26B131", &[])
            .expect_err("EPERM for the volume key is refused");
        assert!(matches!(err, crate::Error::Refused(_)), "{err}");
        still_the_old_container(&dev, old);
        assert_eq!(keys.calls(), ["new_media_key", "new_volume_key"]);
    }

    #[test]
    fn a_reused_data_uuid_retires_the_old_record_before_the_new_key() {
        let tmp = TempDir::new("reused-data-uuid");
        let (dev, old, vol) = container_to_replace(&tmp);
        let old_keys: Vec<OldKey> = vec![(vol, vec![0x31; 346]), ([0x42; 16], vec![0x32; 346])];

        // The retire refused (xart_guard=2): nothing written, no new key.
        let mut keys = StandInKeys::new(&dev);
        keys.refuse_retire = true;
        let err = format_encrypted(
            &dev,
            &keys,
            data_opts(Some(vol)),
            4,
            None,
            "26B131",
            &old_keys,
        )
        .expect_err("a refused retire stops before the format");
        assert!(matches!(err, crate::Error::Refused(_)), "{err}");
        still_the_old_container(&dev, old);
        assert_eq!(keys.calls(), ["new_media_key", "retire_volume_key"]);

        // Allowed: the reused UUID's record goes first, the others after.
        let keys = StandInKeys::new(&dev);
        let cx = format_encrypted(
            &dev,
            &keys,
            data_opts(Some(vol)),
            4,
            None,
            "26B131",
            &old_keys,
        )
        .expect("replaced");
        assert_ne!(cx.superblock().uuid, old);
        let data = apfuse_fs::Volume::superblock_in_slot(&cx, 0).unwrap();
        assert_eq!(data.vol_uuid, vol);
        assert!(data.is_encrypted());
        assert_eq!(
            keys.calls(),
            ["new_media_key", "retire_volume_key", "new_volume_key", "retire_volume_key"]
        );
    }

    fn mark_volume_encrypted(img: &Path, slot: usize) {
        use apfuse_core::checksum;
        use apfuse_core::pod;
        use apfuse_core::volume::{ApfsSuperblock, fs_flag};
        use std::os::unix::fs::FileExt;

        let (paddr, bs) = {
            let dev: Arc<dyn Device> = Arc::new(FileDevice::open(img, true).unwrap());
            let cx = Container::open(dev).unwrap();
            let oid = cx.volume_oid(slot).unwrap();
            (cx.resolve_at(cx.omap(), oid, cx.xid()).unwrap(), cx.block_size())
        };
        let f = fs::OpenOptions::new().read(true).write(true).open(img).unwrap();
        let mut block = vec![0u8; bs];
        f.read_exact_at(&mut block, paddr as u64 * bs as u64).unwrap();
        let flags = pod::read::<ApfsSuperblock>(&block).unwrap().fs_flags.get();
        let at = std::mem::offset_of!(ApfsSuperblock, fs_flags);
        block[at..at + 8].copy_from_slice(&(flags & !fs_flag::UNENCRYPTED).to_le_bytes());
        checksum::seal(&mut block);
        f.write_all_at(&block, paddr as u64 * bs as u64).unwrap();
        refresh_inode(img);
    }

    #[test]
    fn replaces_a_stub_whose_data_volume_is_encrypted() {
        let tmp = TempDir::new("encrypted-data-stub");
        let ipsw = tmp.path().join("good.ipsw");
        write_synthetic_ipsw(&ipsw, &FixtureOpts::default());
        let uuid_of = |img: &Path| {
            let dev: Arc<dyn Device> = Arc::new(FileDevice::open(img, true).unwrap());
            Container::open(dev).unwrap().superblock().uuid
        };
        let make_stub = |name: &str| {
            let img = tmp.path().join(name);
            blank_image(&img, 32 << 20);
            let mut args = base_args(img.clone(), &ipsw);
            args.no_personalize = true;
            args.commit = true;
            run(&args).expect("create a stub");
            refresh_inode(&img);
            img
        };
        let replace = |img: &Path| {
            let mut args = base_args(img.to_path_buf(), &ipsw);
            args.no_personalize = true;
            args.commit = true;
            args.force = true;
            args.replace_container = Some(uuid_of(img));
            let out = run(&args);
            refresh_inode(img);
            out
        };

        // The stub's Data volume (slot 0) encrypted: it is still our stub.
        let img = make_stub("data-encrypted.img");
        let old = uuid_of(&img);
        mark_volume_encrypted(&img, 0);
        replace(&img).expect("a stub with an encrypted Data volume is replaced");
        assert_ne!(uuid_of(&img), old);

        // Its System volume (slot 1) encrypted: refused, container untouched.
        let img = make_stub("system-encrypted.img");
        let old = uuid_of(&img);
        mark_volume_encrypted(&img, 1);
        let err = replace(&img).expect_err("an encrypted System volume is protected");
        assert!(err.to_string().contains("protected encrypted"), "unexpected error: {err}");
        assert_eq!(uuid_of(&img), old);
    }
}
