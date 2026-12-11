// SPDX-License-Identifier: MIT OR GPL-2.0-only
//! `update-firmware`: replace the stub's OS firmware from a restore image.
//!
//! The firmware a stub boots is the boot directory Apple's Bootability builds
//! in Preboot and Recovery from the stub's Restore bundle and the release's
//! global ticket, and the LocalPolicy's `nsih` must name that ticket. Linux
//! can build the bundle but cannot sign a policy, so this follows the design's
//! Mode M: Linux replaces the Restore bundle, the paired BaseSystem and the
//! version metadata and arms Finish Installation; the owner then runs
//! `bless --setBoot` from macOS, which personalizes the new firmware, and the
//! Finish Installation boot, which signs the stub's Permissive policy for it
//! and enrolls Stage 1 again. `--finalize` checks the result after that boot
//! and removes the previous generation.
//!
//! The bundle is what asahi-installer's `stub.py` writes: the build identity
//! for this Mac, reduced to that one identity, its firmware members at their
//! IPSW paths, the Bootability bundle, and the release's tickets.

use std::path::{Path, PathBuf};

use crate::boot::{self, short};
use crate::edit::{Content, Done, Fill, Op};
use crate::error::{Result, refuse};
use crate::hash::{hex_upper, sha384};
use crate::image4::{Im4p, Manifest};
use crate::plist::{self, Value};
use crate::session::Session;
use crate::source;
use crate::stage1;
use crate::stub::{Role, Stub};
use crate::system::{APPS, BOOTCACHES, IAPM, IAPM_OFF, Markers, NEXT, PLATFORM, SV, SystemState};
use crate::zip::{Archive, Entry};

/// OS firmware versions whose coprocessor interfaces the Asahi GPU driver
/// (`drivers/gpu/drm/asahi`, versions `V12_3` and `V13_5`) speaks. Staging
/// any other firmware would leave Linux without a working GPU.
const KERNEL_OS_FIRMWARE: [&str; 3] = ["12.3", "12.3.1", "13.5"];

/// Free space that must remain after staging.
const HEADROOM: u64 = 1 << 30;

/// Identity members the installer leaves out of the bundle: disk images and
/// what only a full restore uses.
const NOT_COPIED: [&str; 5] = [
    "BaseSystem",
    "OS",
    "Ap,SystemVolumeCanonicalMetadata",
    "RestoreRamDisk",
    "RestoreTrustCache",
];

pub(crate) const BASESYSTEM: &str = "usr/standalone/firmware/arm64eBaseSystem.dmg";

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Mode {
    DryRun,
    Stage,
    Finalize,
}

pub struct Args {
    pub ipsw: Option<String>,
    pub basesystem: Option<PathBuf>,
    pub mode: Mode,
}

/// The release a bundle was built from, read from its reduced manifest.
pub(crate) struct Release {
    pub version: String,
    pub build: String,
    pub board: String,
    pub chip: String,
    pub device_class: String,
}

/// Which BuildManifest identity to select from an IPSW.
pub(crate) struct Target {
    pub device_class: String,
    pub board: Option<String>,
    pub chip: Option<String>,
}

fn identity_release(manifest: &Value, identity: &Value) -> Option<Release> {
    Some(Release {
        version: manifest.string_at(&["ProductVersion"])?.to_string(),
        build: manifest.string_at(&["ProductBuildVersion"])?.to_string(),
        board: identity.string_at(&["ApBoardID"])?.to_string(),
        chip: identity.string_at(&["ApChipID"])?.to_string(),
        device_class: identity.string_at(&["Info", "DeviceClass"])?.to_string(),
    })
}

/// Parse and validate `bless2.RestoreBundlePath` from `usr/standalone/bootcaches.plist`.
///
/// Defaults to `"Restore"` when `bless2` or `RestoreBundlePath` is absent.
/// Strips an optional leading `"./"` and refuses non-string values, empty or
/// absolute paths, `.` / `..` segments, and paths that collide with fixed stub
/// directories or markers (`boot`, `usr`, `Library`, `System`, `System/Library`,
/// `.IAPhysicalMedia`, recovery apps).
pub(crate) fn parse_restore_bundle_path(bootcaches: &[u8]) -> Result<String> {
    let doc = plist::parse(bootcaches)?;
    let Some(bless2) = doc.get("bless2") else {
        return Ok("Restore".into());
    };
    if bless2.as_dict().is_none() {
        refuse!("bootcaches.plist bless2 must be a dictionary");
    }
    let Some(raw_val) = bless2.get("RestoreBundlePath") else {
        return Ok("Restore".into());
    };
    let Some(raw) = raw_val.as_str() else {
        refuse!("bootcaches.plist bless2.RestoreBundlePath must be a string");
    };
    let rel = raw.strip_prefix("./").unwrap_or(raw);
    if rel.is_empty()
        || rel.starts_with('/')
        || rel.ends_with('/')
        || rel.contains('\\')
        || rel.chars().any(|c| c.is_control())
    {
        refuse!("unsupported bootcaches.plist bless2.RestoreBundlePath {raw:?}");
    }
    let segments: Vec<&str> = rel.split('/').collect();
    if segments
        .iter()
        .any(|s| s.is_empty() || *s == "." || *s == "..")
    {
        refuse!("unsupported bootcaches.plist bless2.RestoreBundlePath {raw:?}");
    }
    let first = segments[0];
    let lower = rel.to_ascii_lowercase();
    if first.eq_ignore_ascii_case("boot")
        || first.eq_ignore_ascii_case("usr")
        || first.eq_ignore_ascii_case("library")
        || first.eq_ignore_ascii_case(IAPM)
        || first.eq_ignore_ascii_case(IAPM_OFF)
        || APPS.iter().any(|app| first.eq_ignore_ascii_case(app))
        || lower == "system"
        || lower == "system/library"
        || lower.starts_with("system/library/")
    {
        refuse!(
            "bootcaches.plist bless2.RestoreBundlePath {raw:?} collides with reserved stub paths"
        );
    }
    Ok(rel.to_string())
}

/// Read the Restore bundle relative path configured in `System:/usr/standalone/bootcaches.plist`,
/// defaulting to `"Restore"` when `bootcaches.plist` is absent.
pub(crate) fn configured_restore_path(stub: &Stub) -> Result<String> {
    match stub.read_optional(Role::System, BOOTCACHES, 1 << 20)? {
        Some(bytes) => parse_restore_bundle_path(&bytes),
        None => Ok("Restore".into()),
    }
}

/// The installed Restore bundle: its spelling in Preboot and its release.
#[allow(dead_code)]
pub(crate) struct Installed {
    pub bundle: String,
    pub release: Release,
    pub ticket: Vec<u8>,
}

/// Before `policy` creates the stub's first LocalPolicy: the stub's macOS
/// must not be newer than the Mac's system firmware, read from the
/// iSCPreboot container at `isc` (the gate `create` applies). Returns the
/// ticket the stub boots, which the enclave creates the policy against (see
/// [`booted_ticket`]).
pub fn policy_preflight(stub: &Stub, isc: &Path) -> Result<Vec<u8>> {
    let inst = installed(stub)?;
    // A policy makes the stub bootable; one iBoot would boot as full macOS
    // must be armed first. Only the marker files and the boot directory
    // listing are read here, so a large or odd boot object can't block it.
    crate::system::check_bootable(
        crate::system::read_markers(stub)?,
        boot::has_enrolled(stub)?,
    )?;
    let Some(sfr) = system_firmware_from_isc_only(isc)? else {
        refuse!(
            "iSCPreboot has no SFR/current/SystemVersion.plist: cannot check the stub against the Mac's system firmware"
        );
    };
    if version_gt(&inst.release.version, &sfr) {
        refuse!(
            "the stub's macOS {} is newer than the Mac's system firmware {sfr}; update the system firmware first",
            inst.release.version
        );
    }
    check_ticket_layout(stub, &inst)?;
    booted_ticket(stub, &inst)
}

/// The tickets in the installed Restore bundle, by file name.
fn restore_tickets(stub: &Stub, inst: &Installed) -> Result<Vec<(String, Vec<u8>)>> {
    let vgid = stub.vgid_text();
    let vol = stub.volume(Role::Preboot)?;
    let dir_rel = format!("{vgid}/{}", inst.bundle);
    let Some(dir) = crate::stub::find(&vol, &dir_rel)? else {
        refuse!("Preboot has no {dir_rel}");
    };
    let mut tickets = Vec::new();
    for (name, node) in crate::stub::list(&vol, &dir)? {
        if node.is_dir() || !is_ticket_name(&name) {
            continue;
        }
        let t = stub.read(Role::Preboot, &format!("{dir_rel}/{name}"), 1 << 20)?;
        tickets.push((name, t));
    }
    Ok(tickets)
}

/// Refuse a Restore bundle whose tickets are filed under the wrong names.
/// bputil verifies the Restore bundle against `apticket.<class>.im4m` and
/// fails with "Manifest verification failed" (EAUTH) when a personalized
/// ticket sits there; the ECID ticket belongs at `apticket.<class>.<ECID>.im4m`.
fn check_ticket_layout(stub: &Stub, inst: &Installed) -> Result<()> {
    let tickets = restore_tickets(stub, inst)?;
    let problems = ticket_layout_problems(&inst.release.device_class, &tickets);
    if !problems.is_empty() {
        refuse!(
            "Preboot/{}/{} has a ticket layout bputil refuses: {}",
            stub.vgid_text(),
            inst.bundle,
            problems.join("; ")
        );
    }
    Ok(())
}

/// The ticket-layout problems of the stub's installed Restore bundle, for
/// `inspect` (empty when the layout is right). Unlike [`installed`], this
/// does not need the global ticket, whose absence it reports.
pub(crate) fn ticket_layout(stub: &Stub) -> Result<Vec<String>> {
    let (bundle, release) = installed_bundle(stub)?;
    let inst = Installed {
        bundle,
        release,
        ticket: Vec::new(),
    };
    let tickets = restore_tickets(stub, &inst)?;
    Ok(ticket_layout_problems(&inst.release.device_class, &tickets))
}

/// What is wrong with a Restore bundle's ticket names: the global name must
/// hold a ticket without an ECID, and `apticket.<class>.<hex>.im4m` must hold
/// a ticket personalized to that ECID. Other names are left alone.
pub(crate) fn ticket_layout_problems(class: &str, tickets: &[(String, Vec<u8>)]) -> Vec<String> {
    let global = format!("apticket.{class}.im4m");
    let prefix = format!("apticket.{class}.").to_ascii_lowercase();
    let mut problems = Vec::new();
    let mut have_global = false;
    for (name, bytes) in tickets {
        // Problems are shown and reported: never with the Mac's ECID.
        let shown = crate::edit::redact_ecid_in_path(name);
        let lower = name.to_ascii_lowercase();
        let ecid_in_name = if lower == global.to_ascii_lowercase() {
            have_global = true;
            None
        } else if let Some(mid) = lower
            .strip_prefix(&prefix)
            .and_then(|r| r.strip_suffix(".im4m"))
            .filter(|m| !m.is_empty() && m.bytes().all(|b| b.is_ascii_hexdigit()))
        {
            match u64::from_str_radix(mid, 16) {
                Ok(v) => Some(v),
                Err(_) => {
                    problems.push(format!("{shown}: the ECID in its name does not fit 64 bits"));
                    continue;
                }
            }
        } else {
            continue;
        };
        let ecid = match Manifest::parse(bytes) {
            Ok(m) => m.property("ECID").and_then(|v| v.int()),
            Err(e) => {
                problems.push(format!("{shown}: not an IM4M ({e})"));
                continue;
            }
        };
        match (ecid_in_name, ecid) {
            (None, Some(_)) => problems.push(format!(
                "{shown} is personalized; it must be the global ticket, \
                 and the personalized one belongs at apticket.{class}.<ECID>.im4m"
            )),
            (Some(_), None) => problems.push(format!("{shown} is a global ticket under an ECID name")),
            (Some(n), Some(e)) if n != e => problems.push(format!(
                "{shown} is personalized to a different ECID than its name"
            )),
            _ => {}
        }
    }
    if !have_global {
        problems.push(format!("{global} (the global ticket) is missing"));
    }
    problems
}

/// The ticket the stub's group boots. Preboot's `boot/active` names the
/// `nsih` (the SHA-384 of one ticket in the Restore bundle), and the policy
/// must carry that same `nsih`, or iBoot finds no `boot/<nsih>` to load. A
/// stub made by `create` boots the global `apticket.<class>.im4m`. A stub made
/// by macOS (the installer's) boots the ECID-personalized
/// `apticket.<class>.<ECID>.im4m` beside it. Without `boot/active` (an
/// unpersonalized stub) the global ticket is used, as before.
fn booted_ticket(stub: &Stub, inst: &Installed) -> Result<Vec<u8>> {
    let Some(active) = boot::active(stub, Role::Preboot)? else {
        return Ok(inst.ticket.clone());
    };
    let vgid = stub.vgid_text();
    let dir_rel = format!("{vgid}/{}", inst.bundle);
    let global = format!("apticket.{}.im4m", inst.release.device_class);
    let mut tickets = vec![(global.clone(), inst.ticket.clone())];
    tickets.extend(
        restore_tickets(stub, inst)?
            .into_iter()
            .filter(|(name, _)| !name.eq_ignore_ascii_case(&global)),
    );
    match pick_ticket(&active, tickets) {
        Ok(t) => Ok(t),
        Err(names) => refuse!(
            "Preboot/{vgid}/boot/active names {} but no ticket in {dir_rel} has that SHA-384 \
             (tried {}); the policy would point at a boot/ directory that does not exist",
            short(&active),
            names.join(", ")
        ),
    }
}

fn is_ticket_name(name: &str) -> bool {
    let n = name.to_ascii_lowercase();
    n.starts_with("apticket.") && n.ends_with(".im4m")
}

/// The ticket whose SHA-384 is `active`, or the names that were tried.
fn pick_ticket(
    active: &str,
    tickets: Vec<(String, Vec<u8>)>,
) -> std::result::Result<Vec<u8>, Vec<String>> {
    let mut names = Vec::new();
    for (name, t) in tickets {
        if hex_upper(&sha384(&t)).eq_ignore_ascii_case(active) {
            return Ok(t);
        }
        names.push(name);
    }
    Err(names)
}

pub(crate) fn installed(stub: &Stub) -> Result<Installed> {
    let (bundle, release) = installed_bundle(stub)?;
    let ticket = stub.read(
        Role::Preboot,
        &format!(
            "{}/{bundle}/apticket.{}.im4m",
            stub.vgid_text(),
            release.device_class
        ),
        1 << 20,
    )?;
    Ok(Installed {
        bundle,
        release,
        ticket,
    })
}

/// The installed Restore bundle's spelling in Preboot and its release.
pub(crate) fn installed_bundle(stub: &Stub) -> Result<(String, Release)> {
    let vol = stub.volume(Role::Preboot)?;
    let vgid = stub.vgid_text();
    let configured = configured_restore_path(stub)?;
    let (parent_rel, leaf) = match configured.rsplit_once('/') {
        Some((p, l)) => (format!("{vgid}/{p}"), l),
        None => (vgid.clone(), configured.as_str()),
    };
    let Some(dir) = crate::stub::find(&vol, &parent_rel)? else {
        refuse!("Preboot has no {parent_rel}");
    };
    let bundles: Vec<String> = crate::stub::list(&vol, &dir)?
        .into_iter()
        .filter(|(name, n)| n.is_dir() && name.eq_ignore_ascii_case(leaf))
        .map(|(name, _)| match configured.rsplit_once('/') {
            Some((p, _)) => format!("{p}/{name}"),
            None => name,
        })
        .collect();
    let [bundle] = bundles.as_slice() else {
        refuse!("Preboot/{vgid} has no Restore bundle at {configured}");
    };
    let manifest = plist::parse(&stub.read(
        Role::Preboot,
        &format!("{vgid}/{bundle}/BuildManifest.plist"),
        16 << 20,
    )?)?;
    let identities = manifest
        .get("BuildIdentities")
        .and_then(Value::as_array)
        .unwrap_or_default();
    let [identity] = identities else {
        refuse!(
            "the installed BuildManifest.plist has {} identities, not one",
            identities.len()
        );
    };
    let Some(release) = identity_release(&manifest, identity) else {
        refuse!("the installed BuildManifest.plist lacks version or board fields");
    };
    Ok((bundle.clone(), release))
}

/// One file of the new bundle, relative to it.
pub(crate) enum Item {
    Dir(String),
    File(String, Vec<u8>),
    Link(String, String),
}

/// Everything the restore image provides, checked.
pub(crate) struct Plan {
    pub release: Release,
    pub identity: Value,
    pub bootcaches: Vec<u8>,
    /// Validated relative Restore bundle path from `bootcaches.plist`
    /// `bless2.RestoreBundlePath` (default `"Restore"`).
    pub restore_path: String,
    pub ticket: Vec<u8>,
    pub nsih: String,
    pub bundle: Vec<Item>,
    pub system: Vec<(&'static str, Vec<u8>)>,
    /// A BaseSystem to install when the release changes or when creating a new
    /// stub: where it comes from and how long it is.
    pub basesystem: Option<(BaseSystem, u64)>,
}

pub(crate) enum BaseSystem {
    Member(Entry),
    File(PathBuf),
}

pub(crate) fn parse_version_parts(v: &str) -> Option<Vec<u32>> {
    let trimmed = v.trim();
    if trimmed.is_empty() {
        return None;
    }
    let mut parts = Vec::new();
    for seg in trimmed.split('.') {
        if seg.is_empty() || !seg.bytes().all(|b| b.is_ascii_digit()) {
            return None;
        }
        parts.push(seg.parse::<u32>().ok()?);
    }
    Some(parts)
}

pub(crate) fn validate_version(v: &str) -> Result<String> {
    if parse_version_parts(v).is_none() {
        refuse!("invalid --system-firmware version {v:?} (expected dot-separated numbers, e.g. 27.2)");
    }
    Ok(v.trim().to_string())
}

fn version_slices_gt(a: &[u32], b: &[u32]) -> bool {
    let n = a.len().max(b.len());
    for i in 0..n {
        let av = a.get(i).copied().unwrap_or(0);
        let bv = b.get(i).copied().unwrap_or(0);
        if av != bv {
            return av > bv;
        }
    }
    false
}

pub(crate) fn version_parts_or_zero(v: &str) -> Vec<u32> {
    parse_version_parts(v)
        .unwrap_or_else(|| v.split('.').map(|p| p.parse().unwrap_or(0)).collect())
}

pub(crate) fn version_gt(target: &str, current: &str) -> bool {
    let a = version_parts_or_zero(target);
    let b = version_parts_or_zero(current);
    version_slices_gt(&a, &b)
}

pub(crate) fn version_gt_prefix(target: &str, current: &str) -> bool {
    let a = version_parts_or_zero(target);
    let b = version_parts_or_zero(current);
    let n = a.len().min(b.len());
    for i in 0..n {
        if a[i] != b[i] {
            return a[i] > b[i];
        }
    }
    false
}

/// Parse an iBoot/mBoot version string such as `"mBoot-20457.41.3"` or
/// `"iBoot-10151.140.19"` into its numeric components without hard-coding
/// release names.
pub(crate) fn parse_iboot_version(s: &str) -> Option<Vec<u32>> {
    let (prefix, ver) = s.trim().split_once('-')?;
    if prefix.is_empty() || !prefix.bytes().all(|b| b.is_ascii_alphabetic()) {
        return None;
    }
    parse_version_parts(ver)
}

fn read_chosen_string(prop: &str) -> Option<String> {
    std::fs::read(format!("/proc/device-tree/chosen/{prop}"))
        .ok()
        .map(|b| {
            String::from_utf8_lossy(&b)
                .trim_end_matches('\0')
                .trim()
                .to_string()
        })
        .filter(|s| !s.is_empty())
}

/// Read the system firmware version strictly from `isc` (`SFR/current/SystemVersion.plist`).
pub(crate) fn system_firmware_from_isc_only(isc: &Path) -> Result<Option<String>> {
    let dev = crate::stub::open_device(isc, false)?;
    let cx = std::sync::Arc::new(apfuse_fs::Container::open(dev)?);
    for (_, oid) in cx.volume_slots() {
        let Ok(vol) = apfuse_fs::Volume::open(&cx, oid) else {
            continue;
        };
        if let Some(n) = crate::stub::find(&vol, "SFR/current/SystemVersion.plist")? {
            let v = plist::parse(&crate::stub::read(&vol, &n, 1 << 20)?)?;
            return Ok(v.string_at(&["ProductVersion"]).map(str::to_string));
        }
    }
    Ok(None)
}

/// Read the system firmware version from `/proc/device-tree/chosen/asahi,system-fw-version`.
pub(crate) fn system_firmware_from_chosen() -> Option<String> {
    read_chosen_string("asahi,system-fw-version")
}

/// Read the Stage 1 system iBoot version from `/proc/device-tree/chosen/asahi,iboot1-version`.
pub(crate) fn system_iboot_from_chosen() -> Option<String> {
    read_chosen_string("asahi,iboot1-version")
}

/// Read the system firmware version from `isc` (an iSCPreboot partition or
/// image, opened read only), or from `/proc/device-tree/chosen` on Apple
/// Silicon Linux.
pub(crate) fn system_firmware_from_isc(isc: Option<&Path>) -> Result<Option<String>> {
    if let Some(isc) = isc
        && let Some(v) = system_firmware_from_isc_only(isc)?
    {
        return Ok(Some(v));
    }
    Ok(system_firmware_from_chosen())
}

/// The system firmware version (what macOS last installed), from iSCPreboot
/// or from the running system.
fn system_firmware(s: &Session) -> Result<Option<String>> {
    system_firmware_from_isc(s.isc.as_deref())
}

/// Options governing firmware gates when planning an IPSW Restore bundle.
pub(crate) struct PlanPolicy<'a> {
    pub installed: Option<&'a Release>,
    pub system_firmware: Option<&'a str>,
    pub system_iboot: Option<&'a str>,
    pub require_system_firmware: bool,
    pub check_kernel_os_firmware: bool,
    pub strict_gates: bool,
    pub skip_basesystem: bool,
}

fn parse_manifest_hex_u64(raw: &str, label: &str) -> Result<u64> {
    let trimmed = raw.trim();
    let hex = trimmed
        .strip_prefix("0x")
        .or_else(|| trimmed.strip_prefix("0X"))
        .unwrap_or(trimmed);
    u64::from_str_radix(hex, 16)
        .map_err(|_| crate::Error::Refused(format!("invalid {label} {raw:?}")))
}

fn verify_ticket_board_chip(
    signed: &Manifest,
    ticket_name: &str,
    board: &str,
    chip: &str,
) -> Result<()> {
    let want_board = parse_manifest_hex_u64(board, "ApBoardID")?;
    let want_chip = parse_manifest_hex_u64(chip, "ApChipID")?;
    let prop = |k: &str| signed.property(k).and_then(|v| v.int());
    if prop("BORD") != Some(want_board) || prop("CHIP") != Some(want_chip) {
        refuse!("{ticket_name} is not for board {board} chip {chip}");
    }
    Ok(())
}

/// Read, select and cryptographically verify a Restore bundle (and optional
/// BaseSystem) from `location` for `target`.
pub(crate) fn plan_ipsw(
    location: &str,
    target: &Target,
    basesystem_override: Option<&Path>,
    policy: &PlanPolicy<'_>,
) -> Result<Plan> {
    println!("Reading {location}");
    let zip = Archive::open(source::open(location)?)?;
    let member = |name: &str| -> Result<Vec<u8>> {
        match zip.entry(name) {
            Some(e) => zip.read(e),
            None => refuse!("the restore image has no {name}"),
        }
    };
    if zip.entry("AssetData/boot/BuildManifest.plist").is_some() {
        refuse!("this is an OTA update archive; use a full IPSW");
    }
    let mut manifest = plist::parse(&member("BuildManifest.plist")?)?;
    let identities = manifest
        .get("BuildIdentities")
        .and_then(Value::as_array)
        .unwrap_or_default();
    let hex_eq = |manifest_val: &str, filter: &str| -> bool {
        if manifest_val.eq_ignore_ascii_case(filter) {
            return true;
        }
        matches!(
            (
                crate::tss::parse_u64(manifest_val, "manifest id"),
                crate::tss::parse_u64(filter, "filter id")
            ),
            (Ok(a), Ok(b)) if a == b
        )
    };
    let matches: Vec<&Value> = identities
        .iter()
        .filter(|i| {
            i.string_at(&["Info", "DeviceClass"])
                .is_some_and(|c| c.eq_ignore_ascii_case(&target.device_class))
                && target.board.as_deref().is_none_or(|b| {
                    i.string_at(&["ApBoardID"])
                        .is_some_and(|v| hex_eq(v, b))
                })
                && target.chip.as_deref().is_none_or(|c| {
                    i.string_at(&["ApChipID"])
                        .is_some_and(|v| hex_eq(v, c))
                })
                && i.string_at(&["Info", "RestoreBehavior"]) == Some("Erase")
                && i.string_at(&["Info", "Variant"]) == Some("macOS Customer")
        })
        .collect();
    let identity = match matches.as_slice() {
        [one] => (*one).clone(),
        [] => refuse!(
            "the restore image has no \"macOS Customer\" erase identity for {}",
            target.device_class
        ),
        many => {
            let choices: Vec<String> = many
                .iter()
                .map(|i| {
                    format!(
                        "board={} chip={}",
                        i.string_at(&["ApBoardID"]).unwrap_or("?"),
                        i.string_at(&["ApChipID"]).unwrap_or("?")
                    )
                })
                .collect();
            refuse!(
                "multiple \"macOS Customer\" erase identities match {} ({}); pass --board-id and --chip-id",
                target.device_class,
                choices.join(", ")
            )
        }
    };
    let Some(release) = identity_release(&manifest, &identity) else {
        refuse!("the restore image's manifest lacks version fields");
    };
    match policy.installed {
        Some(old) => println!(
            "  macOS {} ({}) for {} board {} chip {}; installed: {} ({})",
            release.version,
            release.build,
            release.device_class,
            release.board,
            release.chip,
            old.version,
            old.build
        ),
        None => println!(
            "  macOS {} ({}) for {} board {} chip {}",
            release.version, release.build, release.device_class, release.board, release.chip
        ),
    }

    // Gates. Firmware newer than what is installed in the Mac's system firmware
    // cannot boot; firmware the kernel's drivers do not speak leaves Linux
    // without them.
    match policy.system_firmware {
        Some(sfr) if version_gt(&release.version, sfr) => {
            refuse!(
                "{} is newer than the system firmware {sfr}; update the Mac's system firmware first (either update macOS, or perform a non-erase DFU revive with `idevicerestore` in update mode from another machine if macOS is not installed)",
                release.version
            )
        }
        Some(sfr) => println!("  system firmware {sfr}: not older than the target"),
        None if policy.require_system_firmware && policy.strict_gates => {
            refuse!(
                "cannot determine the target Mac's system firmware version; pass --isc <iSCPreboot partition> on the target Mac, or --system-firmware <version> for an offline build"
            )
        }
        None => println!("  system firmware version unknown (pass --isc or --system-firmware)"),
    }
    if policy.check_kernel_os_firmware && !KERNEL_OS_FIRMWARE.contains(&release.version.as_str()) {
        let msg = format!(
            "the kernel's GPU driver supports OS firmware {}, not {}",
            KERNEL_OS_FIRMWARE.join(", "),
            release.version
        );
        if policy.strict_gates {
            refuse!("{msg}");
        }
        println!("  {msg}: --stage would refuse");
    }

    // The ticket: the release's global one for this board, which signs every
    // member and binds to no particular Mac.
    let variant = "macOS Customer";
    let ticket_name = format!("apticket.{}.im4m", release.device_class);
    let ticket = member(&format!(
        "Firmware/Manifests/restore/{variant}/{ticket_name}"
    ))?;
    let signed = Manifest::parse(&ticket)?;
    verify_ticket_board_chip(&signed, &ticket_name, &release.board, &release.chip)?;
    if signed.property("ECID").is_some() {
        refuse!("{ticket_name} is personalized to one Mac; a stub needs the global ticket");
    }
    let nsih = hex_upper(&sha384(&ticket));

    let bootcaches = member(BOOTCACHES)?;
    let restore_path = parse_restore_bundle_path(&bootcaches)?;
    let bootcaches_doc = plist::parse(&bootcaches)?;
    let boot_objects = bootcaches_doc
        .get("bless2")
        .and_then(|b| b.get("BootObjects"))
        .and_then(Value::as_dict);

    let mut bundle = Vec::new();
    let mut paths = std::collections::BTreeSet::new();
    let Some(members) = identity.get("Manifest").and_then(Value::as_dict) else {
        refuse!("the identity has no Manifest");
    };
    let mut checked = 0usize;
    let mut unstitched = 0usize;
    let mut target_iboot: Option<String> = None;
    // A file that a `ManifestRule = 0` BootObject copies raw may also be named
    // by identity members that are not BootObjects (T6050's `Wireless1,*`
    // keys all name the one `ftab.bin` that `Wireless1,RTKitOS` declares).
    // Those members share the BootObject's rule: the file is copied once, raw.
    let rule0_paths: std::collections::BTreeSet<&str> = members
        .iter()
        .filter(|(k, _)| {
            boot_objects
                .and_then(|bo| bo.iter().find(|(bk, _)| bk == k).map(|(_, v)| v))
                .and_then(|spec| spec.get("ManifestRule").and_then(Value::as_int))
                == Some(0)
        })
        .filter_map(|(_, e)| e.string_at(&["Info", "Path"]))
        .collect();
    for (key, entry) in members {
        if NOT_COPIED.contains(&key.as_str()) || key.starts_with("Cryptex") {
            continue;
        }
        let Some(path) = entry.string_at(&["Info", "Path"]) else {
            refuse!("member {key} has no path");
        };
        let manifest_rule = boot_objects
            .and_then(|bo| bo.iter().find(|(k, _)| k == key).map(|(_, v)| v))
            .map(|spec| {
                spec.get("ManifestRule")
                    .and_then(Value::as_int)
                    .unwrap_or(1)
            })
            .or_else(|| rule0_paths.contains(path).then_some(0));
        if let Some(other) = manifest_rule
            && other != 0
            && other != 1
        {
            refuse!("unsupported bootcaches.plist ManifestRule {other} for {key}");
        }
        let bytes = member(path)?;
        if manifest_rule == Some(0) {
            // Unstitched BootObjects (such as Ap,ExclaveOS `.dmg.aea` or raw
            // `ftab.bin` payloads) are declared `ManifestRule = 0` in
            // `bootcaches.plist` and copied without IM4P stitching. If one
            // happens to be an IM4P signed by the ticket, still verify it.
            if let Ok(im4p) = Im4p::parse(&bytes) {
                let tag: [u8; 4] = match entry.string_at(&["Info", "Img4PayloadType"]) {
                    Some(t) => t
                        .as_bytes()
                        .try_into()
                        .map_err(|_| crate::Error::Refused(format!("{key}: bad payload type {t}")))?,
                    None => im4p.kind,
                };
                let tag_text = String::from_utf8_lossy(&tag);
                if let Some(expected) = signed.digest(&tag_text) {
                    let digest = im4p.digest_as(tag);
                    if expected != &digest[..] {
                        refuse!("{path}: the ticket does not sign it as {tag_text}");
                    }
                    if let Some(listed) = entry.get("Digest").and_then(Value::as_data)
                        && listed != digest
                    {
                        refuse!("{path}: the manifest's digest for {key} differs from the ticket's");
                    }
                }
            }
            unstitched += 1;
            if paths.insert(path.to_string()) {
                bundle.push(Item::File(path.to_string(), bytes));
            }
            continue;
        }
        let im4p = Im4p::parse(&bytes)
            .map_err(|_| crate::Error::Refused(format!("{path} is not an Image4 payload")))?;
        if (key == "iBoot" || im4p.kind == *b"ibot")
            && target_iboot.is_none()
            && let Ok(desc) = core::str::from_utf8(im4p.description)
            && !desc.is_empty()
        {
            target_iboot = Some(desc.to_string());
        }
        let tag: [u8; 4] = match entry.string_at(&["Info", "Img4PayloadType"]) {
            Some(t) => t
                .as_bytes()
                .try_into()
                .map_err(|_| crate::Error::Refused(format!("{key}: bad payload type {t}")))?,
            None => im4p.kind,
        };
        let digest = im4p.digest_as(tag);
        let tag_text = String::from_utf8_lossy(&tag);
        if signed.digest(&tag_text) != Some(&digest[..]) {
            refuse!("{path}: the ticket does not sign it as {tag_text}");
        }
        if let Some(listed) = entry.get("Digest").and_then(Value::as_data)
            && listed != digest
        {
            refuse!("{path}: the manifest's digest for {key} differs from the ticket's");
        }
        checked += 1;
        if paths.insert(path.to_string()) {
            bundle.push(Item::File(path.to_string(), bytes));
        }
    }
    if let (Some(sys_iboot), Some(tgt_iboot)) = (policy.system_iboot, target_iboot.as_deref())
        && let (Some(sys_key), Some(tgt_key)) = (
            parse_iboot_version(sys_iboot),
            parse_iboot_version(tgt_iboot),
        )
    {
        if version_slices_gt(&tgt_key, &sys_key) {
            refuse!(
                "target iBoot ({tgt_iboot}) is newer than system iBoot1 ({sys_iboot}); update the Mac's system firmware first (either update macOS, or perform a non-erase DFU revive with `idevicerestore` in update mode from another machine if macOS is not installed)"
            );
        }
        println!("  system iBoot1 {sys_iboot}: not older than target {tgt_iboot}");
    }
    if unstitched > 0 {
        println!(
            "  {checked} IM4P members signed by {ticket_name} (+ {unstitched} unstitched); new nsih {}",
            short(&nsih)
        );
    } else {
        println!(
            "  {checked} members signed by {ticket_name}; new nsih {}",
            short(&nsih)
        );
    }

    // The installer keeps only this identity in the bundle's manifest.
    if let Some(Value::Array(ids)) = manifest.get_mut("BuildIdentities") {
        *ids = vec![identity.clone()];
    }
    bundle.push(Item::File(
        "BuildManifest.plist".into(),
        plist::to_xml(&manifest),
    ));
    for name in ["SystemVersion.plist", "RestoreVersion.plist"] {
        bundle.push(Item::File(name.into(), member(name)?));
    }
    bundle.push(Item::File(BOOTCACHES.into(), bootcaches.clone()));
    let boot_root = "BootabilityBundle/Restore/Bootability/";
    for e in zip.under(boot_root) {
        let rel = format!("Bootability/{}", &e.name[boot_root.len()..]);
        let rel = rel.trim_end_matches('/').to_string();
        if e.is_dir() {
            bundle.push(Item::Dir(rel));
        } else if e.is_symlink() {
            let target = String::from_utf8(zip.read(e)?)
                .map_err(|_| crate::Error::Zip("link target not UTF-8"))?;
            bundle.push(Item::Link(rel, target));
        } else {
            bundle.push(Item::File(rel, zip.read(e)?));
        }
    }
    bundle.push(Item::File(
        "Bootability/Bootability.trustcache".into(),
        member("BootabilityBundle/Restore/Firmware/Bootability.dmg.trustcache")?,
    ));
    let tickets = format!("Firmware/Manifests/restore/{variant}/");
    for e in zip.under(&tickets) {
        let rel = &e.name[tickets.len()..];
        if !e.is_dir() && !rel.contains('/') {
            bundle.push(Item::File(rel.to_string(), zip.read(e)?));
        }
    }

    let mut version = plist::parse(&member("SystemVersion.plist")?)?;
    if let Some(Value::String(v)) = version.get_mut("ProductUserVisibleVersion") {
        v.push_str(" (stub)");
    }
    let system = vec![
        (SV, plist::to_xml(&version)),
        (PLATFORM, member("PlatformSupport.plist")?),
        (BOOTCACHES, bootcaches.clone()),
    ];

    let same_build = policy
        .installed
        .is_some_and(|old| release.build == old.build);
    let basesystem = if same_build || policy.skip_basesystem {
        if same_build {
            println!("  same build as installed: the paired BaseSystem stays");
        }
        None
    } else {
        Some(match basesystem_override {
            Some(file) => {
                let len = std::fs::metadata(file)?.len();
                check_udif(&read_tail(file)?)?;
                (BaseSystem::File(file.to_path_buf()), len)
            }
            None => {
                let Some(path) = identity.string_at(&["Manifest", "BaseSystem", "Info", "Path"])
                else {
                    refuse!("the identity names no BaseSystem");
                };
                if path.ends_with(".aea") {
                    refuse!(
                        "the BaseSystem {path} is encrypted (AEA); pass a decrypted one with --basesystem"
                    );
                }
                let Some(e) = zip.entry(path) else {
                    refuse!("the restore image has no {path}");
                };
                check_udif(&zip.tail(e, 512)?)?;
                (BaseSystem::Member(e.clone()), e.size)
            }
        })
    };
    Ok(Plan {
        release,
        identity,
        bootcaches,
        restore_path,
        ticket,
        nsih,
        bundle,
        system,
        basesystem,
    })
}

fn plan(s: &Session, current: &Installed, args: &Args) -> Result<Plan> {
    let Some(location) = &args.ipsw else {
        refuse!("name the restore image with --ipsw <file or https URL>");
    };
    let sfr = system_firmware(s)?;
    let sys_iboot = if s.isc.is_none() {
        system_iboot_from_chosen()
    } else {
        None
    };
    let target = Target {
        device_class: current.release.device_class.clone(),
        board: Some(current.release.board.clone()),
        chip: Some(current.release.chip.clone()),
    };
    plan_ipsw(
        location,
        &target,
        args.basesystem.as_deref(),
        &PlanPolicy {
            installed: Some(&current.release),
            system_firmware: sfr.as_deref(),
            system_iboot: sys_iboot.as_deref(),
            require_system_firmware: true,
            check_kernel_os_firmware: true,
            strict_gates: args.mode == Mode::Stage,
            skip_basesystem: false,
        },
    )
}

/// Build the Preboot operations that materialize `bundle` under `base_dir`.
pub(crate) fn bundle_ops(base_dir: &str, bundle: &[Item]) -> Vec<Op> {
    let mut ops = vec![Op::Mkdir {
        path: base_dir.to_string(),
    }];
    let mut dirs = std::collections::BTreeSet::new();
    let mut parent_dirs = |rel: &str, ops: &mut Vec<Op>| {
        let mut at = 0;
        while let Some(i) = rel[at..].find('/') {
            let dir = &rel[..at + i];
            if dirs.insert(dir.to_lowercase()) {
                ops.push(Op::Mkdir {
                    path: format!("{base_dir}/{dir}"),
                });
            }
            at += i + 1;
        }
    };
    let mut items: Vec<&Item> = bundle.iter().collect();
    items.sort_by_key(|i| match i {
        Item::Dir(p) | Item::File(p, _) | Item::Link(p, _) => p.to_lowercase(),
    });
    for item in items {
        match item {
            Item::Dir(rel) => {
                parent_dirs(&format!("{rel}/"), &mut ops);
            }
            Item::File(rel, bytes) => {
                parent_dirs(rel, &mut ops);
                ops.push(Op::Write {
                    path: format!("{base_dir}/{rel}"),
                    content: Content::Bytes(bytes.clone()),
                    mode: 0o644,
                });
            }
            Item::Link(rel, target) => {
                parent_dirs(rel, &mut ops);
                ops.push(Op::Symlink {
                    path: format!("{base_dir}/{rel}"),
                    target: target.clone(),
                });
            }
        }
    }
    ops
}

pub(crate) fn read_tail(file: &std::path::Path) -> std::io::Result<Vec<u8>> {
    use std::os::unix::fs::FileExt;
    let f = std::fs::File::open(file)?;
    let len = f.metadata()?.len();
    let n = len.min(512);
    let mut tail = vec![0; n as usize];
    f.read_exact_at(&mut tail, len - n)?;
    Ok(tail)
}

/// A UDIF disk image ends in a 512-byte `koly` trailer.
pub(crate) fn check_udif(tail: &[u8]) -> Result<()> {
    if tail.len() < 512 || !tail.starts_with(b"koly") {
        refuse!("the BaseSystem is not a UDIF disk image (no koly trailer)");
    }
    Ok(())
}

/// Bytes the plan adds to the container, rounded to blocks.
pub(crate) fn needed(plan: &Plan, block: u64) -> u64 {
    let blocks = |n: u64| n.div_ceil(block) * block + block;
    let bundle: u64 = plan
        .bundle
        .iter()
        .map(|i| match i {
            Item::File(_, b) => blocks(b.len() as u64),
            Item::Dir(_) | Item::Link(..) => block,
        })
        .sum();
    let system: u64 = plan
        .system
        .iter()
        .map(|(_, b)| blocks(b.len() as u64))
        .sum();
    bundle + system + plan.basesystem.as_ref().map_or(0, |(_, len)| blocks(*len))
}

pub fn run(s: &mut Session, args: &Args) -> Result<()> {
    match args.mode {
        Mode::Finalize => finalize(s),
        Mode::DryRun | Mode::Stage => stage(s, args),
    }
}

fn stage(s: &mut Session, args: &Args) -> Result<()> {
    let sys = SystemState::read(&s.stub)?;
    let current = installed(&s.stub)?;
    let vgid = s.stub.vgid_text();
    let bundle = format!("{vgid}/{}", current.bundle);
    let old = current.release.build.clone();
    // A dry run must describe operations applicable to this image, including
    // the same marker and journal preconditions as staging.
    {
        s.check_open_update()?;
        if sys.markers() != Markers::Installed {
            refuse!(
                "stage firmware on an installed stub; this one is {:?}",
                sys.markers()
            );
        }
        sys.check_app(&s.stub)?;
        if sys.boot_bin_next.is_some() || sys.step2_next.is_some() {
            refuse!(
                "Stage 1 files are already staged; finish or roll back that update first; \
                 update-firmware preserves the current Stage 1"
            );
        }
        if !sys.staged.is_empty() {
            refuse!("version metadata is already staged; run `rollback` first");
        }
        let dmg = format!("{vgid}/{BASESYSTEM}");
        let mut taken = vec![
            (Role::Preboot, format!("{bundle}{NEXT}")),
            (Role::Preboot, format!("{bundle}.prev-{old}")),
            (Role::Recovery, format!("{dmg}{NEXT}")),
            (Role::Recovery, format!("{dmg}.prev-{old}")),
        ];
        taken.extend([SV, PLATFORM, BOOTCACHES].map(|f| (Role::System, format!("{f}.prev-{old}"))));
        for (role, path) in taken {
            if s.stub.find(role, &path)?.is_some() {
                refuse!(
                    "{}:/{path} exists from an earlier update; run `rollback` or `--finalize`",
                    role.name()
                );
            }
        }
    }
    println!("{}", recipe_report(&s.stub, &sys)?);
    let plan = plan(s, &current, args)?;
    if !plan.restore_path.eq_ignore_ascii_case(&current.bundle) {
        refuse!(
            "incoming IPSW changes bless2.RestoreBundlePath from {:?} to {:?}; \
             in-place update-firmware does not migrate Restore bundle layout",
            current.bundle,
            plan.restore_path
        );
    }

    let free = s.stub.free_bytes()?;
    let need = needed(&plan, s.stub.cx.block_size() as u64);
    println!(
        "  space: {} MB needed, {} MB free, {} MB must remain",
        need >> 20,
        free >> 20,
        HEADROOM >> 20
    );
    if args.mode == Mode::DryRun {
        println!("dry run: nothing written. --stage plans and, with --commit, writes:");
    }
    if free < need + HEADROOM {
        if args.mode == Mode::Stage {
            refuse!("not enough free space in the stub container");
        }
        println!("  not enough free space: --stage would refuse");
    }

    // Write everything new beside what it replaces, then swap it in.
    let next = format!("{bundle}{NEXT}");
    let c = bundle_ops(&next, &plan.bundle);
    let e: Vec<Op> = plan
        .system
        .iter()
        .map(|(path, bytes)| Op::Write {
            path: format!("{path}{NEXT}"),
            content: Content::Bytes(bytes.clone()),
            mode: 0o644,
        })
        .collect();
    let d = vec![
        Op::Rename {
            from: bundle.clone(),
            to: format!("{bundle}.prev-{old}"),
        },
        Op::Rename {
            from: next,
            to: bundle.clone(),
        },
    ];
    let dmg = format!("{vgid}/{BASESYSTEM}");
    let recovery = plan.basesystem.as_ref().map(|(source, len)| {
        let fill = basesystem_fill(source, args.ipsw.clone().unwrap_or_default());
        (
            vec![Op::Write {
                path: format!("{dmg}{NEXT}"),
                content: Content::Stream { len: *len, fill },
                mode: 0o644,
            }],
            vec![
                Op::Rename {
                    from: dmg.clone(),
                    to: format!("{dmg}.prev-{old}"),
                },
                Op::Rename {
                    from: format!("{dmg}{NEXT}"),
                    to: dmg.clone(),
                },
            ],
        )
    });
    let b = stage1::arm_ops(&sys, &[SV, PLATFORM, BOOTCACHES], (false, false))?;

    if args.mode == Mode::DryRun {
        crate::edit::print_plan(Role::Preboot, "write the new Restore bundle", &c);
        if let Some((r1, _)) = &recovery {
            crate::edit::print_plan(Role::Recovery, "write the new BaseSystem", r1);
        }
        crate::edit::print_plan(Role::System, "write the new version metadata", &e);
        crate::edit::print_plan(Role::Preboot, "swap the Restore bundle", &d);
        if let Some((_, r2)) = &recovery {
            crate::edit::print_plan(Role::Recovery, "swap the BaseSystem", r2);
        }
        crate::edit::print_plan(Role::System, "arm-finish", &b);
        println!("{}", FIRMWARE_HANDOFF);
        return Ok(());
    }
    s.step(Role::Preboot, "firmware-bundle", c)?;
    let recovery = match recovery {
        Some((r1, r2)) => {
            s.step(Role::Recovery, "firmware-basesystem", r1)?;
            Some(r2)
        }
        None => None,
    };
    s.step(Role::System, "firmware-metadata", e)?;
    s.step(Role::Preboot, "firmware-swap", d)?;
    if let Some(r2) = recovery {
        s.step(Role::Recovery, "basesystem-swap", r2)?;
    }
    s.step(Role::System, "arm-finish", b)?;
    if !s.commit {
        return Ok(());
    }
    check_bundle(&s.stub, &bundle, &plan)?;
    println!(
        "Staged macOS {} ({}); new nsih {}.",
        plan.release.version, plan.release.build, plan.nsih
    );
    println!("{}", FIRMWARE_HANDOFF);
    Ok(())
}

// No default-disk change is authorized by staging. Selecting the paired 1TR
// and executing the enrol runner belong to the installer; never prescribe an
// unconditional --setBoot here.
const FIRMWARE_HANDOFF: &str = "\nRemaining steps (not performed by update-firmware):
  Personalize the new firmware, then enter the stub's paired 1TR. Startup Options
  ('Options') opens the paired 1TR of the DEFAULT startup volume only; a one-shot
  (bless --nextonly) or a picker selection of a non-default stub opens the default
  group's recovery, which reports this stub as Not Paired (J616s, 2026-12-07).
  If this stub is the default, hold power and choose Options. If it is not, the
  owner-run enrol runner makes it the temporary default (fallback armed: the old
  default stays bootable), the owner holds power and chooses Options, and the
  runner restores the previous default on success or failure.
  Refresh owner files from the current macOS Preboot with owner-sync before enrolment.
  In the stub's 1TR, run bputil -nc and kmutil together, with no reboot between them.
  Verify the existing on-disk Stage 1 supports the target; preserve its padding.
  Do not download repeated copies to the recoveryOS RAM disk.
  After booting Linux, run update-firmware --finalize to verify before cleanup.
  Linux-only firmware personalization is not implemented by this update command.";

/// A non-secret audit of the seven upgrade invariants. Presence of an owner
/// file is deliberately not a claim that it still names the current owner.
pub(crate) fn recipe_report(stub: &Stub, sys: &SystemState) -> Result<String> {
    let vgid = stub.vgid_text();
    let mut missing = Vec::new();
    for name in [
        "AdminUserRecoveryInfo.plist",
        "AllUsersInfo.plist",
        "CryptoUserInfo.plist",
    ] {
        if !stub
            .find(Role::Preboot, &format!("{vgid}/var/db/{name}"))?
            .is_some_and(|n| n.kind == crate::stub::Kind::File)
        {
            missing.push(name);
        }
    }
    let owners = if missing.is_empty() {
        "present; freshness requires owner-sync against current macOS Preboot".into()
    } else {
        format!(
            "missing {}; run owner-sync before enrolment",
            missing.join(", ")
        )
    };
    let object = match &sys.boot_bin {
        Some(b) => format!(
            "{} bytes, 16 KiB aligned: {}; preserved byte-for-byte (padding and variables included)",
            b.len(),
            b.len().is_multiple_of(crate::m1n1::PAGE)
        ),
        None => "MISSING; provide and verify Stage 1 before enrolment".into(),
    };
    Ok(format!(
        "Upgrade recipe:\n  1. Keep existing group {vgid}, all volume UUIDs and Data encryption; Data is never written.\n  \
         2. Arm awaiting-install: .IAPhysicalMedia present, SystemVersion.plist disabled.\n  \
         3. Paired 1TR via Options on the default volume; a non-default stub becomes the temporary default only through the enrol runner, which restores the previous default.\n  \
         4. Owner files: {owners}; existing var/db is preserved.\n  \
         5. New Restore keeps the GLOBAL ticket; old global/ECID tickets stay in Restore.prev for rollback.\n  \
         6. Stage 1: {object}; step2.sh and ESP/Stage 2 are preserved.\n  \
         7. Address this container/group by UUID; no reboot between bputil and kmutil."
    ))
}

/// The swapped-in bundle holds exactly what was planned.
pub(crate) fn check_bundle(stub: &Stub, bundle: &str, plan: &Plan) -> Result<()> {
    let vol = stub.volume(Role::Preboot)?;
    let Some(root) = crate::stub::find(&vol, bundle)? else {
        refuse!("{bundle} is missing after the swap");
    };
    let found = crate::stub::walk(&vol, &root)?;
    let files = plan
        .bundle
        .iter()
        .filter(|i| matches!(i, Item::File(..)))
        .count();
    let found_files = found
        .iter()
        .filter(|(_, n)| n.kind == crate::stub::Kind::File)
        .count();
    if files != found_files {
        return Err(crate::Error::Verify(format!(
            "{bundle} holds {found_files} files, {files} planned"
        )));
    }
    for item in &plan.bundle {
        if let Item::File(rel, bytes) = item {
            let full = format!("{bundle}/{rel}");
            let Some(n) = crate::stub::find(&vol, &full)? else {
                return Err(crate::Error::Verify(format!(
                    "{} is missing",
                    crate::edit::redact_ecid_in_path(&full)
                )));
            };
            if crate::stub::sha256_of(&vol, &n)? != crate::hash::sha256(bytes) {
                return Err(crate::Error::Verify(format!(
                    "{} differs",
                    crate::edit::redact_ecid_in_path(&full)
                )));
            }
        }
    }
    if stub.read(
        Role::Preboot,
        &format!("{bundle}/apticket.{}.im4m", plan.release.device_class),
        1 << 20,
    )? != plan.ticket
    {
        return Err(crate::Error::Verify(
            "the bundle's ticket is not the planned one".into(),
        ));
    }
    Ok(())
}

pub(crate) fn basesystem_fill(source: &BaseSystem, ipsw: String) -> Fill {
    match source {
        BaseSystem::File(path) => {
            let path = path.clone();
            Box::new(move |sink| {
                use std::io::Read;
                let mut f = std::fs::File::open(&path)?;
                let mut buf = vec![0; 8 << 20];
                loop {
                    let n = f.read(&mut buf)?;
                    if n == 0 {
                        return Ok(());
                    }
                    sink(&buf[..n])?;
                }
            })
        }
        BaseSystem::Member(entry) => {
            let entry = entry.clone();
            Box::new(move |sink| {
                let zip = Archive::open(source::open(&ipsw)?)?;
                zip.copy(&entry, |chunk| sink(chunk))
            })
        }
    }
}

/// After the owner's Finish Installation boot: check that the stub now boots
/// what was staged, then remove what the update set aside.
fn finalize(s: &mut Session) -> Result<()> {
    if s.journal.is_empty() {
        refuse!(
            "no update in progress ({} is empty)",
            s.journal.path().display()
        );
    }
    if s.baseline_unchanged()? {
        refuse!(
            "Finish Installation has not run yet: the stub still boots what it booted before the update"
        );
    }
    let Some(isc) = s.isc.clone() else {
        refuse!("--finalize checks the LocalPolicy: pass --isc <iSCPreboot partition>");
    };
    let sys = SystemState::read(&s.stub)?;
    if sys.markers() != Markers::Installed {
        refuse!(
            "Finish Installation has not completed: the stub is {:?}",
            sys.markers()
        );
    }
    let vgid = s.stub.vgid_text();
    let fail = |what: String| -> Result<()> { refuse!("{what}") };

    let Some(active) = boot::active(&s.stub, Role::Preboot)? else {
        return fail("Preboot has no boot/active".into());
    };
    let Some(enrolled) = boot::enrolled(&s.stub)? else {
        return fail("no Stage 1 is enrolled".into());
    };
    if !enrolled.consistent()? {
        return fail("the enrolled object does not match its own manifest".into());
    }
    match &sys.boot_bin {
        Some(b) if crate::hash::sha256(b) == enrolled.payload_sha256 => {}
        _ => return fail("the enrolled Stage 1 is not boot.bin".into()),
    }
    let policies = boot::policies(&isc, &vgid)?;
    let Some((_, policy)) = &policies.boot else {
        return fail("no LocalPolicy for this volume group".into());
    };
    if boot::policy_hash(policy, "nsih").as_deref() != Some(&active) {
        return fail("the LocalPolicy's nsih is not Preboot's active boot directory".into());
    }
    if boot::policy_hash(policy, "coih").as_deref() != Some(&enrolled.coih) {
        return fail("the LocalPolicy's coih is not the enrolled object".into());
    }
    match &policies.fuos {
        Some((_, m)) if hex_upper(&sha384(m)) == enrolled.coih => {}
        _ => return fail("the policy's fuOS manifest does not hash to its coih".into()),
    }
    println!(
        "LocalPolicy: nsih {} and coih {} match Preboot",
        short(&active),
        short(&enrolled.coih)
    );

    let firmware = s.journal.steps.iter().any(|st| st.name == "firmware-swap");
    if firmware {
        let current = installed(&s.stub)?;
        verify_staged_boot(&s.stub)?;
        if policies
            .recovery
            .as_ref()
            .and_then(|(_, rec)| boot::policy_hash(rec, "nsih"))
            .as_deref()
            != Some(&active)
        {
            return fail("the recovery LocalPolicy does not name the new firmware".into());
        }
        if let Some(chosen) = boot::chosen(&vgid) {
            let os = chosen
                .iter()
                .find(|(k, _)| *k == "os-fw-version")
                .map(|(_, v)| v.as_str());
            if os != Some(current.release.version.as_str()) {
                return fail(format!(
                    "the running system booted OS firmware {os:?}, not {}",
                    current.release.version
                ));
            }
        }
        println!(
            "Firmware: Preboot and Recovery boot macOS {} ({})",
            current.release.version, current.release.build
        );
    }

    // What the update set aside: every `.prev-` name it renamed something to.
    let mut by_role: Vec<(Role, Vec<Op>)> = Vec::new();
    for st in &s.journal.steps {
        for op in &st.ops {
            if let Done::Rename { to, .. } = op
                && to.contains(".prev-")
                && s.stub.find(st.role, to)?.is_some()
            {
                match by_role.iter_mut().find(|(r, _)| *r == st.role) {
                    Some((_, ops)) => ops.push(Op::Remove { path: to.clone() }),
                    None => by_role.push((st.role, vec![Op::Remove { path: to.clone() }])),
                }
            }
        }
    }
    for (role, ops) in by_role {
        s.step(role, "finalize", ops)?;
    }
    if s.commit {
        let kept = s.journal.close()?;
        println!("Update complete; its journal is kept as {}", kept.display());
    }
    Ok(())
}

/// A macOS-personalized bundle keeps the global ticket at its global name;
/// boot/active names the ECID ticket beside it. Check both roles against that
/// selected ticket and its firmware digests against the staged global release,
/// so an old personalized generation cannot satisfy finalization.
pub(crate) fn verify_staged_boot(stub: &Stub) -> Result<()> {
    let current = installed(stub)?;
    let Some(active) = boot::active(stub, Role::Preboot)? else {
        refuse!("Preboot has no boot/active");
    };
    let ticket = booted_ticket(stub, &current)?;
    let global = Manifest::parse(&current.ticket)?;
    let selected = Manifest::parse(&ticket)?;
    verify_ticket_board_chip(
        &selected,
        "active ticket",
        &current.release.board,
        &current.release.chip,
    )?;
    let mut digests = 0;
    for tag in selected.objects.keys() {
        if let Some(digest) = selected.digest(tag) {
            if global.digest(tag) != Some(digest) {
                refuse!("the active ticket's {tag} digest is not the staged release's");
            }
            digests += 1;
        }
    }
    if digests == 0 {
        refuse!("the active ticket signs no firmware objects");
    }
    for role in [Role::Preboot, Role::Recovery] {
        if boot::active(stub, role)?.as_deref() != Some(&active) {
            refuse!("{}'s boot/active does not match Preboot", role.name());
        }
        let check = boot::check_dir(stub, role, &active)?;
        if !check.named_by_ticket || check.ticket != ticket || !check.mismatched.is_empty() {
            refuse!(
                "{} boot directory does not match the staged ticket",
                role.name()
            );
        }
    }
    Ok(())
}

#[cfg(test)]
mod ticket_board_chip_tests {
    use super::*;
    use crate::image4::Value as Im4Value;
    use std::collections::BTreeMap;

    #[test]
    fn pick_ticket_follows_boot_active() {
        let global = b"global ticket".to_vec();
        let ecid = b"ecid ticket".to_vec();
        let both = || {
            vec![
                ("apticket.j616sap.im4m".to_string(), global.clone()),
                ("apticket.j616sap.ABC.im4m".to_string(), ecid.clone()),
            ]
        };
        // Made by aurora-stub: boot/active is the global ticket's hash.
        assert_eq!(pick_ticket(&hex_upper(&sha384(&global)), both()).unwrap(), global);
        // Made by macOS: boot/active is the ECID ticket's hash, in any case.
        let lower = hex_upper(&sha384(&ecid)).to_lowercase();
        assert_eq!(pick_ticket(&lower, both()).unwrap(), ecid);
        // Neither: refused, with the names tried.
        assert_eq!(
            pick_ticket("00", both()).unwrap_err(),
            vec!["apticket.j616sap.im4m", "apticket.j616sap.ABC.im4m"]
        );
    }

    fn ticket(ecid: Option<u64>) -> Vec<u8> {
        use crate::image4::tests::{im4m, int, int_u64};
        let mut manp: Vec<(&[u8; 4], Vec<u8>)> = vec![(b"BORD", int(0x0a)), (b"CHIP", int(0x60))];
        if let Some(e) = ecid {
            manp.push((b"ECID", int_u64(e)));
        }
        im4m(&manp, &[])
    }

    #[test]
    fn ticket_layout_global_at_class_name_ecid_beside_it() {
        let global = ticket(None);
        let personal = ticket(Some(0x1A2B3C));
        let ok = vec![
            ("apticket.j616sap.im4m".to_string(), global.clone()),
            ("apticket.j616sap.1A2B3C.im4m".to_string(), personal.clone()),
        ];
        assert!(ticket_layout_problems("j616sap", &ok).is_empty());
        // Lower-case hex, and a global-only bundle (made by create), are fine too.
        let ok2 = vec![
            ("apticket.j616sap.im4m".to_string(), global.clone()),
            ("apticket.j616sap.1a2b3c.im4m".to_string(), personal.clone()),
        ];
        assert!(ticket_layout_problems("j616sap", &ok2).is_empty());
        assert!(ticket_layout_problems("j616sap", &ok[..1]).is_empty());

        // The J616s 12-07 swap: the personalized ticket at the global name.
        let swapped = vec![
            ("apticket.j616sap.im4m".to_string(), personal.clone()),
            ("apticket.j616sap.1A2B3C.im4m".to_string(), personal.clone()),
        ];
        let p = ticket_layout_problems("j616sap", &swapped);
        assert_eq!(p.len(), 1, "{p:?}");
        assert!(p[0].contains("apticket.j616sap.im4m is personalized"), "{p:?}");
        assert!(!p[0].contains("1A2B3C"), "ECID leaked: {p:?}");

        // A global ticket under an ECID name, the wrong ECID, junk, no global.
        let bad = vec![
            ("apticket.j616sap.1A2B3C.im4m".to_string(), global.clone()),
            ("apticket.j616sap.FFFF.im4m".to_string(), personal.clone()),
            ("apticket.j616sap.ABCD.im4m".to_string(), b"junk".to_vec()),
            // Backups and other names are not judged.
            ("apticket.j616sap.im4m.ca18-orig".to_string(), personal.clone()),
            ("apticket.j616sap.fef5-swap.im4m".to_string(), personal.clone()),
        ];
        let p = ticket_layout_problems("j616sap", &bad);
        assert_eq!(p.len(), 4, "{p:?}");
        assert!(p[0].contains("apticket.j616sap.<redacted>.im4m is a global ticket under an ECID name"));
        assert!(p[1].contains("personalized to a different ECID than its name"));
        assert!(p[2].contains("not an IM4M"));
        assert!(p[3].contains("apticket.j616sap.im4m (the global ticket) is missing"));
        for line in &p {
            for ecid in ["1A2B3C", "FFFF", "ABCD"] {
                assert!(!line.to_uppercase().contains(ecid), "ECID leaked: {line}");
            }
        }
    }

    #[test]
    fn ticket_names() {
        assert!(is_ticket_name("apticket.j616sap.im4m"));
        assert!(is_ticket_name("APTicket.j616sap.1A2B3C.im4m"));
        assert!(!is_ticket_name("BuildManifest.plist"));
        assert!(!is_ticket_name("apticket.der"));
    }

    #[test]
    fn accepts_uppercase_0x_and_rejects_missing_bord_or_chip() {
        let mut props = BTreeMap::new();
        props.insert("BORD".into(), Im4Value::Int(0x0a));
        props.insert("CHIP".into(), Im4Value::Int(0x8112));
        let valid = Manifest {
            properties: props,
            objects: BTreeMap::new(),
        };
        verify_ticket_board_chip(&valid, "apticket.j413ap.im4m", "0X0A", "0X8112").unwrap();

        // Missing BORD/CHIP in manifest must fail even if board/chip strings are malformed or uppercase.
        let empty = Manifest::default();
        assert!(verify_ticket_board_chip(&empty, "apticket.j413ap.im4m", "0X0A", "0X8112").is_err());
        assert!(verify_ticket_board_chip(&empty, "apticket.j413ap.im4m", "not-hex", "0x8112").is_err());
    }

    #[test]
    fn version_gt_prefix_handles_two_component_chosen_versions() {
        assert!(!version_gt_prefix("27.2.1", "27.2"));
        assert!(version_gt_prefix("27.2", "14.8.3"));
        assert!(version_gt_prefix("27.3", "27.2"));
        assert!(version_gt_prefix("27.2.2", "27.2.1"));
    }
}
