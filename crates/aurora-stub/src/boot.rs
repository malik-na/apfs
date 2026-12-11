// SPDX-License-Identifier: MIT OR GPL-2.0-only
//! What the stub boots: the boot directories Apple's tools wrote into Preboot
//! and Recovery, the enrolled Stage 1, and the LocalPolicy in iSCPreboot that
//! names them. All of it is read only; the tool never writes any of it.
//!
//! The chain, as verified on an installed stub: the policy's `nsih` is the
//! SHA-384 of the boot directory's `apticket.der` (a copy of the Restore
//! bundle's global ticket), and the directory is named by that hash; its
//! `coih` is the SHA-384 of the `.fuos.im4m` manifest, which binds the IM4P
//! wrapping `boot.bin`, and kmutil stores that pair as
//! `kernelcache.custom.<coih>` in the boot directory.

use std::path::Path;
use std::sync::Arc;

use apfuse_fs::{Container, Volume};

use crate::error::{Result, refuse};
use crate::hash::{hex, hex_upper, sha256, sha384};
use crate::image4::{Img4, Manifest};
use crate::stub::{self, Kind, Role, Stub};

/// Largest single boot object (the kernelcache is about 26 MB).
pub const OBJECT_LIMIT: u64 = 256 << 20;

const KERNELCACHES: &str = "System/Library/Caches/com.apple.kernelcaches";
const CUSTOM: &str = "kernelcache.custom.";

/// The `boot/active` marker: which boot directory is in use.
pub fn active(stub: &Stub, role: Role) -> Result<Option<String>> {
    let path = format!("{}/boot/active", stub.vgid_text());
    Ok(stub
        .read_optional(role, &path, 4096)?
        .map(|b| String::from_utf8_lossy(&b).trim().to_string()))
}

/// The boot directories present, by name.
pub fn dirs(stub: &Stub, role: Role) -> Result<Vec<String>> {
    let vol = stub.volume(role)?;
    let Some(boot) = stub::find(&vol, &format!("{}/boot", stub.vgid_text()))? else {
        return Ok(Vec::new());
    };
    Ok(stub::list(&vol, &boot)?
        .into_iter()
        .filter(|(_, n)| n.is_dir())
        .map(|(name, _)| name)
        .collect())
}

/// The Stage 1 object kmutil enrolled.
pub struct Enrolled {
    /// The `coih` its file name carries.
    pub coih: String,
    /// The `.fuos.im4m` bundled with it.
    pub manifest: Vec<u8>,
    /// SHA-384 of its IM4P, which the manifest's `fuos` digest must equal.
    pub im4p_sha384: [u8; 48],
    pub description: String,
    pub payload_sha256: [u8; 32],
    pub payload_len: usize,
    pub uncompressed_len: Option<u64>,
}

pub fn has_enrolled(stub: &Stub) -> Result<bool> {
    let Some(active) = active(stub, Role::Preboot)? else {
        return Ok(false);
    };
    let vol = stub.volume(Role::Preboot)?;
    let caches = format!("{}/boot/{active}/{KERNELCACHES}", stub.vgid_text());
    let Some(dir) = stub::find(&vol, &caches)? else {
        return Ok(false);
    };
    Ok(stub::list(&vol, &dir)?
        .iter()
        .any(|(name, n)| name.starts_with(CUSTOM) && n.kind == Kind::File))
}

pub fn enrolled(stub: &Stub) -> Result<Option<Enrolled>> {
    let Some(active) = active(stub, Role::Preboot)? else {
        return Ok(None);
    };
    let vol = stub.volume(Role::Preboot)?;
    let caches = format!("{}/boot/{active}/{KERNELCACHES}", stub.vgid_text());
    let Some(dir) = stub::find(&vol, &caches)? else {
        return Ok(None);
    };
    let customs: Vec<_> = stub::list(&vol, &dir)?
        .into_iter()
        .filter(|(name, n)| name.starts_with(CUSTOM) && n.kind == Kind::File)
        .collect();
    let [(name, node)] = customs.as_slice() else {
        if customs.is_empty() {
            return Ok(None);
        }
        refuse!("{} enrolled objects in {caches}", customs.len());
    };
    let bytes = stub::read(&vol, node, OBJECT_LIMIT)?;
    let img = Img4::parse(&bytes)?;
    if &img.im4p.kind != b"fuos" {
        refuse!("{name} is not a fuOS object");
    }
    Ok(Some(Enrolled {
        coih: name[CUSTOM.len()..].to_string(),
        manifest: img.im4m.to_vec(),
        im4p_sha384: sha384(img.im4p.raw),
        description: String::from_utf8_lossy(img.im4p.description).into_owned(),
        payload_sha256: sha256(img.im4p.payload),
        payload_len: img.im4p.payload.len(),
        uncompressed_len: img.im4p.compression.map(|c| c.uncompressed_size),
    }))
}

/// Raw filename and bytes of the enrolled Stage 1 object (`kernelcache.custom.<coih>`)
/// in Preboot's active boot directory, verified against its embedded manifest.
pub fn enrolled_raw(stub: &Stub) -> Result<Option<(String, Vec<u8>)>> {
    let Some(active) = active(stub, Role::Preboot)? else {
        return Ok(None);
    };
    let vol = stub.volume(Role::Preboot)?;
    let caches = format!("{}/boot/{active}/{KERNELCACHES}", stub.vgid_text());
    let Some(dir) = stub::find(&vol, &caches)? else {
        return Ok(None);
    };
    let customs: Vec<_> = stub::list(&vol, &dir)?
        .into_iter()
        .filter(|(name, n)| name.starts_with(CUSTOM) && n.kind == Kind::File)
        .collect();
    let [(name, node)] = customs.as_slice() else {
        if customs.is_empty() {
            return Ok(None);
        }
        refuse!("{} enrolled objects in {caches}", customs.len());
    };
    let bytes = stub::read(&vol, node, OBJECT_LIMIT)?;
    let img = Img4::parse(&bytes)?;
    if &img.im4p.kind != b"fuos" {
        refuse!("{name} is not a fuOS object");
    }
    let coih = &name[CUSTOM.len()..];
    let manifest = Manifest::parse(img.im4m)?;
    if manifest.digest("fuos") != Some(&sha384(img.im4p.raw)[..])
        || hex_upper(&sha384(img.im4m)) != coih
    {
        refuse!("{name} does not match its own manifest");
    }
    Ok(Some((name.clone(), bytes)))
}

impl Enrolled {
    /// Logical Stage 1 length (uncompressed size when compressed, raw payload length otherwise).
    pub fn effective_payload_len(&self) -> u64 {
        self.uncompressed_len
            .filter(|&n| n > 0)
            .unwrap_or(self.payload_len as u64)
    }

    /// The object is bound to its own manifest and named by it.
    pub fn consistent(&self) -> Result<bool> {
        let m = Manifest::parse(&self.manifest)?;
        Ok(m.digest("fuos") == Some(&self.im4p_sha384[..])
            && hex_upper(&sha384(&self.manifest)) == self.coih)
    }
}

/// What a boot directory holds, checked against its own ticket.
pub struct DirCheck {
    pub objects: usize,
    /// Number of verified unstitched (`ManifestRule == 0`) BootObjects present
    /// in the boot directory (for example `Ap,ExclaveOS.dmg` or `ftab.bin`).
    pub raw_objects: usize,
    /// Directory name equals SHA-384 of its `apticket.der`.
    pub named_by_ticket: bool,
    pub ticket: Vec<u8>,
    /// Objects whose manifest is not the directory's ticket, or whose payload
    /// the ticket does not sign.
    pub mismatched: Vec<String>,
}

fn load_single_identity(stub: &Stub, manifest_path: &str) -> Option<crate::plist::Value> {
    let bytes = stub
        .read_optional(Role::Preboot, manifest_path, 16 << 20)
        .ok()??;
    let doc = crate::plist::parse(&bytes).ok()?;
    let ids = doc.get("BuildIdentities")?.as_array()?;
    match ids {
        [only] => Some(only.clone()),
        _ => None,
    }
}

fn selected_identity(stub: &Stub) -> Option<crate::plist::Value> {
    let restore_path = crate::firmware::configured_restore_path(stub).ok()?;
    load_single_identity(stub, &format!("{}/{restore_path}/BuildManifest.plist", stub.vgid_text()))
}

/// Check every Image4 object in a boot directory against its ticket, resolving
/// `bootcaches.plist` against the stub's installed single-identity
/// `BuildManifest.plist` when present. The enrolled Stage 1 carries its own
/// manifest and is checked by [`enrolled`].
pub fn check_dir(stub: &Stub, role: Role, name: &str) -> Result<DirCheck> {
    let identity = selected_identity(stub);
    let layout = match stub.read_optional(Role::System, crate::system::BOOTCACHES, 1 << 20)? {
        Some(bytes) => {
            crate::tss::boot_layout_for_identity(&bytes, identity.as_ref()).unwrap_or_default()
        }
        None => crate::tss::BootLayout::default(),
    };
    check_dir_with_layout(stub, role, name, &layout)
}

pub(crate) fn check_dir_with_layout(
    stub: &Stub,
    role: Role,
    name: &str,
    layout: &crate::tss::BootLayout,
) -> Result<DirCheck> {
    let vol = stub.volume(role)?;
    let root = format!("{}/boot/{name}", stub.vgid_text());
    let Some(dir) = stub::find(&vol, &root)? else {
        refuse!("{}:/{root} does not exist", role.name());
    };
    let ticket = stub.read(
        role,
        &format!("{root}/System/Library/Caches/apticket.der"),
        1 << 20,
    )?;
    let manifest = Manifest::parse(&ticket)?;
    let mut check = DirCheck {
        objects: 0,
        raw_objects: 0,
        named_by_ticket: hex_upper(&sha384(&ticket)) == name,
        ticket,
        mismatched: Vec::new(),
    };
    for (path, node) in stub::walk(&vol, &dir)? {
        let file = path.rsplit('/').next().unwrap_or(&path);
        if node.kind != Kind::File
            || file == "apticket.der"
            || file.starts_with(CUSTOM)
            || file.ends_with(".im4m")
        {
            continue;
        }
        if layout.is_raw_boot_object(&path) {
            if node.size == 0 {
                check.mismatched.push(path);
            } else {
                check.raw_objects += 1;
            }
            continue;
        }
        if layout.is_extra_path(&path) || file.ends_with(".dmg") || file == "ftab.bin" {
            continue;
        }
        check.objects += 1;
        let bytes = stub::read(&vol, &node, OBJECT_LIMIT)?;
        let ok = Img4::parse(&bytes).is_ok_and(|img| {
            img.im4m == check.ticket.as_slice()
                && manifest.digest(&String::from_utf8_lossy(&img.im4p.kind))
                    == Some(&sha384(img.im4p.raw)[..])
        });
        if !ok {
            check.mismatched.push(path);
        }
    }
    Ok(check)
}

/// The stub's LocalPolicy files in iSCPreboot.
pub struct Policies {
    pub boot: Option<(String, Manifest)>,
    pub recovery: Option<(String, Manifest)>,
    /// The `.fuos.im4m` the policy's `coih` hashes.
    pub fuos: Option<(String, Vec<u8>)>,
}

/// Resolve the active LocalPolicy nonce hash (`BlessedLocal`, upper-case hex)
/// from SEP `0x0E`.
pub fn blessed_local_lpnh<T: crate::bootpolicy::Transport>(sep: &mut T) -> Result<String> {
    let rep = sep.exchange(&crate::bootpolicy::read(crate::bootpolicy::Read::BlessedLocal))?;
    let r = crate::bootpolicy::parse_reply(&rep)?;
    if r.result != 0 {
        refuse!("the enclave answered result {:#x} for BlessedLocal", r.result);
    }
    let dig: &[u8] = r
        .body
        .get(..48)
        .ok_or_else(|| crate::Error::Verify("a nonce reply without its digest".into()))?;
    Ok(hex_upper(dig))
}

fn policy_prefix(name: &str) -> Option<(&str, &str)> {
    for suffix in [".recovery.img4", ".fuos.im4m", ".img4"] {
        if let Some(stem) = name.strip_suffix(suffix) {
            return Some((stem, suffix));
        }
    }
    None
}

fn parse_policy_generation(
    vol: &Volume<'_>,
    files: Vec<(String, stub::Node)>,
) -> Result<Policies> {
    let mut out = Policies {
        boot: None,
        recovery: None,
        fuos: None,
    };
    for (name, file) in files {
        let bytes = stub::read(vol, &file, 1 << 20)?;
        if name.ends_with(".fuos.im4m") {
            out.fuos = Some((name, bytes));
        } else if name.ends_with(".recovery.img4") {
            out.recovery = Some((name, Manifest::parse(Img4::parse(&bytes)?.im4m)?));
        } else if name.ends_with(".img4") {
            out.boot = Some((name, Manifest::parse(Img4::parse(&bytes)?.im4m)?));
        }
    }
    Ok(out)
}

/// Read the policies of a specific LocalPolicy generation `lpnh` for volume
/// group `vgid` from `path` (opened read only). Returns `Ok(None)` when
/// `vgid/LocalPolicy` has no files matching `lpnh`.
pub fn policies_for_generation(path: &Path, vgid: &str, lpnh: &str) -> Result<Option<Policies>> {
    let dev = stub::open_device(path, false)?;
    let cx = Arc::new(Container::open(dev)?);
    let dir = format!("{vgid}/LocalPolicy");
    for (_, oid) in cx.volume_slots() {
        let Ok(vol) = Volume::open(&cx, oid) else {
            continue;
        };
        let Some(node) = stub::find(&vol, &dir)? else {
            continue;
        };
        let files: Vec<_> = stub::list(&vol, &node)?
            .into_iter()
            .filter(|(name, file)| {
                file.kind == Kind::File && policy_prefix(name).is_some_and(|(stem, _)| stem == lpnh)
            })
            .collect();
        if files.is_empty() {
            return Ok(None);
        }
        return Ok(Some(parse_policy_generation(&vol, files)?));
    }
    Ok(None)
}

/// Read the active LocalPolicy generation for volume group `vgid` from the
/// iSCPreboot container at `path`, which is opened read only. When multiple
/// policy generations exist on disk, queries `/dev/sep-pnon` `BlessedLocal`
/// (`0x0E`) so stale generations cannot shadow the live policy.
pub fn policies_opt(path: &Path, vgid: &str) -> Result<Option<Policies>> {
    let dev = stub::open_device(path, false)?;
    let cx = Arc::new(Container::open(dev)?);
    let dir = format!("{vgid}/LocalPolicy");
    for (_, oid) in cx.volume_slots() {
        let Ok(vol) = Volume::open(&cx, oid) else {
            continue;
        };
        let Some(node) = stub::find(&vol, &dir)? else {
            continue;
        };
        let mut gens: std::collections::BTreeMap<String, Vec<(String, stub::Node)>> =
            std::collections::BTreeMap::new();
        for (name, file) in stub::list(&vol, &node)? {
            if file.kind != Kind::File {
                continue;
            }
            if let Some((stem, _)) = policy_prefix(&name) {
                gens.entry(stem.to_string()).or_default().push((name, file));
            }
        }
        if gens.is_empty() {
            return Ok(None);
        }
        if gens.len() == 1 {
            let files = gens.into_values().next().unwrap();
            return Ok(Some(parse_policy_generation(&vol, files)?));
        }
        let Ok(bl) = crate::sepdev::SepPnon::open().and_then(|mut sep| blessed_local_lpnh(&mut sep))
        else {
            refuse!(
                "multiple LocalPolicy generations ({}) exist for {vgid} in {}; need /dev/sep-pnon to identify BlessedLocal",
                gens.len(),
                path.display()
            );
        };
        let Some(files) = gens.remove(&bl) else {
            return Ok(None);
        };
        return Ok(Some(parse_policy_generation(&vol, files)?));
    }
    Ok(None)
}

pub(crate) fn check_dir_for_prev_build(
    stub: &Stub,
    role: Role,
    name: &str,
    old_build: &str,
) -> Result<DirCheck> {
    let prev_identity = crate::firmware::configured_restore_path(stub)
        .ok()
        .and_then(|restore_path| {
            load_single_identity(
                stub,
                &format!("{}/{restore_path}.prev-{old_build}/BuildManifest.plist", stub.vgid_text()),
            )
        });
    let identity = prev_identity.or_else(|| selected_identity(stub));
    let prev_bc = format!("{}.prev-{old_build}", crate::system::BOOTCACHES);
    let bc_bytes = match stub.read_optional(Role::System, &prev_bc, 1 << 20)? {
        Some(b) => Some(b),
        None => stub.read_optional(Role::System, crate::system::BOOTCACHES, 1 << 20)?,
    };
    let layout = match bc_bytes {
        Some(bytes) => {
            crate::tss::boot_layout_for_identity(&bytes, identity.as_ref()).unwrap_or_default()
        }
        None => crate::tss::BootLayout::default(),
    };
    check_dir_with_layout(stub, role, name, &layout)
}

/// Read the policies for volume group `vgid` from the iSCPreboot container at
/// `path`, refusing if `vgid/LocalPolicy` does not exist.
pub fn policies(path: &Path, vgid: &str) -> Result<Policies> {
    policies_opt(path, vgid)?
        .ok_or_else(|| crate::Error::Refused(format!("no {vgid}/LocalPolicy in {}", path.display())))
}

pub fn policy_hash(m: &Manifest, field: &str) -> Option<String> {
    m.property(field)?.bytes().map(hex_upper)
}

/// The firmware the running system booted with, from `/proc/device-tree`,
/// when it booted from this stub.
pub fn chosen(vgid: &str) -> Option<Vec<(&'static str, String)>> {
    let read = |name: &str| {
        std::fs::read(format!("/proc/device-tree/chosen/{name}"))
            .ok()
            .map(|b| {
                String::from_utf8_lossy(&b)
                    .trim_end_matches('\0')
                    .to_string()
            })
    };
    if !read("apfs-preboot-uuid")?.eq_ignore_ascii_case(vgid) {
        return None;
    }
    Some(
        [
            ("os-fw-version", "asahi,os-fw-version"),
            ("system-fw-version", "asahi,system-fw-version"),
            ("iboot2-version", "asahi,iboot2-version"),
            ("m1n1-stage1-version", "asahi,m1n1-stage1-version"),
            ("m1n1-stage2-version", "asahi,m1n1-stage2-version"),
        ]
        .into_iter()
        .filter_map(|(label, name)| Some((label, read(name)?)))
        .collect(),
    )
}

pub fn short(h: &str) -> &str {
    &h[..h.len().min(16)]
}

pub fn sha8(bytes: &[u8]) -> String {
    hex(&sha256(bytes))[..8].to_string()
}
