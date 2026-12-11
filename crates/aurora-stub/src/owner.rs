// SPDX-License-Identifier: MIT OR GPL-2.0-only
//! The Mac owner, as `aurora-stub policy` needs them: which user of the
//! macOS install proves ownership, and that user's two keybag records.
//!
//! The records are read by the apfs kernel module (`APFS_IOC_OWNER_RECORDS`)
//! on a read-only mount of the macOS container's Preboot volume: only the
//! Secure Enclave and the storage controller can read the keybags they sit
//! in. They come back still wrapped; neither is any use without the enclave
//! and the owner's password.

use std::collections::BTreeSet;
use std::fs::File;
use std::io::Read;
use std::os::fd::{AsRawFd, FromRawFd};
use std::path::Path;
use std::sync::Arc;

use apfuse_core::volume::VolumeRole;
use apfuse_fs::{Container, FileDevice, Volume};

use crate::edit::{Content, Op};
use crate::error::{Error, Result, refuse};
use crate::session::Session;
use crate::stub::{Role, parse_uuid, uuid_text};

/// `_IOWR('A', 4, struct apfs_ioctl_owner_records)`.
const APFS_IOC_OWNER_RECORDS: u32 = 0xC050_4104;
const RECORD_MAX: usize = 4096;

/// The macOS Data volume of the container at `path` and its volume group,
/// read without writing anything (the container may be mounted).
pub fn macos_data_volume(path: &Path) -> Result<([u8; 16], [u8; 16])> {
    let dev = Arc::new(FileDevice::open(path, true)?);
    let cx = Container::open(dev)?;
    let mut found = Vec::new();
    for (_, oid) in cx.volume_slots() {
        let sb = Volume::superblock_of(&cx, oid, cx.xid())?;
        if sb.role() == VolumeRole::DATA
            && let Some(group) = sb.group_id()
        {
            found.push((sb.vol_uuid, *group));
        }
    }
    if let [(_, group)] = found.as_slice() {
        refuse_stub_system(&cx, group, path)?;
    }
    match found.as_slice() {
        [one] => Ok(*one),
        [] => refuse!(
            "{} holds no grouped Data volume: not a macOS container",
            path.display()
        ),
        _ => refuse!(
            "{} holds more than one macOS install; not supported",
            path.display()
        ),
    }
}

/// Refuse a container whose System volume in `group` carries an Aurora
/// stub's markers or app: the owner's files come from macOS, and the stub
/// itself (often the other APFS container on the same disk) has none or a
/// stale copy.
fn refuse_stub_system(cx: &Container, group: &[u8; 16], path: &Path) -> Result<()> {
    use crate::system::{APPS, IAPM, IAPM_OFF, SV_OFF};
    for (_, oid) in cx.volume_slots() {
        let sb = Volume::superblock_of(cx, oid, cx.xid())?;
        if sb.role() != VolumeRole::SYSTEM || sb.group_id() != Some(group) {
            continue;
        }
        let vol = Volume::open(cx, oid)?;
        for marker in [IAPM, IAPM_OFF, SV_OFF].into_iter().chain(APPS) {
            if crate::stub::find(&vol, marker)?.is_some() {
                refuse!(
                    "{} is an Aurora stub (its System has {marker}), not the macOS install: \
                     point --owner-container at the macOS container",
                    path.display()
                );
            }
        }
    }
    Ok(())
}

/// The users the macOS install lists as able to unlock it, from
/// `<group>/var/db/CryptoUserInfo.plist` on its Preboot volume mounted at
/// `preboot`: the plist's keys are user UUIDs.
pub fn owner_candidates(preboot: &Path, group: &[u8; 16]) -> Result<Vec<[u8; 16]>> {
    let file = preboot
        .join(uuid_text(group))
        .join("var/db/CryptoUserInfo.plist");
    let bytes = std::fs::read(&file).map_err(|e| {
        Error::Refused(format!(
            "{}: {e}; name the owner with --owner",
            file.display()
        ))
    })?;
    Ok(uuids_in(&bytes))
}

/// Admin user UUIDs macOS lists in `<group>/var/db/AdminUserRecoveryInfo.plist`,
/// parsed from each entry's `GeneratedUID`.
fn admin_candidates(preboot: &Path, group: &[u8; 16]) -> Vec<[u8; 16]> {
    let file = preboot
        .join(uuid_text(group))
        .join("var/db/AdminUserRecoveryInfo.plist");
    let Ok(bytes) = std::fs::read(&file) else {
        return Vec::new();
    };
    let Ok(value) = crate::plist::parse_any(&bytes) else {
        return Vec::new();
    };
    let Some(entries) = value.as_dict() else {
        return Vec::new();
    };
    let mut seen = BTreeSet::new();
    let mut out = Vec::new();
    for (_, record) in entries {
        if let Some(u) = record
            .get("GeneratedUID")
            .and_then(|g| g.as_str())
            .and_then(parse_uuid)
            && seen.insert(u)
        {
            out.push(u);
        }
    }
    out
}

/// The owner `policy` and `owner-sync` act for: `explicit` when given, else
/// the only user macOS lists in CryptoUserInfo, or the unique admin user
/// from AdminUserRecoveryInfo when multiple crypto users exist.
pub fn choose_owner(
    preboot: &Path,
    group: &[u8; 16],
    explicit: Option<[u8; 16]>,
) -> Result<[u8; 16]> {
    if let Some(u) = explicit {
        return Ok(u);
    }
    let candidates = owner_candidates(preboot, group)?;
    if let [one] = candidates.as_slice() {
        return Ok(*one);
    }
    if candidates.len() > 1 {
        let admins = admin_candidates(preboot, group);
        let filtered: Vec<[u8; 16]> = candidates
            .iter()
            .copied()
            .filter(|u| admins.contains(u))
            .collect();
        if let [only_admin] = filtered.as_slice() {
            return Ok(*only_admin);
        }
    }
    refuse!(
        "macOS lists {} users; name the owner with --owner",
        candidates.len()
    )
}

/// The user lists bputil reads from a group's Preboot `var/db` in a 1TR to
/// find the Mac owner. A stub group without them, or with a copy from an
/// older macOS install, fails `bputil -nc` with "Unknown user" or "no
/// authorized owner users" after its 1TR has already opened.
pub const OWNER_FILES: [&str; 3] = [
    "AdminUserRecoveryInfo.plist",
    "AllUsersInfo.plist",
    "CryptoUserInfo.plist",
];

/// The owner files of a macOS install, read and checked: each of
/// [`OWNER_FILES`] is present and lists `user`.
pub struct OwnerFiles {
    pub user: [u8; 16],
    pub files: Vec<(&'static str, Vec<u8>)>,
}

impl OwnerFiles {
    /// Check `files` (from a macOS Preboot `var/db`) for `user`. Refuses
    /// when a file is missing or does not list the owner, since bputil
    /// would then still not find them.
    pub fn new(user: [u8; 16], files: Vec<(&'static str, Vec<u8>)>) -> Result<Self> {
        for name in OWNER_FILES {
            let Some((_, bytes)) = files.iter().find(|(n, _)| *n == name) else {
                refuse!("the macOS Preboot has no var/db/{name}");
            };
            check_owner_record(name, bytes, &user)?;
        }
        Ok(Self { user, files })
    }

    /// Read them from `source_db`, the macOS group's `var/db` on its Preboot
    /// (mounted read only).
    pub fn read(source_db: &Path, user: [u8; 16]) -> Result<Self> {
        let mut files = Vec::new();
        for name in OWNER_FILES {
            let file = source_db.join(name);
            let bytes = std::fs::read(&file)
                .map_err(|e| Error::Refused(format!("{}: {e}", file.display())))?;
            if bytes.len() > 1 << 20 {
                refuse!("{} is larger than 1 MiB", file.display());
            }
            files.push((name, bytes));
        }
        Self::new(user, files)
    }

    /// The macOS install on `container` (its Preboot mounted read only at
    /// `mount`), for the owner `explicit` or the only one it lists.
    pub fn from_macos(container: &Path, mount: &Path, explicit: Option<[u8; 16]>) -> Result<Self> {
        let (_, group) = macos_data_volume(container)?;
        let user = choose_owner(mount, &group, explicit)?;
        Self::read(&mount.join(uuid_text(&group)).join("var/db"), user)
    }

    fn get(&self, name: &str) -> &[u8] {
        &self.files.iter().find(|(n, _)| *n == name).expect("checked by new").1
    }
}

/// The steps that make the stub's `<vgid>/var/db` carry `source`: `current`
/// is what the stub has now (None when absent), `var_db` whether `var` and
/// `var/db` exist. A file already identical is left alone; a different one
/// is kept beside the new one as `<name>.prev-<sha8>`.
pub fn sync_ops(
    vgid: &str,
    var_db: (bool, bool),
    source: &OwnerFiles,
    current: &[(&str, Option<Vec<u8>>)],
    existing: &[String],
) -> Result<Vec<Op>> {
    let mut ops = Vec::new();
    let (has_var, has_var_db) = var_db;
    if !has_var {
        ops.push(Op::Mkdir {
            path: format!("{vgid}/var"),
        });
    }
    if !has_var_db {
        ops.push(Op::Mkdir {
            path: format!("{vgid}/var/db"),
        });
    }
    for name in OWNER_FILES {
        let new = source.get(name);
        let path = format!("{vgid}/var/db/{name}");
        match current.iter().find(|(n, _)| *n == name).and_then(|(_, b)| b.as_ref()) {
            Some(old) if old == new => continue,
            Some(old) => ops.push(Op::Rename {
                from: path.clone(),
                to: format!("{vgid}/var/db/{}", backup_name(name, old, existing)?),
            }),
            None => {}
        }
        ops.push(Op::Write {
            path,
            content: Content::Bytes(new.to_vec()),
            mode: 0o644,
        });
    }
    Ok(ops)
}

/// Refuse `bytes` (the macOS install's `var/db/<name>`) unless it is a
/// property list holding the owner's own record in that file's layout:
/// CryptoUserInfo is keyed by user UUID; AdminUserRecoveryInfo and
/// AllUsersInfo are keyed by short name, each entry naming its user in
/// `GeneratedUID`. Copying anything less would leave bputil without an owner.
pub fn check_owner_record(name: &str, bytes: &[u8], owner: &[u8; 16]) -> Result<()> {
    let short = &uuid_text(owner)[..8];
    let value = crate::plist::parse_any(bytes).map_err(|e| {
        Error::Refused(format!(
            "the macOS Preboot's var/db/{name} is not a property list ({e})"
        ))
    })?;
    let Some(entries) = value.as_dict() else {
        refuse!("the macOS Preboot's var/db/{name} is not a dictionary");
    };
    let is_owner = |text: &str| parse_uuid(text).as_ref() == Some(owner);
    let found = if name == "CryptoUserInfo.plist" {
        entries
            .iter()
            .any(|(key, record)| is_owner(key) && record.as_dict().is_some())
    } else {
        entries.iter().any(|(_, record)| {
            record
                .get("GeneratedUID")
                .and_then(|g| g.as_str())
                .is_some_and(is_owner)
        })
    };
    if !found {
        refuse!("the macOS Preboot's var/db/{name} has no record for the owner {short}…");
    }
    Ok(())
}

/// A free name in `existing` (the stub's `var/db` names) to keep the
/// replaced `old` under: `<name>.prev-<sha8>`, or `-2`, `-3`… after it when
/// an earlier sync already used that name (A -> B -> A -> B).
fn backup_name(name: &str, old: &[u8], existing: &[String]) -> Result<String> {
    let base = format!("{name}.prev-{}", crate::boot::sha8(old));
    let taken = |n: &str| existing.iter().any(|e| e.eq_ignore_ascii_case(n));
    if !taken(&base) {
        return Ok(base);
    }
    for i in 2..1000 {
        let n = format!("{base}-{i}");
        if !taken(&n) {
            return Ok(n);
        }
    }
    refuse!("var/db holds too many backups of {name}; remove old .prev- copies");
}

/// `owner-sync`: make the stub group's `var/db` carry `source`.
pub fn sync(s: &mut Session, source: &OwnerFiles) -> Result<()> {
    let vgid = s.stub.vgid_text();
    let mut current = Vec::new();
    for name in OWNER_FILES {
        let b = s
            .stub
            .read_optional(Role::Preboot, &format!("{vgid}/var/db/{name}"), 1 << 20)?;
        println!(
            "  stub var/db/{name}: {}",
            match &b {
                None => "missing",
                Some(b) if check_owner_record(name, b, &source.user).is_ok() => {
                    "has the owner's record"
                }
                Some(_) => "does NOT have the owner's record",
            }
        );
        current.push((name, b));
    }
    let var_db = (
        s.stub.find(Role::Preboot, &format!("{vgid}/var"))?.is_some(),
        s.stub.find(Role::Preboot, &format!("{vgid}/var/db"))?.is_some(),
    );
    let existing = match s.stub.find(Role::Preboot, &format!("{vgid}/var/db"))? {
        Some(dir) => crate::stub::list(&s.stub.volume(Role::Preboot)?, &dir)?
            .into_iter()
            .map(|(n, _)| n)
            .collect(),
        None => Vec::new(),
    };
    let ops = sync_ops(&vgid, var_db, source, &current, &existing)?;
    if ops.is_empty() {
        println!("owner files already match the macOS install; nothing to do");
        return Ok(());
    }
    s.step(Role::Preboot, "owner-sync", ops)
}

/// An owner file in the layout macOS writes (XML), listing `users`.
#[cfg(test)]
pub(crate) fn test_owner_plist(name: &str, users: &[&str]) -> Vec<u8> {
    let body: String = users
        .iter()
        .enumerate()
        .map(|(i, u)| {
            if name == "CryptoUserInfo.plist" {
                format!("<key>{u}</key><dict><key>ShortName</key><string>u{i}</string></dict>")
            } else {
                format!("<key>u{i}</key><dict><key>GeneratedUID</key><string>{u}</string></dict>")
            }
        })
        .collect();
    format!("<?xml version=\"1.0\" encoding=\"UTF-8\"?>\n<plist version=\"1.0\"><dict>{body}</dict></plist>\n")
        .into_bytes()
}

/// Every UUID written out as text in `bytes`, once each, in order: the keys of
/// an XML or a binary property list alike.
fn uuids_in(bytes: &[u8]) -> Vec<[u8; 16]> {
    let mut seen = BTreeSet::new();
    let mut out = Vec::new();
    for w in bytes.windows(36) {
        let shape = w.iter().enumerate().all(|(i, &b)| match i {
            8 | 13 | 18 | 23 => b == b'-',
            _ => b.is_ascii_hexdigit(),
        });
        if let Some(u) = shape
            .then(|| core::str::from_utf8(w).ok().and_then(parse_uuid))
            .flatten()
            && seen.insert(u)
        {
            out.push(u);
        }
    }
    out
}

/// The owner's unlock record and their volume's wrapped key, from the apfs
/// module through the Preboot volume mounted (read only) at `preboot`.
pub fn records(
    preboot: &Path,
    volume: &[u8; 16],
    group: &[u8; 16],
    user: &[u8; 16],
) -> Result<(Vec<u8>, Vec<u8>)> {
    let dir = File::open(preboot)?;
    let mut unlock = vec![0u8; RECORD_MAX];
    let mut key = vec![0u8; RECORD_MAX];
    let mut arg = [0u8; 80];
    arg[0..16].copy_from_slice(volume);
    arg[16..32].copy_from_slice(group);
    arg[32..48].copy_from_slice(user);
    arg[56..60].copy_from_slice(&(RECORD_MAX as u32).to_le_bytes());
    arg[60..64].copy_from_slice(&(RECORD_MAX as u32).to_le_bytes());
    arg[64..72].copy_from_slice(&(unlock.as_mut_ptr() as u64).to_le_bytes());
    arg[72..80].copy_from_slice(&(key.as_mut_ptr() as u64).to_le_bytes());
    // SAFETY: `arg` is the 80-byte argument the request number encodes; its
    // two pointers are to buffers of the lengths beside them, live for the
    // call.
    let rc = unsafe {
        libc::ioctl(
            dir.as_raw_fd(),
            APFS_IOC_OWNER_RECORDS as _,
            arg.as_mut_ptr(),
        )
    };
    if rc < 0 {
        let e = std::io::Error::last_os_error();
        return Err(match e.raw_os_error() {
            Some(libc::ENOKEY) => {
                Error::Refused("that user has no record on the macOS volume".into())
            }
            Some(libc::ENOTTY) => Error::Refused(format!(
                "{} is not an apfs mount from a module with owner records",
                preboot.display()
            )),
            _ => Error::Io(e),
        });
    }
    let len = |at: usize| u32::from_le_bytes(arg[at..at + 4].try_into().unwrap()) as usize;
    let (ulen, klen) = validate_record_lengths(len(56), len(60))?;
    unlock.truncate(ulen);
    key.truncate(klen);
    Ok((unlock, key))
}

fn validate_record_lengths(ulen: usize, klen: usize) -> Result<(usize, usize)> {
    if ulen == 0 || ulen > RECORD_MAX {
        return Err(Error::Verify(format!(
            "invalid unlock record length {ulen} (expected 1..={RECORD_MAX})"
        )));
    }
    if klen == 0 || klen > RECORD_MAX {
        return Err(Error::Verify(format!(
            "invalid volume key record length {klen} (expected 1..={RECORD_MAX})"
        )));
    }
    Ok((ulen, klen))
}

/// Sensitive bytes zeroized across their full allocation capacity on drop.
pub struct SecretBytes(Vec<u8>);

impl SecretBytes {
    pub fn empty() -> Self {
        Self(Vec::new())
    }
}

impl core::ops::Deref for SecretBytes {
    type Target = [u8];

    fn deref(&self) -> &[u8] {
        &self.0
    }
}

impl Drop for SecretBytes {
    fn drop(&mut self) {
        let cap = self.0.capacity();
        let ptr = self.0.as_mut_ptr();
        for i in 0..cap {
            // SAFETY: `ptr` is valid for `cap` bytes owned exclusively by `self.0`.
            unsafe { core::ptr::write_volatile(ptr.add(i), 0) };
        }
        core::sync::atomic::compiler_fence(core::sync::atomic::Ordering::SeqCst);
        self.0.clear();
    }
}

/// Maximum password length accepted by the SEP enclave (`sepdev::PASSWORD_MAX`).
const PASSWORD_MAX: usize = 256;

fn extract_password_line(mut raw: SecretBytes) -> Result<SecretBytes> {
    let end = raw.0.iter().position(|&b| b == b'\n').unwrap_or(raw.0.len());
    if end == 0 {
        refuse!("the password read from --password-fd is empty");
    }
    if end > PASSWORD_MAX {
        refuse!("the password read from --password-fd exceeds {PASSWORD_MAX} bytes");
    }
    raw.0.truncate(end);
    Ok(raw)
}

/// The password from file descriptor `fd` (never from the command line): its
/// bytes up to the first newline.
pub fn password_from_fd(fd: i32) -> Result<SecretBytes> {
    if fd < 0 {
        refuse!("--password-fd needs a descriptor");
    }
    // SAFETY: the caller hands over `fd` for this read; it is closed when the
    // file drops.
    let f = unsafe { File::from_raw_fd(fd) };
    // Pre-allocate to avoid reallocating secret bytes onto abandoned heap buffers;
    // read at most PASSWORD_MAX + 2 bytes so we can detect overlong passwords
    // without unbounded allocation.
    let mut raw = SecretBytes(Vec::with_capacity(PASSWORD_MAX + 2));
    f.take((PASSWORD_MAX + 2) as u64).read_to_end(&mut raw.0)?;
    extract_password_line(raw)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn uuids_are_found_in_either_plist_form() {
        let a = "0A1B2C3D-4E5F-6071-8293-A4B5C6D7E8F9";
        let b = "11111111-2222-3333-4444-555555555555";
        let xml = format!("<dict><key>{a}</key><dict/><key>{b}</key><dict/><key>{a}</key></dict>");
        let got = uuids_in(xml.as_bytes());
        assert_eq!(got, [parse_uuid(a).unwrap(), parse_uuid(b).unwrap()]);
        // A binary plist keeps the key as ASCII between other bytes.
        let mut bin = b"bplist00\xd1\x01\x02\x5f\x10\x24".to_vec();
        bin.extend_from_slice(b.as_bytes());
        bin.extend_from_slice(&[0x08, 0x0b]);
        assert_eq!(uuids_in(&bin), [parse_uuid(b).unwrap()]);
        assert!(uuids_in(b"0A1B2C3D-4E5F-6071-8293-A4B5C6D7E8F").is_empty());
    }

    const OWNER: &str = "92C97846-0000-4000-8000-000000000001";
    const OLD: &str = "0AA8170B-0000-4000-8000-000000000002";

    fn source(users: &[&str]) -> Vec<(&'static str, Vec<u8>)> {
        OWNER_FILES
            .iter()
            .map(|n| (*n, super::test_owner_plist(n, users)))
            .collect()
    }

    fn paths(ops: &[Op]) -> Vec<String> {
        ops.iter()
            .map(|op| match op {
                Op::Mkdir { path } => format!("mkdir {path}"),
                Op::Write { path, .. } => format!("write {path}"),
                Op::Rename { from, to } => format!("rename {from} -> {to}"),
                Op::Symlink { path, .. } => format!("link {path}"),
                Op::Remove { path } => format!("rm {path}"),
            })
            .collect()
    }

    #[test]
    fn owner_sync_copies_replaces_and_skips() {
        let owner = parse_uuid(OWNER).unwrap();
        let src = OwnerFiles::new(owner, source(&[OWNER])).unwrap();
        // A stub with no var/db at all (made from Linux): mkdirs and three writes.
        let none: Vec<(&str, Option<Vec<u8>>)> = OWNER_FILES.iter().map(|n| (*n, None)).collect();
        let ops = sync_ops("VG", (false, false), &src, &none, &[]).unwrap();
        assert_eq!(
            paths(&ops),
            vec![
                "mkdir VG/var",
                "mkdir VG/var/db",
                "write VG/var/db/AdminUserRecoveryInfo.plist",
                "write VG/var/db/AllUsersInfo.plist",
                "write VG/var/db/CryptoUserInfo.plist",
            ]
        );
        // The J616s 12-07 shape: a stale AdminUserRecoveryInfo from an older
        // install (another user), the other two already current.
        let stale = super::test_owner_plist(OWNER_FILES[0], &[OLD]);
        let cur = vec![
            (OWNER_FILES[0], Some(stale.clone())),
            (OWNER_FILES[1], Some(src.files[1].1.clone())),
            (OWNER_FILES[2], Some(src.files[2].1.clone())),
        ];
        let ops = sync_ops("VG", (true, true), &src, &cur, &[]).unwrap();
        let sha = crate::boot::sha8(&stale);
        let backup = format!("AdminUserRecoveryInfo.plist.prev-{sha}");
        assert_eq!(
            paths(&ops),
            vec![
                format!("rename VG/var/db/AdminUserRecoveryInfo.plist -> VG/var/db/{backup}"),
                "write VG/var/db/AdminUserRecoveryInfo.plist".to_string(),
            ]
        );
        // A -> B -> A -> B: that backup name is taken, so the next one is used.
        let existing = vec![backup.clone(), format!("{backup}-2")];
        let ops = sync_ops("VG", (true, true), &src, &cur, &existing).unwrap();
        assert_eq!(
            paths(&ops)[0],
            format!("rename VG/var/db/AdminUserRecoveryInfo.plist -> VG/var/db/{backup}-3")
        );
        // Already in sync: nothing to do.
        let same: Vec<(&str, Option<Vec<u8>>)> =
            src.files.iter().map(|(n, b)| (*n, Some(b.clone()))).collect();
        assert!(sync_ops("VG", (true, true), &src, &same, &[]).unwrap().is_empty());
    }

    #[test]
    fn owner_records_are_parsed_not_scanned() {
        // A binary plist that names one large object many times is refused
        // by the validator before it is expanded.
        let bomb = crate::plist::tests::shared_refs_bplist(5, 65536);
        let e = check_owner_record("AdminUserRecoveryInfo.plist", &bomb, &parse_uuid(OWNER).unwrap())
            .expect_err("refused");
        assert!(e.to_string().contains("decoding budget"), "{e}");
        let owner = parse_uuid(OWNER).unwrap();
        let ok = |name: &str, bytes: &[u8]| check_owner_record(name, bytes, &owner);
        for (name, bytes) in source(&[OLD, OWNER]) {
            ok(name, &bytes).unwrap();
        }
        // Binary property lists (plistlib FMT_BINARY), as older macOS writes.
        ok("AdminUserRecoveryInfo.plist", &hex(BINARY_ADMIN)).unwrap();
        ok("CryptoUserInfo.plist", &hex(BINARY_CRYPTO)).unwrap();
        let refused = |name: &str, bytes: &[u8], why: &str| {
            let e = ok(name, bytes).expect_err("refused").to_string();
            assert!(e.contains(why), "{name}: {e}");
        };
        // The UUID as plain text, in a comment, or in a string value only.
        refused("CryptoUserInfo.plist", OWNER.as_bytes(), "not a property list");
        let comment = format!("<plist><dict><!-- {OWNER} --><key>{OLD}</key><dict/></dict></plist>");
        refused("CryptoUserInfo.plist", comment.as_bytes(), "no record for the owner 92C97846");
        let value = format!(
            "<plist><dict><key>user</key><dict><key>RealName</key><string>{OWNER}</string>\
             <key>GeneratedUID</key><string>{OLD}</string></dict></dict></plist>"
        );
        refused("AllUsersInfo.plist", value.as_bytes(), "no record for the owner");
        // An entry keyed by the UUID is not a GeneratedUID record, and a
        // UUID key without a record is not a CryptoUserInfo user.
        let keyed = format!("<plist><dict><key>{OWNER}</key><dict/></dict></plist>");
        refused("AdminUserRecoveryInfo.plist", keyed.as_bytes(), "no record for the owner");
        let bare = format!("<plist><dict><key>{OWNER}</key><string>x</string></dict></plist>");
        refused("CryptoUserInfo.plist", bare.as_bytes(), "no record for the owner");
        // Not a dictionary, truncated XML, truncated or damaged binary.
        refused("AllUsersInfo.plist", b"<plist><array/></plist>", "not a dictionary");
        let xml = super::test_owner_plist("AllUsersInfo.plist", &[OWNER]);
        refused("AllUsersInfo.plist", &xml[..xml.len() / 2], "not a property list");
        let bin = hex(BINARY_ADMIN);
        refused("AdminUserRecoveryInfo.plist", &bin[..bin.len() - 20], "not a property list");
        let mut bad = bin.clone();
        let n = bad.len();
        bad[n - 9] = 0xFF; // offset table pointer past the end
        refused("AdminUserRecoveryInfo.plist", &bad, "not a property list");
    }

    const BINARY_ADMIN: &str = "62706c6973743030d101025475736572d30304050608095f101741757468656e7469636174696f6e417574686f726974795c47656e657261746564554944585265616c4e616d65a1075c3b536861646f77486173683b5f102439324339373834362d303030302d343030302d383030302d3030303030303030303030315455736572080b1017313e4749567d0000000000000101000000000000000a00000000000000000000000000000082";
    const BINARY_CRYPTO: &str = "62706c6973743030d101025f102439324339373834362d303030302d343030302d383030302d303030303030303030303031d2030405065953686f72744e616d655855736572547970655475736572554f776e6572080b3237414a4f0000000000000101000000000000000700000000000000000000000000000055";

    fn hex(s: &str) -> Vec<u8> {
        (0..s.len())
            .step_by(2)
            .map(|i| u8::from_str_radix(&s[i..i + 2], 16).unwrap())
            .collect()
    }

    #[test]
    fn owner_sync_refuses_a_source_without_the_owner() {
        let owner = parse_uuid(OWNER).unwrap();
        // The owner missing from one file (AdminUserRecoveryInfo still names
        // an older user): copying it would not fix bputil.
        let mut src = source(&[OWNER]);
        src[0].1 = super::test_owner_plist(OWNER_FILES[0], &[OLD]);
        let e = OwnerFiles::new(owner, src).err().unwrap();
        assert!(
            e.to_string()
                .contains("AdminUserRecoveryInfo.plist has no record for the owner 92C97846"),
            "{e}"
        );
        // A file missing from the source.
        let mut src = source(&[OWNER]);
        src.pop();
        let e = OwnerFiles::new(owner, src).err().unwrap();
        assert!(e.to_string().contains("has no var/db/CryptoUserInfo.plist"), "{e}");
    }

    #[test]
    fn the_password_is_read_to_the_first_newline() {
        let mut fds = [0; 2];
        // SAFETY: `fds` has room for the two descriptors pipe() returns.
        assert_eq!(unsafe { libc::pipe(fds.as_mut_ptr()) }, 0);
        // SAFETY: the write end is ours to write and close.
        unsafe {
            libc::write(fds[1], b"secret\nrest".as_ptr().cast(), 11);
            libc::close(fds[1]);
        }
        assert_eq!(&*password_from_fd(fds[0]).unwrap(), b"secret");
        assert!(password_from_fd(-1).is_err());
    }

    #[test]
    fn rejects_invalid_record_lengths_and_oversized_passwords() {
        assert_eq!(validate_record_lengths(1, RECORD_MAX).unwrap(), (1, RECORD_MAX));
        assert!(validate_record_lengths(0, 16).is_err());
        assert!(validate_record_lengths(16, 0).is_err());
        assert!(validate_record_lengths(RECORD_MAX + 1, 16).is_err());
        assert!(validate_record_lengths(16, RECORD_MAX + 1).is_err());

        assert!(extract_password_line(SecretBytes(vec![b'a'; PASSWORD_MAX])).is_ok());
        assert!(extract_password_line(SecretBytes(vec![b'a'; PASSWORD_MAX + 1])).is_err());
        assert!(extract_password_line(SecretBytes(b"\nsecret".to_vec())).is_err());
    }

    #[test]
    fn choose_owner_picks_unique_admin_among_multiple_crypto_users() {
        let group = parse_uuid("C4A6466E-F6F3-4323-9138-1542C060A912").unwrap();
        let root = std::env::temp_dir().join(format!(
            "aurora-stub-owner-pick-{}",
            std::process::id()
        ));
        let db = root.join(uuid_text(&group)).join("var/db");
        std::fs::create_dir_all(&db).unwrap();
        std::fs::write(
            db.join("CryptoUserInfo.plist"),
            super::test_owner_plist("CryptoUserInfo.plist", &[OLD, OWNER]),
        )
        .unwrap();
        std::fs::write(
            db.join("AdminUserRecoveryInfo.plist"),
            super::test_owner_plist("AdminUserRecoveryInfo.plist", &[OWNER]),
        )
        .unwrap();
        assert_eq!(
            choose_owner(&root, &group, None).unwrap(),
            parse_uuid(OWNER).unwrap()
        );
        std::fs::remove_dir_all(root).unwrap();
    }

    #[test]
    fn choose_owner_still_refuses_when_multiple_admins_exist() {
        let group = parse_uuid("C4A6466E-F6F3-4323-9138-1542C060A912").unwrap();
        let root = std::env::temp_dir().join(format!(
            "aurora-stub-owner-multi-{}",
            std::process::id()
        ));
        let db = root.join(uuid_text(&group)).join("var/db");
        std::fs::create_dir_all(&db).unwrap();
        std::fs::write(
            db.join("CryptoUserInfo.plist"),
            super::test_owner_plist("CryptoUserInfo.plist", &[OLD, OWNER]),
        )
        .unwrap();
        std::fs::write(
            db.join("AdminUserRecoveryInfo.plist"),
            super::test_owner_plist("AdminUserRecoveryInfo.plist", &[OLD, OWNER]),
        )
        .unwrap();
        let e = choose_owner(&root, &group, None).unwrap_err();
        assert!(matches!(e, Error::Refused(_)), "{e}");
        std::fs::remove_dir_all(root).unwrap();
    }
}
