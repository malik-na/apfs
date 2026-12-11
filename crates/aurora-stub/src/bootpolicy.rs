// SPDX-License-Identifier: MIT OR GPL-2.0-only
//! Requests to the Secure Enclave's boot-policy service, and the replies.
//!
//! A stub boots only once the SEP has signed a LocalPolicy for its volume
//! group. This module builds the requests Linux sends for that: reading the
//! policy nonces, opening and closing a nonce transaction, creating the paired
//! recovery policy for a new group, re-signing the policies of the groups
//! already on the Mac, and the checks around them. It also parses the replies.
//!
//! Every layout here was measured on our own Macs: each request was sent from
//! Linux to a real SEP and answered with result 0 (T8112, November 2026).
//! Operations we have not sent from Linux yet are left out, notably creating
//! the main policy, which recoveryOS still does with `bputil`.
//!
//! There is no transport in this module. A caller passes a [`Transport`]
//! that carries one request to the SEP and returns its reply.
//!
//! Committing the local-policy nonce is the one irreversible step: it makes
//! every policy signed under the old nonce stale, so the re-signed policies of
//! every group must be on iSCPreboot before it is sent. It is reachable only
//! through [`NonceTransaction::commit`].

use crate::Error;

/// Request and reply headers start with these four bytes.
pub const REQUEST_MAGIC: &[u8; 4] = b"hcPB";
pub const REPLY_MAGIC: &[u8; 4] = b"hrPB";
/// Every request and reply starts with a header this long.
pub const HEADER_LEN: usize = 0x20;

/// The largest policy a request slot holds.
pub const POLICY_SLOT: usize = 0x4000;
/// The largest owner-context handle a request carries.
pub const HANDLE_MAX: usize = 0x100;
/// Nonce transactions use one fixed-size frame.
const TXN_LEN: usize = 0x124;
/// In the two-slot requests, the second slot's length field is here.
const SECOND_SLOT: usize = HEADER_LEN + 8 + POLICY_SLOT;

const OP_BEGIN_LOCAL: u32 = 0x02;
const OP_COMMIT_LOCAL: u32 = 0x03;
const OP_RESET_LOCAL: u32 = 0x04;
const OP_RESIGN: u32 = 0x13;
const OP_POLICY_DIGEST: u32 = 0x3D;
const OP_VERIFY_PAIRING: u32 = 0x44;
const OP_UPDATE_LOCAL_POLICY_SU: u32 = 0x4F;
const OP_CHECK: u32 = 0x50;
const OP_CREATE_PAIRED: u32 = 0x52;
const OP_UPDATE_PAIRED_RECOVERY_SU: u32 = 0x53;

/// Queries that change nothing on the Mac. Each request is the header alone.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Read {
    /// The local-policy nonce a transaction proposes.
    ProposedLocal,
    /// The recovery-policy nonce a transaction proposes.
    ProposedRecovery,
    /// The local-policy nonce now in force.
    BlessedLocal,
    /// The remote-policy nonce now in force.
    BlessedRemote,
    /// The recovery-policy nonce now in force.
    BlessedRecovery,
    /// The service's transaction state.
    State,
    /// The mode the Mac booted in (normal, recoveryOS, ...).
    BootMode,
}

impl Read {
    pub const fn op(self) -> u32 {
        match self {
            Read::ProposedLocal => 0x0B,
            Read::ProposedRecovery => 0x0D,
            Read::BlessedLocal => 0x0E,
            Read::BlessedRemote => 0x0F,
            Read::BlessedRecovery => 0x10,
            Read::State => 0x2D,
            Read::BootMode => 0x3E,
        }
    }
}

/// The security mode Linux's paired recovery policies were created with
/// (11-30, T8112): 2. The value goes in the request's tag 3 as is; the
/// owner sets the main policy's mode later in recoveryOS.
pub const RECOVERY_MODE: u64 = 2;
/// The policy schema every request we have sent carries.
pub const SCHEMA: u64 = 1;

fn header(op: u32) -> Vec<u8> {
    let mut r = vec![0; HEADER_LEN];
    r[..4].copy_from_slice(REQUEST_MAGIC);
    r[4..8].copy_from_slice(&op.to_le_bytes());
    r
}

fn too_long(what: &str) -> Error {
    Error::Usage(format!("boot-policy request: {what} too long"))
}

/// A query: the header alone.
pub fn read(what: Read) -> Vec<u8> {
    header(what.op())
}

fn txn_frame(op: u32, handle: &[u8]) -> Result<Vec<u8>, Error> {
    if handle.len() > HANDLE_MAX {
        return Err(too_long("owner handle"));
    }
    let mut r = header(op);
    r.resize(TXN_LEN, 0);
    r[0x20..0x22].copy_from_slice(&(handle.len() as u16).to_le_bytes());
    r[0x22..0x22 + handle.len()].copy_from_slice(handle);
    Ok(r)
}

/// Open a local-policy nonce transaction for the owner context `handle`.
pub fn begin_local(handle: &[u8]) -> Result<Vec<u8>, Error> {
    txn_frame(OP_BEGIN_LOCAL, handle)
}

/// Abandon the open transaction. The nonces in force do not change.
pub fn reset_local(handle: &[u8]) -> Result<Vec<u8>, Error> {
    txn_frame(OP_RESET_LOCAL, handle)
}

/// Commit the open transaction: the proposed local nonce replaces the one in
/// force. Private: only [`NonceTransaction::commit`] builds it.
fn commit_local() -> Vec<u8> {
    let mut r = header(OP_COMMIT_LOCAL);
    r.resize(TXN_LEN, 0);
    r
}

/// Minimal big-endian bytes of an integer, at least one byte.
fn uint(v: u64) -> Vec<u8> {
    let n = (64 - v.leading_zeros() as usize).div_ceil(8).max(1);
    v.to_be_bytes()[8 - n..].to_vec()
}

fn der_len(n: usize, out: &mut Vec<u8>) {
    if n < 0x80 {
        out.push(n as u8);
    } else {
        let b = uint(n as u64);
        out.push(0x80 | b.len() as u8);
        out.extend_from_slice(&b);
    }
}

/// A request whose body is a run of context-tagged fields, preceded by the
/// body's length.
fn fields_request(op: u32, fields: &[(u8, &[u8])]) -> Vec<u8> {
    let mut body = Vec::new();
    for &(tag, value) in fields {
        debug_assert!(tag < 0x1f);
        body.push(0x80 | tag);
        der_len(value.len(), &mut body);
        body.extend_from_slice(value);
    }
    let mut r = header(op);
    r.extend_from_slice(&(body.len() as u32).to_le_bytes());
    r.extend_from_slice(&body);
    r
}

/// Create the recovery policy paired to the volume group `vgid`.
///
/// `manifest` is the group's personalized recovery manifest (IM4M) from
/// Apple's signing server. The reply carries the signed policy.
pub fn create_paired(manifest: &[u8], vgid: &[u8; 16], handle: &[u8], mode: u64) -> Vec<u8> {
    let (schema, mode) = (uint(SCHEMA), uint(mode));
    fields_request(
        OP_CREATE_PAIRED,
        &[
            (8, &schema),
            (1, manifest),
            (4, vgid),
            (3, &mode),
            (5, handle),
        ],
    )
}

/// Update an existing paired recovery policy for a software update (`0x53`).
///
/// Mirrors `bootpolicy_update_paired_recoveryos_local_policy_for_software_update`:
/// tags `8` (schema), `9` (existing paired recovery policy), `1` (target OS manifest),
/// `5` (owner context marker). Reply shares the `(tag 7 policy, tag 6 digest)` format
/// of [`create_paired`].
pub fn update_paired_recovery_su(
    existing_recovery: &[u8],
    manifest: &[u8],
    handle: &[u8],
) -> Vec<u8> {
    let schema = uint(SCHEMA);
    fields_request(
        OP_UPDATE_PAIRED_RECOVERY_SU,
        &[
            (8, &schema),
            (9, existing_recovery),
            (1, manifest),
            (5, handle),
        ],
    )
}

/// Update an existing main LocalPolicy for a software update (`0x4F`).
///
/// Mirrors `bootpolicy_update_local_policy_for_software_update_ex`:
/// tags `8` (schema), `9` (existing main policy), `1` (target OS manifest),
/// `2` (updated paired recovery policy), `5` (owner context marker). Reply shares
/// the `(tag 7 policy, tag 6 digest)` format of [`create_paired`].
pub fn update_local_policy_su(
    existing_main: &[u8],
    manifest: &[u8],
    recovery_policy: &[u8],
    handle: &[u8],
) -> Vec<u8> {
    let schema = uint(SCHEMA);
    fields_request(
        OP_UPDATE_LOCAL_POLICY_SU,
        &[
            (8, &schema),
            (9, existing_main),
            (1, manifest),
            (2, recovery_policy),
            (5, handle),
        ],
    )
}

/// Ask the SEP to check `policy` against `manifest` before it is used.
/// `a` and `b` are the two flags every check we have sent carried (0 and 1).
pub fn check(policy: &[u8], manifest: &[u8], handle: &[u8], a: u64, b: u64) -> Vec<u8> {
    let (schema, a, b) = (uint(SCHEMA), uint(a), uint(b));
    fields_request(
        OP_CHECK,
        &[
            (8, &schema),
            (9, policy),
            (12, manifest),
            (10, &a),
            (11, &b),
            (5, handle),
        ],
    )
}

/// Re-sign one existing policy under the proposed local nonce. Selector 0
/// re-signs it for the local nonce only.
pub fn resign(policy: &[u8], handle: &[u8], selector: u8) -> Result<Vec<u8>, Error> {
    if policy.len() > POLICY_SLOT {
        return Err(too_long("policy"));
    }
    if handle.len() > HANDLE_MAX {
        return Err(too_long("owner handle"));
    }
    let mut r = header(OP_RESIGN);
    r.resize(SECOND_SLOT + 2 + HANDLE_MAX + 6, 0);
    r[0x20..0x22].copy_from_slice(&(policy.len() as u16).to_le_bytes());
    r[0x22] = selector;
    r[0x28..0x28 + policy.len()].copy_from_slice(policy);
    r[SECOND_SLOT..SECOND_SLOT + 2].copy_from_slice(&(handle.len() as u16).to_le_bytes());
    r[SECOND_SLOT + 2..SECOND_SLOT + 2 + handle.len()].copy_from_slice(handle);
    Ok(r)
}

/// Read one named 48-byte digest (`nsih`, ...) out of a signed policy, or
/// the policy's own digest when `tag` is `None`.
pub fn policy_digest(policy: &[u8], tag: Option<&[u8; 4]>) -> Result<Vec<u8>, Error> {
    if policy.len() > POLICY_SLOT {
        return Err(too_long("policy"));
    }
    let mut r = header(OP_POLICY_DIGEST);
    r.resize(SECOND_SLOT + 8, 0);
    r[0x20..0x28].copy_from_slice(&(policy.len() as u64).to_le_bytes());
    r[0x28..0x28 + policy.len()].copy_from_slice(policy);
    if let Some(tag) = tag {
        r[SECOND_SLOT..SECOND_SLOT + 4].copy_from_slice(&u32::from_be_bytes(*tag).to_le_bytes());
    }
    Ok(r)
}

/// Ask whether `recovery` is the paired recovery policy of `main`.
pub fn verify_pairing(main: &[u8], recovery: &[u8]) -> Result<Vec<u8>, Error> {
    if main.len() > POLICY_SLOT || recovery.len() > POLICY_SLOT {
        return Err(too_long("policy"));
    }
    let mut r = header(OP_VERIFY_PAIRING);
    r.resize(HEADER_LEN + 2 * (8 + POLICY_SLOT), 0);
    r[0x20..0x28].copy_from_slice(&(main.len() as u64).to_le_bytes());
    r[0x28..0x28 + main.len()].copy_from_slice(main);
    r[SECOND_SLOT..SECOND_SLOT + 8].copy_from_slice(&(recovery.len() as u64).to_le_bytes());
    r[SECOND_SLOT + 8..SECOND_SLOT + 8 + recovery.len()].copy_from_slice(recovery);
    Ok(r)
}

/// The credential service's request to create an owner context for `uid`,
/// whose handle the boot-policy requests carry once the owner's password has
/// been bound to it.
pub fn credential_context_create(seq: u32, uid: u32) -> Vec<u8> {
    let mut r = vec![0; 0x28];
    r[0..2].copy_from_slice(&1u16.to_le_bytes());
    r[2..4].copy_from_slice(&0x1Cu16.to_le_bytes());
    r[4..8].copy_from_slice(&seq.to_le_bytes());
    r[0x0C..0x10].copy_from_slice(&uid.to_le_bytes());
    r[0x1C..0x20].copy_from_slice(b"DRCS");
    r[0x20..0x22].copy_from_slice(&0x24u16.to_le_bytes());
    r[0x22..0x24].copy_from_slice(&0x0200u16.to_le_bytes());
    r[0x24..0x28].copy_from_slice(&uid.to_le_bytes());
    r
}

/// Where a request carries the owner context, the caller puts these bytes;
/// the kernel's `/dev/sep-pnon` swaps in the context it holds after the
/// owner proof, which never leaves the kernel. Only the context field of a
/// create, check or re-sign may hold it.
pub const OWNER_MARKER: &[u8; 16] = b"aurora-owner-ctx";

/// The largest reply the endpoint delivers; `/dev/sep-pnon` wants a reply
/// buffer at least this big before it sends anything.
pub const REPLY_MAX: usize = 5 * POLICY_SLOT;

/// A boot-policy reply: its result code and the bytes after the header.
#[derive(Debug, PartialEq, Eq)]
pub struct Reply<'a> {
    pub result: u32,
    pub body: &'a [u8],
}

pub fn parse_reply(rep: &[u8]) -> Result<Reply<'_>, Error> {
    if rep.len() < HEADER_LEN || &rep[..4] != REPLY_MAGIC {
        return Err(Error::Verify("not a boot-policy reply".into()));
    }
    let result = u32::from_le_bytes(rep[4..8].try_into().unwrap());
    Ok(Reply {
        result,
        body: &rep[HEADER_LEN..],
    })
}

fn ok_reply(rep: &[u8]) -> Result<&[u8], Error> {
    let r = parse_reply(rep)?;
    if r.result != 0 {
        return Err(Error::Refused(format!(
            "the SEP answered result {:#x}",
            r.result
        )));
    }
    Ok(r.body)
}

/// The policy in a re-sign reply.
pub fn resigned_policy(rep: &[u8]) -> Result<&[u8], Error> {
    let body = ok_reply(rep)?;
    let short = || Error::Verify("re-sign reply too short".into());
    let n = u16::from_le_bytes(body.get(..2).ok_or_else(short)?.try_into().unwrap()) as usize;
    if n == 0 {
        return Err(Error::Verify("re-sign reply holds no policy".into()));
    }
    body.get(2..2 + n).ok_or_else(short)
}

/// The signed policy (tag 7) and its 48-byte digest (tag 6) in a
/// [`create_paired`] reply, whose body is a run of fields like the
/// request's.
pub fn created_policy(rep: &[u8]) -> Result<(&[u8], &[u8]), Error> {
    let body = ok_reply(rep)?;
    let bad = || Error::Verify("create reply: malformed fields".into());
    let n = u32::from_le_bytes(body.get(..4).ok_or_else(bad)?.try_into().unwrap()) as usize;
    let mut fields = body.get(4..4 + n).ok_or_else(bad)?;
    let (mut policy, mut digest) = (None, None);
    while !fields.is_empty() {
        let tag = fields[0];
        if tag & 0xe0 != 0x80 {
            return Err(bad());
        }
        let first = *fields.get(1).ok_or_else(bad)? as usize;
        let (len, at) = if first < 0x80 {
            (first, 2)
        } else {
            let k = first & 0x7f;
            let b = fields.get(2..2 + k).filter(|_| k <= 4).ok_or_else(bad)?;
            (b.iter().fold(0, |a, &x| a << 8 | x as usize), 2 + k)
        };
        let value = fields.get(at..at + len).ok_or_else(bad)?;
        match tag & 0x1f {
            6 => digest = Some(value),
            7 => policy = Some(value),
            _ => {}
        }
        fields = &fields[at + len..];
    }
    match (policy, digest) {
        (Some(p), Some(d)) if !p.is_empty() && d.len() == 48 => Ok((p, d)),
        _ => Err(bad()),
    }
}

/// The answer to [`verify_pairing`].
pub fn paired(rep: &[u8]) -> Result<bool, Error> {
    let body = ok_reply(rep)?;
    match body.first() {
        Some(0) => Ok(false),
        Some(1) => Ok(true),
        _ => Err(Error::Verify("pairing reply has no answer".into())),
    }
}

/// Carries one request to the SEP's boot-policy endpoint and returns the
/// reply.
pub trait Transport {
    fn exchange(&mut self, request: &[u8]) -> Result<Vec<u8>, Error>;
}

/// An open local-policy nonce transaction. Dropped without [`commit`], it
/// sends a reset, so the nonces in force are left as they were.
///
/// [`commit`]: NonceTransaction::commit
pub struct NonceTransaction<'t, T: Transport> {
    transport: &'t mut T,
    handle: Vec<u8>,
    open: bool,
}

impl<'t, T: Transport> NonceTransaction<'t, T> {
    pub fn begin(transport: &'t mut T, handle: &[u8]) -> Result<Self, Error> {
        let req = begin_local(handle)?;
        ok_reply(&transport.exchange(&req)?)?;
        Ok(NonceTransaction {
            transport,
            handle: handle.to_vec(),
            open: true,
        })
    }

    /// Send a request inside the transaction; a non-zero result is an error.
    pub fn call(&mut self, request: &[u8]) -> Result<Vec<u8>, Error> {
        let rep = self.transport.exchange(request)?;
        ok_reply(&rep)?;
        Ok(rep)
    }

    pub fn handle(&self) -> &[u8] {
        &self.handle
    }

    /// Make the proposed local nonce the one in force. Irreversible: every
    /// group's re-signed policies must already be durable on iSCPreboot.
    pub fn commit(mut self) -> Result<(), Error> {
        let rep = self.transport.exchange(&commit_local());
        // Whatever the answer, a reset after a commit attempt is wrong: the
        // caller has to read the nonces back to learn what happened.
        self.open = false;
        ok_reply(&rep?).map(drop)
    }

    /// Abandon the transaction now, reporting the SEP's answer.
    pub fn reset(mut self) -> Result<(), Error> {
        self.open = false;
        let req = reset_local(&self.handle)?;
        ok_reply(&self.transport.exchange(&req)?).map(drop)
    }
}

impl<T: Transport> Drop for NonceTransaction<'_, T> {
    fn drop(&mut self) {
        if self.open
            && let Ok(req) = reset_local(&self.handle)
        {
            let _ = self.transport.exchange(&req);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn op(r: &[u8]) -> u32 {
        assert_eq!(&r[..4], REQUEST_MAGIC);
        u32::from_le_bytes(r[4..8].try_into().unwrap())
    }

    /// Split a fields request back into (tag, value) pairs.
    fn fields(r: &[u8]) -> Vec<(u8, Vec<u8>)> {
        let n = u32::from_le_bytes(r[0x20..0x24].try_into().unwrap()) as usize;
        assert_eq!(r.len(), 0x24 + n);
        let (mut i, mut out) = (0x24, Vec::new());
        while i < r.len() {
            let tag = r[i] & 0x1f;
            assert_eq!(r[i] & 0xe0, 0x80);
            let mut len = r[i + 1] as usize;
            i += 2;
            if len & 0x80 != 0 {
                let k = len & 0x7f;
                len = r[i..i + k].iter().fold(0, |a, &b| a << 8 | b as usize);
                i += k;
            }
            out.push((tag, r[i..i + len].to_vec()));
            i += len;
        }
        out
    }

    #[test]
    fn reads_are_bare_headers() {
        for (what, code) in [
            (Read::ProposedLocal, 0x0B),
            (Read::ProposedRecovery, 0x0D),
            (Read::BlessedLocal, 0x0E),
            (Read::BlessedRemote, 0x0F),
            (Read::BlessedRecovery, 0x10),
            (Read::State, 0x2D),
            (Read::BootMode, 0x3E),
        ] {
            let r = read(what);
            assert_eq!(r.len(), HEADER_LEN);
            assert_eq!(op(&r), code);
            assert!(r[8..].iter().all(|&b| b == 0));
        }
    }

    #[test]
    fn transaction_frames() {
        let h = [0xAB; 0x40];
        let b = begin_local(&h).unwrap();
        assert_eq!((b.len(), op(&b)), (0x124, 2));
        assert_eq!(&b[0x20..0x22], &[0x40, 0]);
        assert_eq!(&b[0x22..0x62], &h);
        assert!(b[0x62..].iter().all(|&x| x == 0));
        assert_eq!(op(&reset_local(&h).unwrap()), 4);
        let c = commit_local();
        assert_eq!((c.len(), op(&c)), (0x124, 3));
        assert!(c[8..].iter().all(|&x| x == 0));
        assert!(begin_local(&[0; HANDLE_MAX + 1]).is_err());
        assert!(begin_local(&[0; HANDLE_MAX]).is_ok());
    }

    #[test]
    fn create_paired_fields() {
        let manifest = vec![0x5A; 0x1234];
        let vgid = [7; 16];
        let r = create_paired(&manifest, &vgid, b"handle", RECOVERY_MODE);
        assert_eq!(op(&r), 0x52);
        assert_eq!(
            fields(&r),
            vec![
                (8, vec![1]),
                (1, manifest.clone()),
                (4, vgid.to_vec()),
                (3, vec![2]),
                (5, b"handle".to_vec()),
            ]
        );
        // A 0x1234-byte value takes a two-byte long-form length.
        assert_eq!(&r[0x27..0x2B], &[0x81, 0x82, 0x12, 0x34]);
    }

    #[test]
    fn update_su_fields() {
        let ur = update_paired_recovery_su(b"oldrec", b"man", b"h");
        assert_eq!(op(&ur), 0x53);
        assert_eq!(
            fields(&ur),
            vec![
                (8, vec![1]),
                (9, b"oldrec".to_vec()),
                (1, b"man".to_vec()),
                (5, b"h".to_vec()),
            ]
        );
        let ul = update_local_policy_su(b"oldmain", b"man", b"newrec", b"h");
        assert_eq!(op(&ul), 0x4F);
        assert_eq!(
            fields(&ul),
            vec![
                (8, vec![1]),
                (9, b"oldmain".to_vec()),
                (1, b"man".to_vec()),
                (2, b"newrec".to_vec()),
                (5, b"h".to_vec()),
            ]
        );
    }

    #[test]
    fn check_fields() {
        let r = check(b"pol", b"man", b"h", 0, 1);
        assert_eq!(op(&r), 0x50);
        assert_eq!(
            fields(&r),
            vec![
                (8, vec![1]),
                (9, b"pol".to_vec()),
                (12, b"man".to_vec()),
                (10, vec![0]),
                (11, vec![1]),
                (5, b"h".to_vec()),
            ]
        );
    }

    #[test]
    fn integers_are_minimal() {
        assert_eq!(uint(0), [0]);
        assert_eq!(uint(0x80), [0x80]);
        assert_eq!(uint(0x1_0000), [1, 0, 0]);
        let mut v = Vec::new();
        der_len(0x7f, &mut v);
        der_len(0x80, &mut v);
        der_len(0x1_0000, &mut v);
        assert_eq!(v, [0x7f, 0x81, 0x80, 0x83, 1, 0, 0]);
    }

    #[test]
    fn resign_layout() {
        let policy = vec![0x11; 0x300];
        let r = resign(&policy, b"hh", 0).unwrap();
        assert_eq!((op(&r), r.len()), (0x13, 0x4130));
        assert_eq!(&r[0x20..0x28], &[0x00, 0x03, 0, 0, 0, 0, 0, 0]);
        assert_eq!(&r[0x28..0x328], &policy[..]);
        assert_eq!(&r[0x4028..0x402C], &[2, 0, b'h', b'h']);
        assert!(resign(&[0; POLICY_SLOT + 1], b"", 0).is_err());
    }

    #[test]
    fn digest_layout() {
        let r = policy_digest(b"abc", Some(b"nsih")).unwrap();
        assert_eq!((op(&r), r.len()), (0x3D, 0x4030));
        assert_eq!(&r[0x20..0x2B], &[3, 0, 0, 0, 0, 0, 0, 0, b'a', b'b', b'c']);
        assert_eq!(&r[0x4028..0x402C], b"hisn");
        let bare = policy_digest(b"abc", None).unwrap();
        assert!(bare[0x4028..].iter().all(|&b| b == 0));
    }

    #[test]
    fn pairing_layout() {
        let r = verify_pairing(b"main", b"rec").unwrap();
        assert_eq!((op(&r), r.len()), (0x44, 0x8030));
        assert_eq!(
            &r[0x20..0x2C],
            &[4, 0, 0, 0, 0, 0, 0, 0, b'm', b'a', b'i', b'n']
        );
        assert_eq!(
            &r[0x4028..0x4033],
            &[3, 0, 0, 0, 0, 0, 0, 0, b'r', b'e', b'c']
        );
    }

    #[test]
    fn credential_context() {
        let r = credential_context_create(9, 501);
        assert_eq!(r.len(), 0x28);
        assert_eq!(&r[..8], &[1, 0, 0x1C, 0, 9, 0, 0, 0]);
        assert_eq!(&r[0x0C..0x10], &501u32.to_le_bytes());
        assert_eq!(
            &r[0x1C..0x28],
            &[b'D', b'R', b'C', b'S', 0x24, 0, 0, 2, 0xF5, 1, 0, 0]
        );
    }

    fn reply(result: u32, body: &[u8]) -> Vec<u8> {
        let mut r = vec![0; HEADER_LEN];
        r[..4].copy_from_slice(REPLY_MAGIC);
        r[4..8].copy_from_slice(&result.to_le_bytes());
        r.extend_from_slice(body);
        r
    }

    #[test]
    fn created_policy_fields() {
        let policy = vec![0x30; 0x300];
        let digest = [9u8; 48];
        let mut body = vec![0x86, 48];
        body.extend_from_slice(&digest);
        body.extend_from_slice(&[0x87, 0x82, 0x03, 0x00]);
        body.extend_from_slice(&policy);
        let mut fields = (body.len() as u32).to_le_bytes().to_vec();
        fields.extend_from_slice(&body);
        let rep = reply(0, &fields);
        let (p, d) = created_policy(&rep).unwrap();
        assert_eq!((p, d), (&policy[..], &digest[..]));
        // Truncated, missing the digest, or refused.
        assert!(created_policy(&reply(0, &fields[..fields.len() - 1])).is_err());
        let mut no_digest = 4u32.to_le_bytes().to_vec();
        no_digest.extend_from_slice(&[0x87, 2, 1, 2]);
        assert!(created_policy(&reply(0, &no_digest)).is_err());
        // An empty policy is not a signed one.
        let mut empty = vec![0x86, 48];
        empty.extend_from_slice(&digest);
        empty.extend_from_slice(&[0x87, 0]);
        let mut empty_fields = (empty.len() as u32).to_le_bytes().to_vec();
        empty_fields.extend_from_slice(&empty);
        assert!(created_policy(&reply(0, &empty_fields)).is_err());
        assert!(matches!(
            created_policy(&reply(11, &fields)),
            Err(Error::Refused(_))
        ));
    }

    #[test]
    fn owner_marker_is_the_last_field_of_a_create() {
        // The kernel takes the marker only as the 16-byte tag-5 field that
        // ends a create or check, or in a re-sign's context slot.
        let r = create_paired(b"m", &[0; 16], OWNER_MARKER, RECOVERY_MODE);
        assert_eq!(&r[r.len() - 18..r.len() - 16], &[0x85, 16]);
        assert_eq!(&r[r.len() - 16..], OWNER_MARKER);
        let c = check(b"p", b"m", OWNER_MARKER, 0, 1);
        assert_eq!(
            &c[c.len() - 18..],
            &[&[0x85, 16][..], OWNER_MARKER].concat()[..]
        );
        let s = resign(b"p", OWNER_MARKER, 0).unwrap();
        assert_eq!(
            &s[0x4028..0x403A],
            &[&[16, 0][..], OWNER_MARKER].concat()[..]
        );
        let ur = update_paired_recovery_su(b"rec", b"man", OWNER_MARKER);
        assert_eq!(op(&ur), 0x53);
        assert_eq!(
            &ur[ur.len() - 18..],
            &[&[0x85, 16][..], OWNER_MARKER].concat()[..]
        );
        let ul = update_local_policy_su(b"main", b"man", b"rec2", OWNER_MARKER);
        assert_eq!(op(&ul), 0x4F);
        assert_eq!(
            &ul[ul.len() - 18..],
            &[&[0x85, 16][..], OWNER_MARKER].concat()[..]
        );
        // The largest reply, a re-sign's, fits the buffer the kernel wants.
        const { assert!(REPLY_MAX >= 0x4024) };
    }

    #[test]
    fn replies() {
        assert_eq!(
            resigned_policy(&reply(0, &[3, 0, 1, 2, 3, 9])).unwrap(),
            &[1, 2, 3]
        );
        assert!(resigned_policy(&reply(0, &[9, 0, 1])).is_err());
        assert!(resigned_policy(&reply(0, &[0, 0])).is_err());
        assert!(matches!(
            resigned_policy(&reply(17, &[0, 0])),
            Err(Error::Refused(_))
        ));
        assert!(paired(&reply(0, &[1])).unwrap());
        assert!(!paired(&reply(0, &[0])).unwrap());
        assert!(paired(&reply(0, &[2])).is_err());
        assert!(parse_reply(b"hcPB").is_err());
    }

    /// A SEP stand-in that records each request's operation.
    struct Fake {
        ops: Vec<u32>,
        result: u32,
    }

    impl Transport for Fake {
        fn exchange(&mut self, request: &[u8]) -> Result<Vec<u8>, Error> {
            self.ops.push(op(request));
            Ok(reply(self.result, &[]))
        }
    }

    #[test]
    fn dropped_transaction_resets() {
        let mut sep = Fake {
            ops: vec![],
            result: 0,
        };
        {
            let mut t = NonceTransaction::begin(&mut sep, b"h").unwrap();
            t.call(&read(Read::ProposedLocal)).unwrap();
        }
        assert_eq!(sep.ops, [2, 0x0B, 4]);
    }

    #[test]
    fn committed_transaction_does_not_reset() {
        let mut sep = Fake {
            ops: vec![],
            result: 0,
        };
        NonceTransaction::begin(&mut sep, b"h")
            .unwrap()
            .commit()
            .unwrap();
        assert_eq!(sep.ops, [2, 3]);
        // A refused commit is reported and still not followed by a reset.
        let mut sep = Fake {
            ops: vec![],
            result: 0,
        };
        let t = NonceTransaction::begin(&mut sep, b"h").unwrap();
        t.transport.result = 11;
        assert!(t.commit().is_err());
        assert_eq!(sep.ops, [2, 3]);
    }

    #[test]
    fn explicit_reset_carries_the_handle() {
        let mut sep = Fake {
            ops: vec![],
            result: 0,
        };
        let t = NonceTransaction::begin(&mut sep, b"owner").unwrap();
        assert_eq!(t.handle(), b"owner");
        t.reset().unwrap();
        assert_eq!(sep.ops, [2, 4]);
    }

    #[test]
    fn refused_begin_opens_nothing() {
        let mut sep = Fake {
            ops: vec![],
            result: 17,
        };
        assert!(NonceTransaction::begin(&mut sep, b"h").is_err());
        assert_eq!(sep.ops, [2]);
    }
}
