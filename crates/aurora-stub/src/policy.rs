// SPDX-License-Identifier: MIT OR GPL-2.0-only
//! `aurora-stub policy`: create a new stub's first LocalPolicy from Linux, as
//! macOS's `bless` does, so the stub's own recoveryOS (1TR) is left with only
//! Permissive Security and the Stage 1 enrollment.
//!
//! The Secure Enclave signs the policy. It needs the Mac owner's password
//! (the owner proof), and signing a new group moves the local-policy nonce
//! every group's policies are bound to, so every existing group is re-signed
//! too. In order:
//!
//! 1. plan (reads only): the nonces in force; every group on iSCPreboot whose
//!    policy pair matches the nonce in force, and that the enclave pairs it.
//! 2. txn: owner proof; open a nonce transaction; the enclave creates the new
//!    group's paired recovery policy and re-signs it and every existing
//!    group's policies under the proposed nonce, checking each. The
//!    transaction is reset after this phase.
//! 3. write: the new generation goes onto iSCPreboot beside the one in force,
//!    in one transaction, is read back, and every pair is checked by the
//!    enclave. The files are removed and the transaction reset after this
//!    phase.
//! 4. commit: the proposed nonce is committed and read back; iBoot then loads
//!    the new generation. Irreversible: a commit whose outcome is unknown
//!    leaves everything as it is for a person to look at.
//!
//! Nothing here sets a startup volume: the new stub is booted once from the
//! boot picker before anything makes it the default.

use std::collections::BTreeMap;

use crate::bootpolicy::{
    self, NonceTransaction, OWNER_MARKER, RECOVERY_MODE, Read, Transport, check, create_paired,
    created_policy, paired, parse_reply, resign, resigned_policy, update_local_policy_su,
    update_paired_recovery_su, verify_pairing,
};
use crate::error::{Error, Result, refuse};
use crate::hash::{hex_upper, sha384};
use crate::image4::{Img4, Manifest};
use crate::iscp::{self, APTICKET, Isc, Part};

/// How far a run goes.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Phase {
    Plan,
    Txn,
    Write,
    Commit,
}

impl Phase {
    pub fn parse(s: &str) -> Option<Self> {
        match s {
            "plan" => Some(Phase::Plan),
            "txn" => Some(Phase::Txn),
            "write" => Some(Phase::Write),
            "commit" => Some(Phase::Commit),
            _ => None,
        }
    }
}

/// The enclave as this command needs it: requests, and the owner proof.
pub trait Enclave: Transport {
    /// `Ok(0)` when the enclave accepted the password; else its status.
    fn owner_proof(
        &mut self,
        password: &[u8],
        unlock: &[u8],
        volume_key: &[u8],
        uid: u32,
    ) -> Result<i32>;
}

impl Enclave for crate::sepdev::SepPnon {
    fn owner_proof(
        &mut self,
        password: &[u8],
        unlock: &[u8],
        volume_key: &[u8],
        uid: u32,
    ) -> Result<i32> {
        crate::sepdev::SepPnon::owner_proof(self, password, unlock, volume_key, uid)
    }
}

pub struct Inputs<'a> {
    /// The new stub's volume group.
    pub vgid: [u8; 16],
    /// The new stub's personalized manifest (its global ticket).
    pub manifest: &'a [u8],
    /// The owner's unlock record and the wrapped key of their volume.
    pub unlock: &'a [u8],
    pub volume_key: &'a [u8],
    pub password: &'a [u8],
    /// The session uid the owner's context is made for.
    pub uid: u32,
}

/// One group's policies: main, recovery and, if it has one, the custom
/// kernel's manifest (which is copied, not re-signed).
#[derive(Clone)]
struct Pair {
    main: Vec<u8>,
    recovery: Vec<u8>,
    fuos: Option<Vec<u8>>,
}

/// One group's active generation during `policy-update`, where sibling
/// groups (such as a recovery-only or un-enrolled stub) may carry only a
/// `.recovery.img4` policy.
#[derive(Clone)]
struct GroupPolicies {
    main: Option<Vec<u8>>,
    recovery: Vec<u8>,
    fuos: Option<Vec<u8>>,
}

fn body(rep: &[u8]) -> Result<Vec<u8>> {
    let r = parse_reply(rep)?;
    if r.result != 0 {
        refuse!("the enclave answered result {:#x}", r.result);
    }
    Ok(r.body.to_vec())
}

fn digest(rep: &[u8]) -> Result<[u8; 48]> {
    body(rep)?
        .get(..48)
        .and_then(|d| d.try_into().ok())
        .ok_or_else(|| Error::Verify("a nonce reply without its digest".into()))
}

/// Groups are named in messages by their place on iSCPreboot, never by UUID.
fn nth<V>(old: &BTreeMap<[u8; 16], V>, vg: &[u8; 16]) -> String {
    let n = old.keys().position(|k| k == vg).map_or(0, |n| n + 1);
    format!("group #{n}")
}

/// Check a policy in force, then re-sign it under the proposed nonce.
fn check_and_resign<E: Enclave>(
    txn: &mut NonceTransaction<'_, E>,
    policy: &[u8],
    tick: &[u8],
) -> Result<Vec<u8>> {
    txn.call(&check(policy, tick, OWNER_MARKER, 0, 1))?;
    let r = txn.call(&resign(policy, OWNER_MARKER, 0)?)?;
    Ok(resigned_policy(&r)?.to_vec())
}

/// Ends the transaction after `e`, reporting a reset that failed with it.
fn abort<E: Enclave>(txn: NonceTransaction<'_, E>, e: Error) -> Error {
    match txn.reset() {
        Ok(()) => e,
        Err(r) => Error::Verify(format!(
            "{e}; and the nonce transaction could not be reset ({r}): reset it before anything else"
        )),
    }
}

/// Removes what a write put on iSCPreboot and resets the transaction; any
/// part that fails is an error naming what is left to undo.
fn clean_up<E: Enclave>(
    isc: &mut Isc,
    undo: &[String],
    txn: NonceTransaction<'_, E>,
) -> Result<()> {
    let files = isc.remove(undo);
    let reset = txn.reset();
    match (files, reset) {
        (Ok(()), Ok(())) => Ok(()),
        (f, r) => Err(Error::Verify(format!(
            "cleanup incomplete: new generation on iSCPreboot {}; nonce transaction {}",
            if f.is_ok() {
                "removed"
            } else {
                "NOT removed, remove it by hand"
            },
            if r.is_ok() {
                "reset"
            } else {
                "NOT reset, reset it before anything else"
            },
        ))),
    }
}

/// Run the steps up to `phase`. `log` gets one line per step, with no nonce,
/// key or identifier values.
pub fn run<E: Enclave>(
    sep: &mut E,
    isc: &mut Isc,
    inp: &Inputs<'_>,
    phase: Phase,
    log: &mut dyn FnMut(&str),
) -> Result<()> {
    // ---- plan ----
    let mode = body(&sep.exchange(&bootpolicy::read(Read::BootMode))?)?;
    let blessed = digest(&sep.exchange(&bootpolicy::read(Read::BlessedLocal))?)?;
    let bl = hex_upper(&blessed);
    let listing = isc.listing()?;
    if listing.contains_key(&inp.vgid) {
        refuse!("the stub's volume group already has LocalPolicy files on iSCPreboot");
    }
    let mut old: BTreeMap<[u8; 16], Pair> = BTreeMap::new();
    for (vg, gens) in &listing {
        let Some(parts) = gens.get(&bl) else {
            continue;
        };
        if !(parts.contains(&Part::Main) && parts.contains(&Part::Recovery)) {
            refuse!("a group has an incomplete generation in force; look at it by hand");
        }
        old.insert(
            *vg,
            Pair {
                main: isc.read(&iscp::path(vg, &bl, Part::Main))?,
                recovery: isc.read(&iscp::path(vg, &bl, Part::Recovery))?,
                fuos: isc.read_optional(&iscp::path(vg, &bl, Part::Fuos))?,
            },
        );
    }
    for (vg, p) in &old {
        if !paired(&sep.exchange(&verify_pairing(&p.main, &p.recovery)?)?)? {
            refuse!(
                "{}'s policies in force do not pair; look at it by hand",
                nth(&old, vg)
            );
        }
    }
    if old.is_empty() {
        refuse!("no group on iSCPreboot has policies for the nonce in force");
    }
    log(&format!(
        "plan: boot mode {}, {} groups on iSCPreboot, {} in force and paired",
        mode.first().copied().unwrap_or(0xff),
        listing.len(),
        old.len()
    ));
    if phase == Phase::Plan {
        return Ok(());
    }

    // ---- txn ----
    if !matches!(mode.first(), Some(0 | 1)) {
        refuse!("the Mac did not boot normally (boot mode {mode:02x?})");
    }
    let tick = isc.read(APTICKET)?;
    verify_owner(sep, inp.password, inp.unlock, inp.volume_key, inp.uid)?;
    log("owner proof accepted");
    let mut txn = NonceTransaction::begin(sep, b"")?;
    // Every failure from here on ends the transaction and says if that failed.
    macro_rules! t {
        ($e:expr) => {
            match $e {
                Ok(v) => v,
                Err(e) => return Err(abort(txn, e)),
            }
        };
    }
    let proposed = t!(txn
        .call(&bootpolicy::read(Read::ProposedLocal))
        .and_then(|r| digest(&r)));
    if proposed == blessed {
        return Err(abort(
            txn,
            Error::Refused("the proposed nonce equals the one in force".into()),
        ));
    }
    let ph = hex_upper(&proposed);
    let rep = t!(txn.call(&create_paired(
        inp.manifest,
        &inp.vgid,
        OWNER_MARKER,
        RECOVERY_MODE
    )));
    let r0 = t!(created_policy(&rep).map(|(p, _)| p.to_vec()));
    let fresh = t!(resign(&r0, OWNER_MARKER, 0)
        .and_then(|r| txn.call(&r))
        .and_then(|r| resigned_policy(&r).map(<[u8]>::to_vec)));
    t!(txn.call(&check(&fresh, &tick, OWNER_MARKER, 0, 1)));
    log(&format!(
        "txn: new group's recovery policy {} B, re-signed and checked",
        fresh.len()
    ));
    let mut new: BTreeMap<[u8; 16], Pair> = BTreeMap::new();
    for (vg, p) in &old {
        let m1 = t!(check_and_resign(&mut txn, &p.main, &tick));
        let r1 = t!(check_and_resign(&mut txn, &p.recovery, &tick));
        t!(txn.call(&check(&r1, &tick, OWNER_MARKER, 0, 1)));
        t!(txn.call(&check(&m1, &tick, OWNER_MARKER, 0, 1)));
        if m1 == p.main || r1 == p.recovery {
            let e = Error::Refused(format!(
                "re-signing {} returned the old policy",
                nth(&old, vg)
            ));
            return Err(abort(txn, e));
        }
        new.insert(
            *vg,
            Pair {
                main: m1,
                recovery: r1,
                fuos: p.fuos.clone(),
            },
        );
    }
    log(&format!("txn: {} groups re-signed and checked", new.len()));
    if phase == Phase::Txn {
        txn.reset().map_err(|e| {
            Error::Verify(format!(
                "the nonce transaction could not be reset ({e}): reset it before anything else"
            ))
        })?;
        log("txn: the transaction is reset");
        return Ok(());
    }

    // ---- write ----
    for (vg, p) in &old {
        let same = (|| -> Result<bool> {
            Ok(isc.read(&iscp::path(vg, &bl, Part::Main))? == p.main
                && isc.read(&iscp::path(vg, &bl, Part::Recovery))? == p.recovery
                && isc.read_optional(&iscp::path(vg, &bl, Part::Fuos))? == p.fuos)
        })();
        match same {
            Ok(true) => {}
            Ok(false) => {
                let e = Error::Refused(format!(
                    "{}'s policies changed since the plan",
                    nth(&old, vg)
                ));
                return Err(abort(txn, e));
            }
            Err(e) => return Err(abort(txn, e)),
        }
    }
    let mut files = Vec::new();
    for (vg, p) in &new {
        files.push((iscp::path(vg, &ph, Part::Main), p.main.clone()));
        files.push((iscp::path(vg, &ph, Part::Recovery), p.recovery.clone()));
        if let Some(f) = &p.fuos {
            files.push((iscp::path(vg, &ph, Part::Fuos), f.clone()));
        }
    }
    files.push((iscp::path(&inp.vgid, &ph, Part::Recovery), fresh.clone()));
    // One transaction: if it fails, nothing of it landed.
    let undo = t!(isc.write_new(&files));
    let checked = (|| -> Result<()> {
        for (path, bytes) in &files {
            if &isc.read(path)? != bytes {
                return Err(Error::Verify(
                    "a new policy file read back different".into(),
                ));
            }
        }
        for vg in new.keys() {
            let (m, r) = (
                isc.read(&iscp::path(vg, &ph, Part::Main))?,
                isc.read(&iscp::path(vg, &ph, Part::Recovery))?,
            );
            if !paired(&txn.call(&verify_pairing(&m, &r)?)?)? {
                return Err(Error::Refused(format!(
                    "{}'s new pair does not pair",
                    nth(&old, vg)
                )));
            }
        }
        Ok(())
    })();
    if let Err(e) = checked {
        return Err(match clean_up(isc, &undo, txn) {
            Ok(()) => e,
            Err(c) => Error::Verify(format!("{e}; {c}")),
        });
    }
    log(&format!(
        "write: {} files read back; every new pair pairs",
        files.len()
    ));
    if phase == Phase::Write {
        clean_up(isc, &undo, txn)?;
        log("write: the new generation is removed and the transaction reset");
        return Ok(());
    }

    // ---- commit ----
    let same = txn
        .call(&bootpolicy::read(Read::ProposedLocal))
        .and_then(|r| digest(&r));
    if !matches!(&same, Ok(p) if *p == proposed) {
        let e = same
            .err()
            .unwrap_or_else(|| Error::Refused("the proposed nonce changed under the run".into()));
        return Err(match clean_up(isc, &undo, txn) {
            Ok(()) => e,
            Err(c) => Error::Verify(format!("{e}; {c}")),
        });
    }
    log("commit: sending");
    match txn.commit() {
        Ok(()) => {}
        Err(Error::Refused(why)) => {
            // A definite no: nothing moved. Undo the files and the
            // transaction (a reset sent outside the spent transaction).
            let files = isc.remove(&undo);
            let reset = bootpolicy::reset_local(b"")
                .and_then(|r| sep.exchange(&r))
                .and_then(|r| body(&r));
            return Err(match (files, reset) {
                (Ok(()), Ok(_)) => Error::Refused(format!(
                    "the enclave declined the commit ({why}); nothing changed"
                )),
                (f, r) => Error::Verify(format!(
                    "the enclave declined the commit ({why}); new generation {}; nonce transaction {}",
                    if f.is_ok() {
                        "removed"
                    } else {
                        "NOT removed, remove it by hand"
                    },
                    if r.is_ok() {
                        "reset"
                    } else {
                        "NOT reset, reset it before anything else"
                    },
                )),
            });
        }
        Err(e) => {
            return Err(Error::Verify(format!(
                "the commit's outcome is unknown ({e}): do not reboot; read the nonces back and leave \
                 iSCPreboot as it is"
            )));
        }
    }
    let verified = (|| -> Result<bool> {
        let now = digest(&sep.exchange(&bootpolicy::read(Read::BlessedLocal))?)?;
        let mut all = now == proposed;
        for vg in new.keys() {
            let (m, r) = (
                isc.read(&iscp::path(vg, &ph, Part::Main))?,
                isc.read(&iscp::path(vg, &ph, Part::Recovery))?,
            );
            all &= paired(&sep.exchange(&verify_pairing(&m, &r)?)?)?;
        }
        Ok(all)
    })();
    match verified {
        Ok(true) => {
            log("commit: the new nonce is in force and every group's new pair pairs");
            Ok(())
        }
        Ok(false) => Err(Error::Verify(
            "the commit was sent, but the nonce in force or a new pair does not check out: do not reboot; \
             leave iSCPreboot as it is"
                .into(),
        )),
        Err(e) => Err(Error::Verify(format!(
            "the commit was sent, but checking it failed ({e}): do not reboot; leave iSCPreboot as it is"
        ))),
    }
}

fn parse_policy_manifest(bytes: &[u8]) -> Option<Manifest> {
    Img4::parse(bytes)
        .ok()
        .and_then(|img| Manifest::parse(img.im4m).ok())
        .or_else(|| Manifest::parse(bytes).ok())
}

fn policy_bool(m: &Manifest, tag: &str) -> String {
    match m.property(tag).and_then(|v| v.bool()) {
        Some(true) => "true".into(),
        Some(false) => "false".into(),
        None => m
            .property(tag)
            .map(|v| format!("{v}"))
            .unwrap_or_else(|| "absent".into()),
    }
}

fn policy_love(m: &Manifest) -> String {
    m.property("love")
        .map(|v| format!("{v}"))
        .unwrap_or_else(|| "absent".into())
}

fn policy_coih(m: &Manifest) -> Option<Vec<u8>> {
    m.property("coih").and_then(|v| v.bytes()).map(<[u8]>::to_vec)
}

fn policy_nsih(m: &Manifest) -> Option<Vec<u8>> {
    m.property("nsih").and_then(|v| v.bytes()).map(<[u8]>::to_vec)
}

/// Zero-sized capability token proving [`verify_owner`] succeeded on the enclave.
pub struct OwnerProof(());

/// Verify the Mac owner's password with SEP before performing disk mutations.
pub fn verify_owner<E: Enclave>(
    sep: &mut E,
    password: &[u8],
    unlock: &[u8],
    volume_key: &[u8],
    uid: u32,
) -> Result<OwnerProof> {
    let status = sep.owner_proof(password, unlock, volume_key, uid)?;
    if status != 0 {
        refuse!("the enclave refused the owner's password (status {status}); nothing begun");
    }
    Ok(OwnerProof(()))
}

/// Update an existing volume group's LocalPolicy pair (`0x53` + `0x4F`) for a new
/// OS firmware manifest `inp.manifest`, preserving existing policy attributes (`coih`,
/// `smb0`, `smb1`, `sip2`, and `.fuos.im4m`) while re-signing every other group.
pub fn run_update<E: Enclave>(
    sep: &mut E,
    isc: &mut Isc,
    inp: &Inputs<'_>,
    phase: Phase,
    log: &mut dyn FnMut(&str),
) -> Result<()> {
    run_update_inner(sep, isc, inp, phase, None, log)
}

/// Variant of [`run_update`] bound by [`OwnerProof`] for callers that verified
/// owner credentials before APFS staging mutations.
pub fn run_update_preproved<E: Enclave>(
    sep: &mut E,
    isc: &mut Isc,
    inp: &Inputs<'_>,
    phase: Phase,
    proof: &OwnerProof,
    log: &mut dyn FnMut(&str),
) -> Result<()> {
    run_update_inner(sep, isc, inp, phase, Some(proof), log)
}

fn run_update_inner<E: Enclave>(
    sep: &mut E,
    isc: &mut Isc,
    inp: &Inputs<'_>,
    phase: Phase,
    owner_proof: Option<&OwnerProof>,
    log: &mut dyn FnMut(&str),
) -> Result<()> {
    // ---- plan ----
    let mode = body(&sep.exchange(&bootpolicy::read(Read::BootMode))?)?;
    let blessed = digest(&sep.exchange(&bootpolicy::read(Read::BlessedLocal))?)?;
    let bl = hex_upper(&blessed);
    let listing = isc.listing()?;
    let mut old: BTreeMap<[u8; 16], GroupPolicies> = BTreeMap::new();
    for (vg, gens) in &listing {
        let Some(parts) = gens.get(&bl) else {
            continue;
        };
        if !parts.contains(&Part::Recovery) {
            refuse!("a group has an incomplete generation in force; look at it by hand");
        }
        let main = if parts.contains(&Part::Main) {
            Some(isc.read(&iscp::path(vg, &bl, Part::Main))?)
        } else {
            if parts.contains(&Part::Fuos) {
                refuse!("a group has an incomplete generation in force; look at it by hand");
            }
            None
        };
        let fuos = if main.is_some() {
            isc.read_optional(&iscp::path(vg, &bl, Part::Fuos))?
        } else {
            None
        };
        old.insert(
            *vg,
            GroupPolicies {
                main,
                recovery: isc.read(&iscp::path(vg, &bl, Part::Recovery))?,
                fuos,
            },
        );
    }
    let Some(target) = old.get(&inp.vgid).cloned() else {
        refuse!("the stub's volume group has no LocalPolicy generation in force on iSCPreboot");
    };
    let Some(target_main) = target.main.clone() else {
        refuse!("the stub's volume group has no main LocalPolicy in force on iSCPreboot");
    };
    let mut paired_count = 0usize;
    let mut rec_only_count = 0usize;
    for (vg, p) in &old {
        if let Some(m) = &p.main {
            if !paired(&sep.exchange(&verify_pairing(m, &p.recovery)?)?)? {
                refuse!(
                    "{}'s policies in force do not pair; look at it by hand",
                    nth(&old, vg)
                );
            }
            paired_count += 1;
        } else {
            rec_only_count += 1;
        }
    }
    let target_main_m = parse_policy_manifest(&target_main);
    let target_rec_m = parse_policy_manifest(&target.recovery);
    let old_coih = target_main_m.as_ref().and_then(policy_coih);
    let manifest_sha = sha384(inp.manifest);
    let target_manifest_parsed = Manifest::parse(inp.manifest).ok();
    if let (Some(main_m), Some(target_m)) = (&target_main_m, &target_manifest_parsed)
        && main_m.property("smb0").and_then(|v| v.bool()) == Some(true)
        && (target_m.property("ECID").is_some() || target_m.property("BNCH").is_some())
    {
        refuse!(
            "refusing personalized manifest (ECID/BNCH present) for Permissive Security LocalPolicy; use the offline global manifest (apticket.<device_class>.im4m)"
        );
    }
    let target_love = target_manifest_parsed
        .as_ref()
        .map(policy_love)
        .unwrap_or_else(|| "unparsed".into());
    if let Some(m) = &target_main_m {
        log(&format!(
            "plan: target current main love={} smb0={} smb1={} sip2={} coih_present={} fuos_present={}",
            policy_love(m),
            policy_bool(m, "smb0"),
            policy_bool(m, "smb1"),
            policy_bool(m, "sip2"),
            old_coih.is_some(),
            target.fuos.is_some(),
        ));
    }
    if let Some(r) = &target_rec_m {
        log(&format!(
            "plan: target current recovery love={} smb0={}",
            policy_love(r),
            policy_bool(r, "smb0"),
        ));
    }
    log(&format!(
        "plan: boot mode {}, {} groups on iSCPreboot, {} paired + {} recovery-only in force, target manifest {} B (sha384 {}..., love={})",
        mode.first().copied().unwrap_or(0xff),
        listing.len(),
        paired_count,
        rec_only_count,
        inp.manifest.len(),
        &hex_upper(&manifest_sha)[..16],
        target_love,
    ));
    if phase == Phase::Plan {
        return Ok(());
    }

    // ---- txn ----
    if !matches!(mode.first(), Some(0 | 1)) {
        refuse!("the Mac did not boot normally (boot mode {mode:02x?})");
    }
    let tick = isc.read(APTICKET)?;
    if owner_proof.is_some() {
        log("owner proof already verified");
    } else {
        verify_owner(sep, inp.password, inp.unlock, inp.volume_key, inp.uid)?;
        log("owner proof accepted");
    }
    let mut txn = NonceTransaction::begin(sep, b"")?;
    macro_rules! t {
        ($e:expr) => {
            match $e {
                Ok(v) => v,
                Err(e) => return Err(abort(txn, e)),
            }
        };
    }
    let proposed = t!(txn
        .call(&bootpolicy::read(Read::ProposedLocal))
        .and_then(|r| digest(&r)));
    if proposed == blessed {
        return Err(abort(
            txn,
            Error::Refused("the proposed nonce equals the one in force".into()),
        ));
    }
    let ph = hex_upper(&proposed);

    let rep_rec = match txn.call(&update_paired_recovery_su(
        &target.recovery,
        inp.manifest,
        OWNER_MARKER,
    )) {
        Ok(r) => r,
        Err(e) => {
            log(&format!("txn: op 0x53 (update_paired_recovery_su) failed: {e}"));
            return Err(abort(txn, e));
        }
    };
    let (r0, r_dig) = t!(created_policy(&rep_rec).map(|(p, d)| (p.to_vec(), d.to_vec())));
    let r_nonce_kind = if r_dig.as_slice() == proposed {
        "proposed"
    } else if r_dig.as_slice() == blessed {
        "blessed"
    } else {
        "other"
    };
    if let Some(m) = parse_policy_manifest(&r0) {
        log(&format!(
            "txn: op 0x53 ok ({} B, digest={r_nonce_kind}, love={}, smb0={}, nsih_matches_manifest={})",
            r0.len(),
            policy_love(&m),
            policy_bool(&m, "smb0"),
            policy_nsih(&m).as_deref() == Some(&manifest_sha[..]),
        ));
    } else {
        log(&format!("txn: op 0x53 ok ({} B, digest={r_nonce_kind})", r0.len()));
    }
    let rec_proposed = if r_dig.as_slice() == proposed {
        r0.clone()
    } else {
        t!(resign(&r0, OWNER_MARKER, 0)
            .and_then(|r| txn.call(&r))
            .and_then(|r| resigned_policy(&r).map(<[u8]>::to_vec)))
    };
    t!(txn.call(&check(&rec_proposed, &tick, OWNER_MARKER, 0, 1)));
    log(&format!(
        "txn: updated recovery policy checked ({} B)",
        rec_proposed.len()
    ));

    let rep_main = match txn.call(&update_local_policy_su(
        &target_main,
        inp.manifest,
        &rec_proposed,
        OWNER_MARKER,
    )) {
        Ok(r) => r,
        Err(e) => {
            log(&format!(
                "txn: op 0x4F (with resigned recovery) failed: {e}"
            ));
            if r0 != rec_proposed {
                log("txn: retrying op 0x4F with pre-resign 0x53 recovery policy");
                match txn.call(&update_local_policy_su(
                    &target_main,
                    inp.manifest,
                    &r0,
                    OWNER_MARKER,
                )) {
                    Ok(r) => r,
                    Err(e2) => {
                        log(&format!(
                            "txn: op 0x4F (with raw 0x53 recovery) failed: {e2}"
                        ));
                        return Err(abort(txn, e2));
                    }
                }
            } else {
                return Err(abort(txn, e));
            }
        }
    };
    let (m0, m_dig) = t!(created_policy(&rep_main).map(|(p, d)| (p.to_vec(), d.to_vec())));
    let m_nonce_kind = if m_dig.as_slice() == proposed {
        "proposed"
    } else if m_dig.as_slice() == blessed {
        "blessed"
    } else {
        "other"
    };
    if let Some(m) = parse_policy_manifest(&m0) {
        let new_coih = policy_coih(&m);
        let coih_ok = old_coih
            .as_ref()
            .is_none_or(|expected| new_coih.as_ref() == Some(expected));
        log(&format!(
            "txn: op 0x4F ok ({} B, digest={m_nonce_kind}, love={}, smb0={}, smb1={}, sip2={}, nsih_matches_manifest={}, coih_present={}, coih_preserved={})",
            m0.len(),
            policy_love(&m),
            policy_bool(&m, "smb0"),
            policy_bool(&m, "smb1"),
            policy_bool(&m, "sip2"),
            policy_nsih(&m).as_deref() == Some(&manifest_sha[..]),
            new_coih.is_some(),
            old_coih.is_some() && coih_ok,
        ));
        if !coih_ok {
            return Err(abort(
                txn,
                Error::Refused("the enclave did not preserve coih (enrolled Stage 1); aborting".into()),
            ));
        }
    } else {
        log(&format!("txn: op 0x4F ok ({} B, digest={m_nonce_kind})", m0.len()));
    }
    let main_proposed = if m_dig.as_slice() == proposed {
        m0
    } else {
        t!(resign(&m0, OWNER_MARKER, 0)
            .and_then(|r| txn.call(&r))
            .and_then(|r| resigned_policy(&r).map(<[u8]>::to_vec)))
    };
    t!(txn.call(&check(&main_proposed, &tick, OWNER_MARKER, 0, 1)));
    let pair_ok = t!(paired(&t!(txn.call(&t!(verify_pairing(
        &main_proposed,
        &rec_proposed
    ))))));
    log(&format!("txn: updated main+recovery verify_pairing={pair_ok}"));
    if !pair_ok {
        return Err(abort(
            txn,
            Error::Refused("the updated main and recovery policies do not pair".into()),
        ));
    }

    let mut new: BTreeMap<[u8; 16], GroupPolicies> = BTreeMap::new();
    new.insert(
        inp.vgid,
        GroupPolicies {
            main: Some(main_proposed),
            recovery: rec_proposed,
            fuos: target.fuos.clone(),
        },
    );
    let mut others = 0usize;
    for (vg, p) in &old {
        if *vg == inp.vgid {
            continue;
        }
        let r1 = t!(check_and_resign(&mut txn, &p.recovery, &tick));
        t!(txn.call(&check(&r1, &tick, OWNER_MARKER, 0, 1)));
        if r1 == p.recovery {
            let e = Error::Refused(format!(
                "re-signing {} returned the old policy",
                nth(&old, vg)
            ));
            return Err(abort(txn, e));
        }
        let m1 = if let Some(m) = &p.main {
            let resigned = t!(check_and_resign(&mut txn, m, &tick));
            t!(txn.call(&check(&resigned, &tick, OWNER_MARKER, 0, 1)));
            if resigned == *m {
                let e = Error::Refused(format!(
                    "re-signing {} returned the old policy",
                    nth(&old, vg)
                ));
                return Err(abort(txn, e));
            }
            Some(resigned)
        } else {
            None
        };
        new.insert(
            *vg,
            GroupPolicies {
                main: m1,
                recovery: r1,
                fuos: p.fuos.clone(),
            },
        );
        others += 1;
    }
    log(&format!(
        "txn: target updated and {others} other groups re-signed and checked"
    ));
    if phase == Phase::Txn {
        txn.reset().map_err(|e| {
            Error::Verify(format!(
                "the nonce transaction could not be reset ({e}): reset it before anything else"
            ))
        })?;
        log("txn: the transaction is reset");
        return Ok(());
    }

    // ---- write ----
    for (vg, p) in &old {
        let same = (|| -> Result<bool> {
            Ok(isc.read_optional(&iscp::path(vg, &bl, Part::Main))? == p.main
                && isc.read(&iscp::path(vg, &bl, Part::Recovery))? == p.recovery
                && isc.read_optional(&iscp::path(vg, &bl, Part::Fuos))? == p.fuos)
        })();
        match same {
            Ok(true) => {}
            Ok(false) => {
                let e = Error::Refused(format!(
                    "{}'s policies changed since the plan",
                    nth(&old, vg)
                ));
                return Err(abort(txn, e));
            }
            Err(e) => return Err(abort(txn, e)),
        }
    }
    let mut files = Vec::new();
    for (vg, p) in &new {
        if let Some(m) = &p.main {
            files.push((iscp::path(vg, &ph, Part::Main), m.clone()));
        }
        files.push((iscp::path(vg, &ph, Part::Recovery), p.recovery.clone()));
        if let Some(f) = &p.fuos {
            files.push((iscp::path(vg, &ph, Part::Fuos), f.clone()));
        }
    }
    let undo = t!(isc.write_new(&files));
    let checked = (|| -> Result<()> {
        for (path, bytes) in &files {
            if &isc.read(path)? != bytes {
                return Err(Error::Verify(
                    "a new policy file read back different".into(),
                ));
            }
        }
        for (vg, p) in &new {
            if p.main.is_some() {
                let (m, r) = (
                    isc.read(&iscp::path(vg, &ph, Part::Main))?,
                    isc.read(&iscp::path(vg, &ph, Part::Recovery))?,
                );
                if !paired(&txn.call(&verify_pairing(&m, &r)?)?)? {
                    return Err(Error::Refused(format!(
                        "{}'s new pair does not pair",
                        nth(&old, vg)
                    )));
                }
            }
        }
        Ok(())
    })();
    if let Err(e) = checked {
        return Err(match clean_up(isc, &undo, txn) {
            Ok(()) => e,
            Err(c) => Error::Verify(format!("{e}; {c}")),
        });
    }
    log(&format!(
        "write: {} files read back; every new pair pairs",
        files.len()
    ));
    if phase == Phase::Write {
        clean_up(isc, &undo, txn)?;
        log("write: the new generation is removed and the transaction reset");
        return Ok(());
    }

    // ---- commit ----
    let same = txn
        .call(&bootpolicy::read(Read::ProposedLocal))
        .and_then(|r| digest(&r));
    if !matches!(&same, Ok(p) if *p == proposed) {
        let e = same
            .err()
            .unwrap_or_else(|| Error::Refused("the proposed nonce changed under the run".into()));
        return Err(match clean_up(isc, &undo, txn) {
            Ok(()) => e,
            Err(c) => Error::Verify(format!("{e}; {c}")),
        });
    }
    log("commit: sending");
    match txn.commit() {
        Ok(()) => {}
        Err(Error::Refused(why)) => {
            let files = isc.remove(&undo);
            let reset = bootpolicy::reset_local(b"")
                .and_then(|r| sep.exchange(&r))
                .and_then(|r| body(&r));
            return Err(match (files, reset) {
                (Ok(()), Ok(_)) => Error::Refused(format!(
                    "the enclave declined the commit ({why}); nothing changed"
                )),
                (f, r) => Error::Verify(format!(
                    "the enclave declined the commit ({why}); new generation {}; nonce transaction {}",
                    if f.is_ok() {
                        "removed"
                    } else {
                        "NOT removed, remove it by hand"
                    },
                    if r.is_ok() {
                        "reset"
                    } else {
                        "NOT reset, reset it before anything else"
                    },
                )),
            });
        }
        Err(e) => {
            return Err(Error::Verify(format!(
                "the commit's outcome is unknown ({e}): do not reboot; read the nonces back and leave \
                 iSCPreboot as it is"
            )));
        }
    }
    let verified = (|| -> Result<bool> {
        let now = digest(&sep.exchange(&bootpolicy::read(Read::BlessedLocal))?)?;
        let mut all = now == proposed;
        for (vg, p) in &new {
            if p.main.is_some() {
                let (m, r) = (
                    isc.read(&iscp::path(vg, &ph, Part::Main))?,
                    isc.read(&iscp::path(vg, &ph, Part::Recovery))?,
                );
                all &= paired(&sep.exchange(&verify_pairing(&m, &r)?)?)?;
            } else {
                all &= isc.read(&iscp::path(vg, &ph, Part::Recovery))? == p.recovery;
            }
        }
        Ok(all)
    })();
    match verified {
        Ok(true) => {
            log("commit: the new nonce is in force and every group's new pair pairs");
            Ok(())
        }
        Ok(false) => Err(Error::Verify(
            "the commit was sent, but the nonce in force or a new pair does not check out: do not reboot; \
             leave iSCPreboot as it is"
                .into(),
        )),
        Err(e) => Err(Error::Verify(format!(
            "the commit was sent, but checking it failed ({e}): do not reboot; leave iSCPreboot as it is"
        ))),
    }
}

/// `text` with every UUID and every 96-digit nonce digest replaced, for
/// messages that leave the machine.
pub fn redact(text: &str) -> String {
    let b = text.as_bytes();
    let mut out = String::with_capacity(text.len());
    let mut i = 0;
    while i < b.len() {
        let uuid = b.len() >= i + 36
            && b[i..i + 36].iter().enumerate().all(|(k, &c)| match k {
                8 | 13 | 18 | 23 => c == b'-',
                _ => c.is_ascii_hexdigit(),
            });
        let hex_run = b[i..].iter().take_while(|c| c.is_ascii_hexdigit()).count();
        if uuid {
            out.push_str("<uuid>");
            i += 36;
        } else if hex_run >= 96 {
            out.push_str("<nonce>");
            i += hex_run;
        } else {
            let c = text[i..].chars().next().expect("i is on a char boundary");
            out.push(c);
            i += c.len_utf8();
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::bootpolicy::{HEADER_LEN, REPLY_MAGIC, REQUEST_MAGIC};
    use crate::stub::uuid_text;
    use apfuse_core::nx::NX_DEFAULT_BLOCK_SIZE;
    use apfuse_core::volume::VolumeRole;
    use apfuse_fs::manage::{FormatOptions, VolumeOptions, create_volume, format_container};
    use apfuse_fs::ops::NewFile;
    use apfuse_fs::write::VolumeWriter;
    use apfuse_fs::{Device, FileDevice};
    use std::path::{Path, PathBuf};
    use std::sync::Arc;

    const GROUP: [u8; 16] = [0x11; 16];
    const NEW: [u8; 16] = [0x22; 16];

    /// An enclave whose policies read "<kind>:<nonce>:<group byte>" and whose
    /// nonces are one repeated byte.
    struct Fake {
        blessed: u8,
        proposed: Option<u8>,
        owner: bool,
        ops: Vec<u32>,
        decline_commit: bool,
        refuse_reset: bool,
        committed: bool,
        fail_after_commit: bool,
    }

    fn reply(result: u32, body: &[u8]) -> Vec<u8> {
        let mut r = vec![0; HEADER_LEN];
        r[..4].copy_from_slice(REPLY_MAGIC);
        r[4..8].copy_from_slice(&result.to_le_bytes());
        r.extend_from_slice(body);
        r
    }

    fn signed(policy: &[u8], nonce: u8) -> Vec<u8> {
        let mut p = policy.to_vec();
        p[2] = nonce;
        p
    }

    impl Transport for Fake {
        fn exchange(&mut self, req: &[u8]) -> Result<Vec<u8>> {
            assert_eq!(&req[..4], REQUEST_MAGIC);
            let op = u32::from_le_bytes(req[4..8].try_into().unwrap());
            self.ops.push(op);
            let slot = |at: usize| -> Vec<u8> {
                let n = u64::from_le_bytes(req[at..at + 8].try_into().unwrap()) as usize;
                req[at + 8..at + 8 + n].to_vec()
            };
            Ok(match op {
                0x3E => reply(0, &[0]),
                0x0E if self.committed && self.fail_after_commit => {
                    return Err(Error::Verify("no answer".into()));
                }
                0x0E => reply(0, &[self.blessed; 48]),
                0x0B => reply(0, &[self.proposed.unwrap_or(self.blessed); 48]),
                0x02 => {
                    assert!(self.owner);
                    self.proposed = Some(self.blessed + 1);
                    reply(0, &[])
                }
                0x04 if self.refuse_reset => reply(11, &[]),
                0x04 => {
                    self.proposed = None;
                    reply(0, &[])
                }
                0x03 if self.decline_commit => reply(11, &[]),
                0x03 => {
                    self.blessed = self.proposed.take().unwrap();
                    self.committed = true;
                    reply(0, &[])
                }
                0x52 => {
                    let policy = [b'R', b':', self.blessed, b':', 0x22];
                    let mut fields = vec![0x86, 48];
                    fields.extend_from_slice(&[9; 48]);
                    fields.extend_from_slice(&[0x87, policy.len() as u8]);
                    fields.extend_from_slice(&policy);
                    let mut b = (fields.len() as u32).to_le_bytes().to_vec();
                    b.extend_from_slice(&fields);
                    reply(0, &b)
                }
                0x53 => {
                    // Preserve existing recovery tag, update to new manifest byte
                    let mut policy = b"R:_:2:11:m".to_vec();
                    policy[2] = self.blessed;
                    policy[7] = req.last().copied().unwrap_or(0);
                    let _ = policy.pop();
                    policy = [b'R', b':', self.blessed, b':', 0x11, b':', b'U'].to_vec();
                    let mut fields = vec![0x86, 48];
                    fields.extend_from_slice(&[9; 48]);
                    fields.extend_from_slice(&[0x87, policy.len() as u8]);
                    fields.extend_from_slice(&policy);
                    let mut b = (fields.len() as u32).to_le_bytes().to_vec();
                    b.extend_from_slice(&fields);
                    reply(0, &b)
                }
                0x4F => {
                    let policy = [b'M', b':', self.blessed, b':', 0x11, b':', b'U'].to_vec();
                    let mut fields = vec![0x86, 48];
                    fields.extend_from_slice(&[9; 48]);
                    fields.extend_from_slice(&[0x87, policy.len() as u8]);
                    fields.extend_from_slice(&policy);
                    let mut b = (fields.len() as u32).to_le_bytes().to_vec();
                    b.extend_from_slice(&fields);
                    reply(0, &b)
                }
                0x13 => {
                    let n = u16::from_le_bytes(req[0x20..0x22].try_into().unwrap()) as usize;
                    let p = signed(&req[0x28..0x28 + n], self.proposed.unwrap());
                    let mut b = (p.len() as u16).to_le_bytes().to_vec();
                    b.extend_from_slice(&p);
                    reply(0, &b)
                }
                0x50 => reply(0, &[]),
                0x44 => {
                    let (m, r) = (slot(0x20), slot(0x4028));
                    let ok = (m.len() >= 5
                        && r.len() >= 5
                        && m[0] == b'M'
                        && r[0] == b'R'
                        && m[2..] == r[2..])
                        || (Img4::parse(&m).is_ok() && Img4::parse(&r).is_ok());
                    reply(0, &[ok as u8])
                }
                other => panic!("unexpected op {other:#x}"),
            })
        }
    }

    impl Enclave for Fake {
        fn owner_proof(&mut self, password: &[u8], _: &[u8], _: &[u8], _: u32) -> Result<i32> {
            self.owner = password == b"pw";
            Ok(if self.owner { 0 } else { 5 })
        }
    }

    fn fake() -> Fake {
        Fake {
            blessed: 1,
            proposed: None,
            owner: false,
            ops: vec![],
            decline_commit: false,
            refuse_reset: false,
            committed: false,
            fail_after_commit: false,
        }
    }

    /// An iSCPreboot container with GROUP's policies for nonce 1, plus an
    /// optional sibling group NEW with configurable main/recovery files.
    fn isc_image_with_sibling(
        name: &str,
        sibling_main: bool,
        sibling_recovery: bool,
    ) -> PathBuf {
        let path = std::env::temp_dir().join(format!(
            "aurora-stub-policy-{name}-{}.img",
            std::process::id()
        ));
        let f = std::fs::File::create(&path).unwrap();
        f.set_len(8 << 20).unwrap();
        drop(f);
        let dev: Arc<dyn Device> = Arc::new(device(&path, false));
        let mut opts = VolumeOptions::new("iSCPreboot");
        opts.role = VolumeRole::PREBOOT;
        let cx = format_container(
            dev,
            FormatOptions {
                block_size: NX_DEFAULT_BLOCK_SIZE,
                block_count: None,
                uuid: None,
                max_file_systems: Some(4),
                initial_volume: Some(opts),
            },
        )
        .unwrap();
        let mut xart = VolumeOptions::new("xART");
        xart.role = VolumeRole::XART;
        let (_, cx) = create_volume(&cx, xart).unwrap();
        let oid = cx.volume_slots()[0].1;
        let (mut w, mut txn) = VolumeWriter::begin(&cx, oid).unwrap();
        let dir = |mode| NewFile {
            mode,
            uid: 0,
            gid: 0,
            rdev: 0,
        };
        let root = apfuse_core::jrec::ino::ROOT_DIR;
        let mk = |w: &mut VolumeWriter, txn: &mut _, parent, name: &str| {
            w.create(txn, parent, name.as_bytes(), dir(0o040755))
                .unwrap()
        };
        let file = |w: &mut VolumeWriter, txn: &mut _, parent, name: &str, bytes: &[u8]| {
            let id = w
                .create(txn, parent, name.as_bytes(), dir(0o100644))
                .unwrap();
            w.write_at(txn, id, 0, bytes).unwrap();
        };
        let sfr = mk(&mut w, &mut txn, root, "SFR");
        let cur = mk(&mut w, &mut txn, sfr, "current");
        file(&mut w, &mut txn, cur, "apticket.der", b"ticket");
        let g = mk(&mut w, &mut txn, root, &uuid_text(&GROUP));
        let lp = mk(&mut w, &mut txn, g, "LocalPolicy");
        let live = hex_upper(&[1; 48]);
        file(
            &mut w,
            &mut txn,
            lp,
            &format!("{live}.img4"),
            &[b'M', b':', 1, b':', 0x11],
        );
        file(
            &mut w,
            &mut txn,
            lp,
            &format!("{live}.recovery.img4"),
            &[b'R', b':', 1, b':', 0x11],
        );
        file(&mut w, &mut txn, lp, &format!("{live}.fuos.im4m"), b"fuos");
        if sibling_main || sibling_recovery {
            let sg = mk(&mut w, &mut txn, root, &uuid_text(&NEW));
            let slp = mk(&mut w, &mut txn, sg, "LocalPolicy");
            if sibling_main {
                file(
                    &mut w,
                    &mut txn,
                    slp,
                    &format!("{live}.img4"),
                    &[b'M', b':', 1, b':', 0x22],
                );
            }
            if sibling_recovery {
                file(
                    &mut w,
                    &mut txn,
                    slp,
                    &format!("{live}.recovery.img4"),
                    &[b'R', b':', 1, b':', 0x22],
                );
            }
        }
        let (o, p) = w.finish(&mut txn).unwrap();
        txn.container_omap_put(o, p).unwrap();
        txn.commit().unwrap();
        path
    }

    /// An iSCPreboot container with GROUP's policies for nonce 1.
    fn isc_image(name: &str) -> PathBuf {
        isc_image_with_sibling(name, false, false)
    }

    fn inputs() -> Inputs<'static> {
        Inputs {
            vgid: NEW,
            manifest: b"manifest",
            unlock: b"record",
            volume_key: b"key",
            password: b"pw",
            uid: 501,
        }
    }

    /// Open `path`, waiting out a lock that a concurrent test's fork/exec
    /// inherited for a moment (the same race `create`'s tests avoid).
    fn device(path: &Path, read_only: bool) -> FileDevice {
        for _ in 0..200 {
            match FileDevice::open(path, read_only) {
                Ok(d) => return d,
                Err(e) if e.kind() == std::io::ErrorKind::WouldBlock => {
                    std::thread::sleep(std::time::Duration::from_millis(10))
                }
                Err(e) => panic!("{e}"),
            }
        }
        panic!("{} stayed locked", path.display())
    }

    fn open(path: &Path) -> Isc {
        Isc::from_device(Arc::new(device(path, false))).unwrap()
    }

    fn generations(path: &Path) -> Vec<(String, usize)> {
        let isc = open(path);
        isc.listing()
            .unwrap()
            .into_iter()
            .map(|(vg, gens)| (uuid_text(&vg), gens.len()))
            .collect()
    }

    #[test]
    fn plan_and_txn_change_nothing() {
        let path = isc_image("txn");
        for phase in [Phase::Plan, Phase::Txn] {
            let mut sep = fake();
            run(&mut sep, &mut open(&path), &inputs(), phase, &mut |_| {}).unwrap();
            assert_eq!(sep.blessed, 1);
            assert_eq!(sep.proposed, None, "{phase:?} leaves no transaction open");
            if phase == Phase::Txn {
                assert_eq!(sep.ops.last(), Some(&0x04), "the transaction is reset");
            } else {
                assert!(!sep.ops.contains(&0x02));
            }
        }
        assert_eq!(generations(&path), [(uuid_text(&GROUP), 1)]);
        std::fs::remove_file(path).unwrap();
    }

    #[test]
    fn write_lands_checks_and_removes_the_generation() {
        let path = isc_image("write");
        let mut sep = fake();
        let mut lines = vec![];
        run(
            &mut sep,
            &mut open(&path),
            &inputs(),
            Phase::Write,
            &mut |l| lines.push(l.to_string()),
        )
        .unwrap();
        assert!(
            lines.iter().any(|l| l.contains("4 files read back")),
            "{lines:?}"
        );
        assert_eq!(sep.blessed, 1);
        assert_eq!(sep.ops.last(), Some(&0x04));
        assert!(!sep.ops.contains(&0x03));
        // Removed again, the new group's directory included.
        assert_eq!(generations(&path), [(uuid_text(&GROUP), 1)]);
        std::fs::remove_file(path).unwrap();
    }

    #[test]
    fn commit_moves_the_nonce_and_keeps_both_generations() {
        let path = isc_image("commit");
        let mut sep = fake();
        run(
            &mut sep,
            &mut open(&path),
            &inputs(),
            Phase::Commit,
            &mut |_| {},
        )
        .unwrap();
        assert_eq!(sep.blessed, 2);
        let isc = open(&path);
        let listing = isc.listing().unwrap();
        let gen2 = hex_upper(&[2; 48]);
        assert_eq!(
            listing[&GROUP].len(),
            2,
            "old generation kept beside the new"
        );
        assert_eq!(
            listing[&GROUP][&gen2],
            [Part::Main, Part::Recovery, Part::Fuos]
        );
        assert_eq!(listing[&NEW][&gen2], [Part::Recovery]);
        assert_eq!(
            isc.read(&iscp::path(&GROUP, &gen2, Part::Fuos)).unwrap(),
            b"fuos"
        );
        assert_eq!(
            isc.read(&iscp::path(&NEW, &gen2, Part::Recovery)).unwrap(),
            [b'R', b':', 2, b':', 0x22]
        );
        // Owned as macOS owns them.
        drop(isc);
        let cx = isc_cx(&path);
        let vol = apfuse_fs::Volume::open(&cx, cx.volume_slots()[0].1).unwrap();
        let n = crate::stub::find(&vol, &iscp::path(&NEW, &gen2, Part::Recovery))
            .unwrap()
            .unwrap();
        assert_eq!((n.uid, n.gid), (0, 0));
        std::fs::remove_file(path).unwrap();
    }

    fn isc_cx(path: &Path) -> Arc<apfuse_fs::Container> {
        Arc::new(
            apfuse_fs::Container::open(Arc::new(FileDevice::open(path, true).unwrap())).unwrap(),
        )
    }

    #[test]
    fn a_declined_commit_undoes_the_files() {
        let path = isc_image("decline");
        let mut sep = fake();
        sep.decline_commit = true;
        let e = run(
            &mut sep,
            &mut open(&path),
            &inputs(),
            Phase::Commit,
            &mut |_| {},
        );
        assert!(matches!(e, Err(Error::Refused(_))));
        assert_eq!(sep.blessed, 1);
        assert_eq!(sep.ops.last(), Some(&0x04));
        assert_eq!(generations(&path), [(uuid_text(&GROUP), 1)]);
        std::fs::remove_file(path).unwrap();
    }

    #[test]
    fn a_refused_reset_is_a_failure() {
        let path = isc_image("reset");
        for phase in [Phase::Txn, Phase::Write] {
            let mut sep = fake();
            sep.refuse_reset = true;
            let e = run(&mut sep, &mut open(&path), &inputs(), phase, &mut |_| {}).unwrap_err();
            assert!(e.to_string().contains("reset"), "{phase:?}: {e}");
            if phase == Phase::Write {
                assert!(e.to_string().contains("NOT reset"), "{e}");
                // The files were still removed.
                assert_eq!(generations(&path), [(uuid_text(&GROUP), 1)]);
            }
        }
        std::fs::remove_file(path).unwrap();
    }

    #[test]
    fn a_failed_check_after_the_commit_says_do_not_reboot() {
        let path = isc_image("after");
        let mut sep = fake();
        sep.fail_after_commit = true;
        let e = run(
            &mut sep,
            &mut open(&path),
            &inputs(),
            Phase::Commit,
            &mut |_| {},
        )
        .unwrap_err();
        assert!(
            matches!(&e, Error::Verify(m) if m.contains("do not reboot")),
            "{e}"
        );
        // The new generation stays: it is what the committed nonce names.
        assert_eq!(open(&path).listing().unwrap()[&GROUP].len(), 2);
        std::fs::remove_file(path).unwrap();
    }

    #[test]
    fn messages_are_redacted() {
        let msg = format!(
            "iSCPreboot:/{}/LocalPolicy/{}.img4 é",
            uuid_text(&GROUP),
            hex_upper(&[0xab; 48])
        );
        assert_eq!(
            redact(&msg),
            "iSCPreboot:/<uuid>/LocalPolicy/<nonce>.img4 é"
        );
        assert_eq!(redact("group #2 is fine"), "group #2 is fine");
    }

    #[test]
    fn a_wrong_password_begins_nothing() {
        let path = isc_image("pw");
        let mut sep = fake();
        let mut inp = inputs();
        inp.password = b"nope";
        assert!(run(&mut sep, &mut open(&path), &inp, Phase::Commit, &mut |_| {}).is_err());
        assert!(!sep.ops.contains(&0x02));
        std::fs::remove_file(path).unwrap();
    }

    #[test]
    fn a_group_that_already_has_policies_is_refused() {
        let path = isc_image("exists");
        let mut sep = fake();
        let mut inp = inputs();
        inp.vgid = GROUP;
        assert!(run(&mut sep, &mut open(&path), &inp, Phase::Plan, &mut |_| {}).is_err());
        std::fs::remove_file(path).unwrap();
    }

    #[test]
    fn update_plan_txn_write_and_commit_preserve_fuos_and_pair() {
        let path = isc_image("su");
        let mut inp = inputs();
        inp.vgid = GROUP;
        for phase in [Phase::Plan, Phase::Txn, Phase::Write] {
            let mut sep = fake();
            run_update(&mut sep, &mut open(&path), &inp, phase, &mut |_| {}).unwrap();
            assert_eq!(sep.blessed, 1);
            assert_eq!(sep.proposed, None);
            assert_eq!(generations(&path), [(uuid_text(&GROUP), 1)]);
        }
        let mut sep = fake();
        run_update(&mut sep, &mut open(&path), &inp, Phase::Commit, &mut |_| {}).unwrap();
        assert_eq!(sep.blessed, 2);
        let isc = open(&path);
        let gen2 = hex_upper(&[2; 48]);
        assert_eq!(
            isc.read(&iscp::path(&GROUP, &gen2, Part::Main)).unwrap(),
            [b'M', b':', 2, b':', 0x11, b':', b'U']
        );
        assert_eq!(
            isc.read(&iscp::path(&GROUP, &gen2, Part::Recovery)).unwrap(),
            [b'R', b':', 2, b':', 0x11, b':', b'U']
        );
        assert_eq!(
            isc.read(&iscp::path(&GROUP, &gen2, Part::Fuos)).unwrap(),
            b"fuos"
        );
        std::fs::remove_file(path).unwrap();
    }

    #[test]
    fn update_refuses_group_without_policies_in_force() {
        let path = isc_image("su-missing");
        let mut sep = fake();
        let inp = inputs();
        assert!(run_update(&mut sep, &mut open(&path), &inp, Phase::Plan, &mut |_| {}).is_err());
        std::fs::remove_file(path).unwrap();
    }

    #[test]
    fn update_handles_recovery_only_sibling_group() {
        let path = isc_image_with_sibling("su-rec-only", false, true);
        let mut inp = inputs();
        inp.vgid = GROUP;
        for phase in [Phase::Plan, Phase::Txn, Phase::Write] {
            let mut sep = fake();
            run_update(&mut sep, &mut open(&path), &inp, phase, &mut |_| {}).unwrap();
            assert_eq!(sep.blessed, 1);
            assert_eq!(sep.proposed, None);
        }
        let mut sep = fake();
        run_update(&mut sep, &mut open(&path), &inp, Phase::Commit, &mut |_| {}).unwrap();
        assert_eq!(sep.blessed, 2);
        let isc = open(&path);
        let gen2 = hex_upper(&[2; 48]);
        assert_eq!(
            isc.read(&iscp::path(&GROUP, &gen2, Part::Main)).unwrap(),
            [b'M', b':', 2, b':', 0x11, b':', b'U']
        );
        assert_eq!(
            isc.read(&iscp::path(&GROUP, &gen2, Part::Recovery)).unwrap(),
            [b'R', b':', 2, b':', 0x11, b':', b'U']
        );
        assert_eq!(
            isc.read(&iscp::path(&GROUP, &gen2, Part::Fuos)).unwrap(),
            b"fuos"
        );
        assert_eq!(
            isc.read(&iscp::path(&NEW, &gen2, Part::Recovery)).unwrap(),
            [b'R', b':', 2, b':', 0x22]
        );
        assert_eq!(
            isc.read_optional(&iscp::path(&NEW, &gen2, Part::Main)).unwrap(),
            None
        );
        std::fs::remove_file(path).unwrap();
    }

    #[test]
    fn update_refuses_main_without_recovery_sibling() {
        let path = isc_image_with_sibling("su-main-only", true, false);
        let mut sep = fake();
        let mut inp = inputs();
        inp.vgid = GROUP;
        let e = run_update(&mut sep, &mut open(&path), &inp, Phase::Plan, &mut |_| {}).unwrap_err();
        assert!(matches!(e, Error::Refused(_)), "{e}");
        std::fs::remove_file(path).unwrap();
    }

    #[test]
    fn run_update_refuses_personalized_manifest_for_permissive_policy() {
        use crate::image4::stitch_img4;
        use crate::image4::tests::{im4m, im4p, int, octets};

        let path = isc_image("su-permissive-im4m");
        let main_pol_im4m = im4m(&[(b"smb0", vec![0x01, 0x01, 0xff])], &[]);
        let rec_pol_im4m = im4m(&[(b"smb0", vec![0x01, 0x01, 0xff])], &[]);
        let lpol_im4p = im4p(b"lpol", b"local-policy-body");
        let main_img4 = stitch_img4(&lpol_im4p, &main_pol_im4m).unwrap();
        let rec_img4 = stitch_img4(&lpol_im4p, &rec_pol_im4m).unwrap();
        let live = [1u8; 48];
        let bl = hex_upper(&live);
        let p_main = iscp::path(&GROUP, &bl, Part::Main);
        let p_rec = iscp::path(&GROUP, &bl, Part::Recovery);
        {
            let mut isc = open(&path);
            isc.remove(&[p_main.clone(), p_rec.clone()]).unwrap();
            isc.write_new(&[(p_main, main_img4), (p_rec, rec_img4)])
                .unwrap();
        }

        let personalized_m = im4m(
            &[
                (b"BORD", int(0x46)),
                (b"CHIP", vec![0x02, 0x02, 0x60, 0x31]),
                (b"ECID", vec![0x02, 0x02, 0x12, 0x34]),
                (b"BNCH", octets(&[0xaa; 32])),
            ],
            &[],
        );
        let global_m = im4m(
            &[(b"BORD", int(0x46)), (b"CHIP", vec![0x02, 0x02, 0x60, 0x31])],
            &[],
        );

        let mut sep = fake();
        let mut bad_inp = inputs();
        bad_inp.vgid = GROUP;
        bad_inp.manifest = &personalized_m;
        let err = run_update(&mut sep, &mut open(&path), &bad_inp, Phase::Plan, &mut |_| {}).unwrap_err();
        assert!(matches!(err, Error::Refused(_)), "got: {err}");
        assert!(err.to_string().contains("personalized manifest"), "got: {err}");

        let mut ok_inp = inputs();
        ok_inp.vgid = GROUP;
        ok_inp.manifest = &global_m;
        run_update(&mut sep, &mut open(&path), &ok_inp, Phase::Plan, &mut |_| {}).unwrap();
        std::fs::remove_file(path).unwrap();
    }
}
