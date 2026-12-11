// SPDX-License-Identifier: MIT OR GPL-2.0-only
//! `inspect`: report the stub's state, reading only.

use crate::boot::{self, short};
use crate::error::{Result, refuse};
use crate::hash::{hex, hex_upper, sha256, sha384};
use crate::m1n1;
use crate::plist;
use crate::session::Session;
use crate::stub::{Role, uuid_text};
use crate::system::{self, Markers, Pair, SystemState};

fn yes(b: bool) -> &'static str {
    if b { "yes" } else { "NO" }
}

/// Report the stub, then fail if a Mac would not boot it: a stub on a
/// partition whose Data volume is unencrypted (iBoot does not use such a
/// volume group; Startup Options crashed on one). An image file is a
/// rehearsal and only gets the note.
pub fn run(s: &Session, partition: bool) -> Result<()> {
    report(s)?;
    if !s.stub.vol(Role::Data).encrypted {
        if partition {
            println!("bootable: NO (the Data volume is unencrypted; iBoot will not boot this volume group)");
            refuse!("not bootable: the stub's Data volume is unencrypted; recreate it with `create --data encrypted`");
        }
        println!("bootable: no on a Mac (image with an unencrypted Data volume: rehearsal only)");
    }
    Ok(())
}

fn report(s: &Session) -> Result<()> {
    let stub = &s.stub;
    let vgid = stub.vgid_text();
    println!(
        "container {}: {} MB, {} MB free, checkpoint {}",
        uuid_text(&stub.uuid),
        stub.size_bytes() >> 20,
        stub.free_bytes()? >> 20,
        stub.cx.xid()
    );
    println!("volume group {vgid}");
    for role in [Role::System, Role::Preboot, Role::Recovery, Role::Data] {
        let v = stub.vol(role);
        let mut notes = Vec::new();
        notes.push(if v.sealed { "SEALED" } else { "unsealed" });
        notes.push(if v.encrypted {
            "encrypted"
        } else {
            "unencrypted"
        });
        if v.snapshots != 0 {
            notes.push("HAS SNAPSHOTS");
        }
        if v.case_insensitive {
            notes.push("case-insensitive");
        }
        let writable = if stub.check_writable(role).is_ok() {
            "writable"
        } else {
            "never written"
        };
        println!(
            "  {:<8} slot {} {:?} {}: {}; {writable}",
            role.name(),
            v.slot,
            v.name,
            uuid_text(&v.uuid),
            notes.join(", ")
        );
    }

    let sys = SystemState::read(stub)?;
    let enrolled = boot::enrolled(stub)?;
    let preboot_active = boot::active(stub, Role::Preboot)?;
    let state = match (sys.markers(), &enrolled, &preboot_active) {
        (Markers::Inconsistent, _, _) => {
            "INCONSISTENT (marker pairs disagree; nothing will write)"
        }
        (Markers::Armed, None, Some(_)) => {
            "armed: personalized boot directories ready; awaiting 1TR Finish Installation"
        }
        (Markers::Armed, None, None) => {
            "incomplete: armed without boot directories (unpersonalized)"
        }
        (Markers::Installed, None, _) => {
            "NOT BOOTABLE: installed markers but no Stage 1 enrolled; iBoot would boot it as \
             full macOS and fail (cryptex = os); run arm-finish"
        }
        (Markers::Armed, _, _) => {
            "armed: the next 1TR boot of the stub offers Finish Installation"
        }
        (Markers::Installed, _, _) => "installed",
    };
    println!("state: {state}");

    println!("System:");
    let pair = |p: Pair, on: &str, off: &str| match p {
        Pair::On => on.to_string(),
        Pair::Off => off.to_string(),
        Pair::Both => format!("BOTH {on} and {off}"),
        Pair::Neither => format!("NEITHER {on} nor {off}"),
    };
    println!(
        "  recovery marker: {}",
        pair(sys.iapm, ".IAPhysicalMedia (armed)", "disabled")
    );
    println!(
        "  SystemVersion:   {}",
        pair(sys.sv, "visible", "hidden (armed)")
    );
    if let Some((version, build)) = &sys.version {
        println!("  version:         {version} ({build})");
    }
    println!(
        "  app:             {} {}",
        sys.app.as_deref().unwrap_or("none"),
        if sys.app_exists {
            "(present)"
        } else {
            "(MISSING)"
        }
    );
    if let Some(b) = &sys.boot_bin {
        describe_object("boot.bin", b);
    }
    if let Some(b) = &sys.boot_bin_next {
        describe_object("staged boot.bin.next", b);
    }
    if let Some(script) = &sys.step2 {
        let vg = system::step2_value(script, "VGID").unwrap_or("none");
        let pb = system::step2_value(script, "PREBOOT").unwrap_or("none");
        let raw = m1n1::step2_enrolls(script, m1n1::Format::Raw);
        println!(
            "  step2.sh:        VGID {vg} ({}), PREBOOT {pb}, kmutil {}",
            if vg.eq_ignore_ascii_case(&vgid) {
                "matches"
            } else {
                "DIFFERS"
            },
            if raw { "--raw" } else { "without --raw" }
        );
    }
    if sys.step2_next.is_some() {
        println!("  staged:          step2.sh.next");
    }
    for f in &sys.staged {
        println!("  staged:          {f}.next");
    }

    println!("Preboot:");
    let bundle_ticket = restore_bundle(s)?;
    match crate::firmware::ticket_layout(stub) {
        Ok(p) if p.is_empty() => println!("  ticket layout:   ok (global ticket at the class name)"),
        Ok(p) => {
            for line in p {
                println!("  ticket layout:   BAD: {line}");
            }
        }
        Err(e) => println!("  ticket layout:   unknown ({e})"),
    }
    let active = boot::active(stub, Role::Preboot)?;
    println!(
        "  boot/active:     {}",
        active.as_deref().map_or("none", short)
    );
    boot_dirs(
        s,
        Role::Preboot,
        active.as_deref(),
        bundle_ticket.as_deref(),
    )?;
    match &enrolled {
        Some(e) => {
            println!(
                "  enrolled Stage 1: kernelcache.custom.{}…, {} bytes, \"{}\", bound to its manifest: {}",
                short(&e.coih),
                e.payload_len,
                e.description,
                yes(e.consistent()?)
            );
            if let Some(b) = &sys.boot_bin {
                println!(
                    "    equals boot.bin: {}",
                    yes(sha256(b) == e.payload_sha256)
                );
            }
        }
        None => println!("  enrolled Stage 1: none"),
    }

    println!("Recovery:");
    let recovery = boot::active(stub, Role::Recovery)?;
    println!(
        "  boot/active:     {} ({})",
        recovery.as_deref().map_or("none", short),
        if recovery == active {
            "same as Preboot"
        } else {
            "DIFFERS from Preboot"
        }
    );
    let dmg = format!("{vgid}/usr/standalone/firmware/arm64eBaseSystem.dmg");
    match stub.find(Role::Recovery, &dmg)? {
        Some(n) => println!("  BaseSystem:      {} bytes", n.size),
        None => println!("  BaseSystem:      MISSING"),
    }
    if stub.find(Role::Recovery, &format!("{dmg}.next"))?.is_some() {
        println!("  staged:          arm64eBaseSystem.dmg.next");
    }
    boot_dirs(s, Role::Recovery, active.as_deref(), None)?;

    match &s.isc {
        Some(isc) => {
            println!("LocalPolicy ({}, read only):", isc.display());
            let p = match boot::policies_opt(isc, &vgid) {
                Ok(Some(p)) => p,
                Ok(None) => {
                    println!("  none (no {vgid}/LocalPolicy yet; awaiting 1TR)");
                    return Ok(());
                }
                Err(crate::Error::Refused(msg))
                    if msg.contains("multiple LocalPolicy generations") =>
                {
                    println!("  unavailable ({msg})");
                    return Ok(());
                }
                Err(e) => return Err(e),
            };
            for (label, policy) in [("boot", &p.boot), ("recovery", &p.recovery)] {
                let Some((name, m)) = policy else {
                    println!("  {label}: none");
                    continue;
                };
                println!("  {label} policy {}…", short(name));
                for (k, v) in &m.properties {
                    if [
                        "nsih", "coih", "smb0", "smb1", "smb2", "sip0", "sip1", "sip2", "love",
                        "vuid",
                    ]
                    .contains(&k.as_str())
                    {
                        println!("    {k} {v}");
                    }
                }
                let nsih = boot::policy_hash(m, "nsih");
                println!("    nsih is Preboot's boot/active: {}", yes(nsih == active));
                if let Some(t) = &bundle_ticket {
                    println!(
                        "    nsih is the Restore bundle's ticket: {}{}",
                        yes(nsih.as_deref() == Some(hex_upper(&sha384(t)).as_str())),
                        if nsih.as_deref() != Some(hex_upper(&sha384(t)).as_str()) {
                            " (staged firmware not yet authorized)"
                        } else {
                            ""
                        }
                    );
                }
                if let Some(coih) = boot::policy_hash(m, "coih") {
                    let fuos = p
                        .fuos
                        .as_ref()
                        .is_some_and(|(_, f)| hex_upper(&sha384(f)) == coih);
                    println!("    coih is SHA-384 of the fuOS manifest: {}", yes(fuos));
                    if let Some(e) = &enrolled {
                        println!(
                            "    coih names the enrolled object: {}",
                            yes(e.coih == coih)
                        );
                        let same = p.fuos.as_ref().is_some_and(|(_, f)| *f == e.manifest);
                        println!(
                            "    the enrolled object carries that manifest: {}",
                            yes(same)
                        );
                    }
                }
            }
        }
        None => println!("LocalPolicy: not read (pass --isc <iSCPreboot partition>)"),
    }
    if let Some(chosen) = boot::chosen(&vgid) {
        println!("booted from this stub:");
        for (k, v) in chosen {
            println!("  {k} {v}");
        }
    }
    let mut staged = Vec::new();
    if sys.boot_bin_next.is_some() {
        staged.push("a new Stage 1 waits as boot.bin.next");
    }
    if let (Some(e), Some(b)) = (&enrolled, &sys.boot_bin)
        && sha256(b) != e.payload_sha256
    {
        staged.push("boot.bin is not the enrolled Stage 1 (Finish Installation enrolls it)");
    }
    let restore_path = crate::firmware::configured_restore_path(stub)
        .unwrap_or_else(|_| "Restore".into());
    if !sys.staged.is_empty()
        || stub
            .find(Role::Preboot, &format!("{vgid}/{restore_path}.next"))?
            .is_some()
    {
        staged.push("new OS firmware is being staged");
    }
    if let (Some(t), Some(a)) = (&bundle_ticket, &active)
        && hex_upper(&sha384(t)) != *a
    {
        staged.push("the Restore bundle is not the firmware the stub boots (bless and Finish Installation authorize it)");
    }
    if staged.is_empty() {
        println!("staged update: none");
    } else {
        println!("staged update: {}", staged.join("; "));
    }
    if s.journal.is_empty() {
        println!(
            "journal {}: no update in progress",
            s.journal.path().display()
        );
    } else {
        println!("journal {}:", s.journal.path().display());
        for step in &s.journal.steps {
            let xid = step
                .xid
                .map_or("PENDING".to_string(), |x| format!("checkpoint {x}"));
            println!(
                "  {} on {} ({xid}, {} operations)",
                step.name,
                step.role.name(),
                step.ops.len()
            );
        }
        if !s.baseline_unchanged()? {
            println!(
                "  Finish Installation has run since: `update-firmware --finalize` completes it"
            );
        }
    }
    Ok(())
}

/// Each boot directory, checked against its own ticket.
fn boot_dirs(
    s: &Session,
    role: Role,
    active: Option<&str>,
    bundle_ticket: Option<&[u8]>,
) -> Result<()> {
    for dir in boot::dirs(&s.stub, role)? {
        let check = boot::check_dir(&s.stub, role, &dir)?;
        let kind = if crate::image4::Manifest::parse(&check.ticket)?
            .property("ECID")
            .is_some()
        {
            "personalized"
        } else {
            "global"
        };
        println!(
            "  boot/{}…: {kind} ticket, {} objects, named by its ticket: {}, all objects signed by it: {}{}",
            short(&dir),
            check.objects,
            yes(check.named_by_ticket),
            yes(check.mismatched.is_empty()),
            if Some(dir.as_str()) == active {
                " (active)"
            } else {
                ""
            }
        );
        for m in &check.mismatched {
            println!("    not signed by the ticket: {m}");
        }
        if bundle_ticket == Some(check.ticket.as_slice()) {
            println!("    its ticket is the Restore bundle's");
        }
    }
    Ok(())
}

fn describe_object(label: &str, b: &[u8]) {
    println!(
        "  {label}: {} bytes, sha256 {}, m1n1 {}, 16 KiB aligned: {}",
        b.len(),
        &hex(&sha256(b))[..16],
        m1n1::version(b).unwrap_or("unknown".into()),
        yes(b.len().is_multiple_of(m1n1::PAGE))
    );
    if let Some(vars) = m1n1::variables(b) {
        for v in vars {
            println!("    {v}");
        }
    }
}

/// Print the installed Restore bundle's release and return its ticket.
fn restore_bundle(s: &Session) -> Result<Option<Vec<u8>>> {
    let stub = &s.stub;
    let vgid = stub.vgid_text();
    let vol = stub.volume(Role::Preboot)?;
    let configured = crate::firmware::configured_restore_path(stub)
        .unwrap_or_else(|_| "Restore".into());
    let (parent_rel, leaf, display_prefix) = match configured.rsplit_once('/') {
        Some((p, l)) => (format!("{vgid}/{p}"), l.to_string(), format!("{p}/")),
        None => (vgid.clone(), configured.clone(), String::new()),
    };
    let Some(dir) = crate::stub::find(&vol, &parent_rel)? else {
        return Ok(None);
    };
    let leaf_lower = leaf.to_ascii_lowercase();
    let mut ticket = None;
    for (name, n) in crate::stub::list(&vol, &dir)? {
        if !n.is_dir() || !name.to_ascii_lowercase().starts_with(&leaf_lower) {
            continue;
        }
        let rel = format!("{display_prefix}{name}");
        let manifest = match stub.read_optional(
            Role::Preboot,
            &format!("{vgid}/{rel}/BuildManifest.plist"),
            16 << 20,
        )? {
            Some(bytes) => plist::parse(&bytes)?,
            None => {
                println!("  {rel}: no BuildManifest.plist");
                continue;
            }
        };
        let identity = manifest
            .get("BuildIdentities")
            .and_then(|v| v.as_array())
            .and_then(|a| a.first());
        let class = identity
            .and_then(|i| i.string_at(&["Info", "DeviceClass"]))
            .unwrap_or("?");
        println!(
            "  {rel}: macOS {} ({}), {class} {:?}",
            manifest.string_at(&["ProductVersion"]).unwrap_or("?"),
            manifest.string_at(&["ProductBuildVersion"]).unwrap_or("?"),
            identity
                .and_then(|i| i.string_at(&["Info", "Variant"]))
                .unwrap_or("?"),
        );
        let t = stub.read_optional(
            Role::Preboot,
            &format!("{vgid}/{rel}/apticket.{class}.im4m"),
            1 << 20,
        )?;
        if let Some(t) = &t {
            println!(
                "    global ticket apticket.{class}.im4m, nsih {}…",
                short(&hex_upper(&sha384(t)))
            );
        }
        if rel.eq_ignore_ascii_case(&configured) {
            ticket = t;
        }
    }
    Ok(ticket)
}
