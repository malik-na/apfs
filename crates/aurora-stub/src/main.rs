// SPDX-License-Identifier: MIT OR GPL-2.0-only
//! aurora-stub: create and update macOS boot stubs for Aurora Linux from Linux.
//!
//! `create` builds a stub's Data, System, Preboot, and Recovery volumes and
//! personalizes its boot firmware via Apple's TSS (writing `boot/<nsih>` and
//! `boot/active` on new stubs). `policy` has the Secure Enclave sign the new
//! stub's paired-recovery LocalPolicy from Linux and writes it to iSCPreboot;
//! Permissive Security and Stage 1 (`fuOS`) enrollment remain in One True
//! recoveryOS (1TR) via `bputil` and `kmutil configure-boot`. Update
//! commands stage changes beside
//! what they replace for the owner's single 1TR step. Only `policy` writes
//! `iSCPreboot`.
//!
//! Without `--commit` every command prints the operations it would carry out
//! and writes nothing.

mod boot;
// The SEP transport that calls these lands with the kernel interface.
#[cfg_attr(not(test), allow(dead_code))]
mod bootpolicy;
mod create;
mod edit;
mod error;
mod firmware;
mod hash;
mod image4;
mod inplace;
mod inspect;
mod iscp;
mod journal;
mod keys;
mod m1n1;
mod owner;
mod plist;
mod policy;
#[cfg_attr(not(test), allow(dead_code))]
mod sepdev;
mod session;
mod source;
mod stage1;
mod stub;
mod system;
mod sysfw;
mod tss;
mod zip;

use std::path::PathBuf;
use std::process::ExitCode;

use error::Error;
use session::{Options, Session};

const USAGE: &str = "\
usage: aurora-stub <command> --device <partition|image> [options]
       aurora-stub sysfw status|plan [--isc <path>] [options]

commands:
  create            create a new stub container from nothing (format + personalize + populate)
      --ipsw <file|https URL>  the full IPSW for this Mac (required)
      --basesystem <dmg>       a decrypted BaseSystem, for an encrypted one
      --name <name>            OS / System volume name (default \"Aurora Linux\")
      --device-class <class>   BuildManifest DeviceClass (default: Linux DT)
      --board-id <hex>         BuildManifest ApBoardID filter (default: --isc or unique)
      --chip-id <hex>          BuildManifest ApChipID filter (default: --isc or unique)
      --ecid <hex|dec>         target Mac ECID for Apple TSS personalization
                               (default: read from --isc SFR/current/apticket.der)
      --security-domain <hex>  target ApSecurityDomain (default: --isc or manifest)
      --ap-nonce <hex>         32-byte ApNonce for TSS request (default: random)
      --sep-nonce <hex>        20-byte SepNonce for TSS request (default: random)
      --apticket <file>        pre-fetched personalized IM4M (skips live TSS query)
      --tss-url <url>          HTTPS TSS server URL (default https://gs.apple.com)
      --tss-cacert <pem>       CA bundle for HTTPS --tss-url (default: bundled Apple Root CAs for gs.apple.com)
      --no-personalize         skip TSS personalization and boot/<nsih> creation
      --system-firmware <ver>  target Mac system firmware version for offline builds
                               (required when --isc does not provide SFR/current/SystemVersion.plist)
      --vgid <uuid>            explicit Data / volume-group UUID (default random)
      --data encrypted|plain   the Data volume: encrypted under new Secure Enclave
                               keys as macOS makes it (default on a partition;
                               needs the APFS module's /dev/apfs-keys), or plain
                               (image files only: iBoot will not boot a stub
                               whose Data volume is unencrypted or missing, so
                               a partition always gets an encrypted one)
      --object <file>          Stage 1 m1n1.bin to place in Finish Installation.app
      --format raw|macho       how step2.sh enrolls Stage 1 (default raw)
      --esp-uuid <uuid>        ESP partition UUID for Stage 1 STACKBOT variables
      --chainload <path>       relative path on ESP for Stage 2 (default m1n1/boot.bin)
      --esp <directory>        the mounted ESP, to check the Stage 2 it chainloads
      --step2 <template>       step2.sh template (##VGID##, ##PREBOOT##, ##DISTRO##)
      --app-name <name>        recovery app name in .IAPhysicalMedia
                               (default \"Finish Installation.app\")
      --app <directory>        recovery app bundle directory to copy onto System
      --force                  overwrite non-blank scratch bytes (never protected disks/containers)
      --replace-container <uuid>
                               with --force, replace an existing disposable stub container
                               whose container UUID matches <uuid>
      --owner-container <path> the macOS container (read only), with --owner-mount: write
                               the Mac owner's files into the new group (as owner-sync)
      --owner-mount <dir>      its Preboot volume, mounted read only
      --owner <uuid>           the owner (default: the only user macOS lists)
  inspect           report the stub's state (reads only)
  stage-stage1      write a new Stage 1 beside the current one
      --object <file>          m1n1.bin, or a built boot object
      --format raw|macho       how step2.sh enrolls it (default raw)
      --step2 <template>       a new step2.sh (##VGID##, ##PREBOOT##, ##DISTRO##)
      --esp <directory>        the mounted ESP, to check the Stage 2 it chainloads
  arm-finish        arm Finish Installation, swapping in what is staged
  disarm            undo arm-finish
  update-firmware   replace the stub's OS firmware from a restore image
      --dry-run | --stage | --finalize
      --ipsw <file|https URL>  the full IPSW for this Mac
      --basesystem <dmg>       a decrypted BaseSystem, for an encrypted one
  update-inplace    zero-1TR in-place OS firmware upgrade via SEP (0x53 + 0x4F)
      --finalize               clean old boot generations and optionally replace BaseSystem
      --rollback               restore previous boot generation and LocalPolicy
      --force                  override booted-version or identical-nsih guards
      --ipsw <file|https URL>  the full IPSW for this Mac (upgrade mode)
      --apticket <file>        pre-fetched global IM4M override (default: offline IPSW global ticket)
      --basesystem <dmg>       decrypted BaseSystem for --finalize
      --owner-container <path> the macOS container (read only, required with --commit)
      --owner-mount <dir>      its Preboot volume, mounted read only
      --owner <uuid>           the owner (default: unique admin owner)
      --uid <n>                session uid (default 501)
      --password-fd <n>        read owner password from this descriptor
  rollback          undo every step of the update in progress
  sysfw status      report the Mac's system firmware (iSCPreboot SFR record,
                    /chosen versions, NOR exposure) against a target macOS;
                    reads only; exit 3 when below the target, 4 when unknown,
                    5 when iSCPreboot and the running firmware disagree
  sysfw plan        status, then the steps that would raise the system
                    firmware by one route (dry run; there is no write path)
      --target <version>       the stub macOS it must carry (default 27.2)
      --route <route>          dfu-update (default, proven) | recovery-install |
                               macos-update | installer-usb (unproven) |
                               stub-finish (refused) |
                               linux-native (refused)
      --ipsw <file|https URL>  check the IPSW has an Update identity for this Mac
      --isc <path>             the iSCPreboot partition (strongly recommended)
      --disk <path>            the whole internal disk (or a GPT image), read
                               only: is there a recoveryOS container? dfu-update
                               refuses a disk without one
  policy            create the stub's first LocalPolicy from Linux, through the
                    Secure Enclave (/dev/sep-pnon); needs --isc
      --phase plan|txn|write|commit  how far to go (default plan; past plan
                               needs --commit; commit is irreversible)
      --owner-container <path> the macOS container (read only)
      --owner-mount <dir>      its Preboot volume, mounted read only with apfs.ko
      --owner <uuid>           the owner (default: the only user macOS lists)
      --uid <n>                the session uid of the owner's context (default 501)
      --password-fd <n>        read the owner's password from this descriptor
  policy-update     update an existing stub's LocalPolicy pair (0x53 + 0x4F)
                    for a target OS firmware manifest; same flags as `policy`
      --manifest <file>        target IM4M (offline global ticket required for Permissive Security)
  owner-sync        copy the Mac owner's user lists (AdminUserRecoveryInfo,
                    AllUsersInfo, CryptoUserInfo) from the macOS install's
                    Preboot var/db into the stub's, so bputil in the stub's 1TR
                    finds the owner; replaced files are kept as .prev-<sha>
      --owner-container <path> the macOS container (read only)
      --owner-mount <dir>      its Preboot volume, mounted read only
      --owner <uuid>           the owner (default: the only user macOS lists)

options:
  --device <path>              the stub container's partition, or an image of it
  --container-uuid <uuid>      required by mutating commands on existing stubs;
                               optional explicit UUID for `create`
  --isc <path>                 the iSCPreboot partition or image (read only)
  --journal <path>             default /var/lib/aurora-stub/<container>.journal
  --commit                     write; without it nothing is written
";

#[derive(Default)]
struct Args {
    command: String,
    device: Option<PathBuf>,
    container: Option<String>,
    vgid: Option<String>,
    data: Option<String>,
    name: Option<String>,
    device_class: Option<String>,
    board_id: Option<String>,
    chip_id: Option<String>,
    ecid: Option<String>,
    security_domain: Option<String>,
    ap_nonce: Option<String>,
    sep_nonce: Option<String>,
    apticket: Option<PathBuf>,
    tss_url: Option<String>,
    tss_cacert: Option<PathBuf>,
    no_personalize: bool,
    system_firmware: Option<String>,
    isc: Option<PathBuf>,
    journal: Option<PathBuf>,
    commit: bool,
    force: bool,
    replace_container: Option<String>,
    object: Option<PathBuf>,
    format: Option<String>,
    esp_uuid: Option<String>,
    chainload: Option<String>,
    step2: Option<PathBuf>,
    esp: Option<PathBuf>,
    app_name: Option<String>,
    app: Option<PathBuf>,
    ipsw: Option<String>,
    basesystem: Option<PathBuf>,
    mode: Option<firmware::Mode>,
    rollback_mode: bool,
    phase: Option<String>,
    manifest: Option<PathBuf>,
    owner_container: Option<PathBuf>,
    owner_mount: Option<PathBuf>,
    owner: Option<String>,
    uid: Option<String>,
    password_fd: Option<String>,
    sysfw_action: Option<String>,
    target: Option<String>,
    route: Option<String>,
    disk: Option<PathBuf>,
}

fn parse(mut argv: impl Iterator<Item = String>) -> Result<Args, Error> {
    let usage = |what: String| Error::Usage(format!("{what}\n\n{USAGE}"));
    let mut a = Args {
        command: argv.next().ok_or_else(|| usage("no command".into()))?,
        ..Default::default()
    };
    if a.command == "sysfw" {
        match argv.next().as_deref() {
            Some(act @ ("status" | "plan")) => a.sysfw_action = Some(act.into()),
            _ => return Err(usage("sysfw needs status or plan".into())),
        }
    }
    let command = a.command.clone();
    let allowed: &[&str] = match command.as_str() {
        "sysfw" => &["--target", "--route", "--ipsw", "--disk"],
        "create" => &[
            "--ipsw",
            "--basesystem",
            "--name",
            "--device-class",
            "--board-id",
            "--chip-id",
            "--ecid",
            "--security-domain",
            "--ap-nonce",
            "--sep-nonce",
            "--apticket",
            "--tss-url",
            "--tss-cacert",
            "--no-personalize",
            "--system-firmware",
            "--vgid",
            "--data",
            "--object",
            "--format",
            "--esp-uuid",
            "--chainload",
            "--esp",
            "--step2",
            "--app-name",
            "--app",
            "--force",
            "--replace-container",
            "--owner-container",
            "--owner-mount",
            "--owner",
        ],
        "inspect" => &[],
        "policy" => &[
            "--phase",
            "--owner-container",
            "--owner-mount",
            "--owner",
            "--uid",
            "--password-fd",
        ],
        "policy-update" => &[
            "--phase",
            "--manifest",
            "--owner-container",
            "--owner-mount",
            "--owner",
            "--uid",
            "--password-fd",
        ],
        "owner-sync" => &["--owner-container", "--owner-mount", "--owner"],
        "stage-stage1" => &["--object", "--format", "--step2", "--esp"],
        "arm-finish" | "disarm" | "rollback" => &[],
        "update-firmware" => &[
            "--ipsw",
            "--basesystem",
            "--dry-run",
            "--stage",
            "--finalize",
        ],
        "update-inplace" => &[
            "--ipsw",
            "--apticket",
            "--basesystem",
            "--finalize",
            "--rollback",
            "--force",
            "--owner-container",
            "--owner-mount",
            "--owner",
            "--uid",
            "--password-fd",
        ],
        "-h" | "--help" | "help" => return Err(Error::Usage(USAGE.into())),
        other => return Err(usage(format!("unknown command {other:?}"))),
    };
    while let Some(arg) = argv.next() {
        let (flag, inline) = match arg.split_once('=') {
            Some((f, v)) => (f.to_string(), Some(v.to_string())),
            None => (arg.clone(), None),
        };
        let common = [
            "--device",
            "--container-uuid",
            "--isc",
            "--journal",
            "--commit",
        ];
        if !common.contains(&flag.as_str()) && !allowed.contains(&flag.as_str()) {
            return Err(usage(format!("{command} takes no {flag}")));
        }
        if matches!(
            flag.as_str(),
            "--commit"
                | "--force"
                | "--no-personalize"
                | "--dry-run"
                | "--stage"
                | "--finalize"
                | "--rollback"
        ) {
            if inline.is_some() {
                return Err(usage(format!("{flag} takes no value")));
            }
            let mode = match flag.as_str() {
                "--commit" => {
                    if std::mem::replace(&mut a.commit, true) {
                        return Err(usage("--commit given twice".into()));
                    }
                    continue;
                }
                "--force" => {
                    if std::mem::replace(&mut a.force, true) {
                        return Err(usage("--force given twice".into()));
                    }
                    continue;
                }
                "--no-personalize" => {
                    if std::mem::replace(&mut a.no_personalize, true) {
                        return Err(usage("--no-personalize given twice".into()));
                    }
                    continue;
                }
                "--rollback" => {
                    if std::mem::replace(&mut a.rollback_mode, true) {
                        return Err(usage("--rollback given twice".into()));
                    }
                    continue;
                }
                "--dry-run" => firmware::Mode::DryRun,
                "--stage" => firmware::Mode::Stage,
                _ => firmware::Mode::Finalize,
            };
            if a.mode.replace(mode).is_some() {
                return Err(usage(
                    "give one of --dry-run, --stage and --finalize".into(),
                ));
            }
            continue;
        }
        let value = match inline {
            Some(v) => v,
            None => argv
                .next()
                .ok_or_else(|| usage(format!("{flag} needs a value")))?,
        };
        let slot = match flag.as_str() {
            "--device" => a.device.replace(value.into()).map(drop),
            "--container-uuid" => a.container.replace(value).map(drop),
            "--replace-container" => a.replace_container.replace(value).map(drop),
            "--vgid" => a.vgid.replace(value).map(drop),
            "--data" => a.data.replace(value).map(drop),
            "--name" => a.name.replace(value).map(drop),
            "--device-class" => a.device_class.replace(value).map(drop),
            "--board-id" => a.board_id.replace(value).map(drop),
            "--chip-id" => a.chip_id.replace(value).map(drop),
            "--ecid" => a.ecid.replace(value).map(drop),
            "--security-domain" => a.security_domain.replace(value).map(drop),
            "--ap-nonce" => a.ap_nonce.replace(value).map(drop),
            "--sep-nonce" => a.sep_nonce.replace(value).map(drop),
            "--apticket" => a.apticket.replace(value.into()).map(drop),
            "--tss-url" => a.tss_url.replace(value).map(drop),
            "--tss-cacert" => a.tss_cacert.replace(value.into()).map(drop),
            "--system-firmware" => a.system_firmware.replace(value).map(drop),
            "--isc" => a.isc.replace(value.into()).map(drop),
            "--journal" => a.journal.replace(value.into()).map(drop),
            "--object" => a.object.replace(value.into()).map(drop),
            "--format" => a.format.replace(value).map(drop),
            "--esp-uuid" => a.esp_uuid.replace(value).map(drop),
            "--chainload" => a.chainload.replace(value).map(drop),
            "--step2" => a.step2.replace(value.into()).map(drop),
            "--esp" => a.esp.replace(value.into()).map(drop),
            "--app-name" => a.app_name.replace(value).map(drop),
            "--app" => a.app.replace(value.into()).map(drop),
            "--ipsw" => a.ipsw.replace(value).map(drop),
            "--basesystem" => a.basesystem.replace(value.into()).map(drop),
            "--phase" => a.phase.replace(value).map(drop),
            "--manifest" => a.manifest.replace(value.into()).map(drop),
            "--owner-container" => a.owner_container.replace(value.into()).map(drop),
            "--owner-mount" => a.owner_mount.replace(value.into()).map(drop),
            "--owner" => a.owner.replace(value).map(drop),
            "--uid" => a.uid.replace(value).map(drop),
            "--password-fd" => a.password_fd.replace(value).map(drop),
            "--target" => a.target.replace(value).map(drop),
            "--route" => a.route.replace(value).map(drop),
            "--disk" => a.disk.replace(value.into()).map(drop),
            _ => unreachable!("flag checked against the allowed list"),
        };
        if slot.is_some() {
            return Err(usage(format!("{flag} given twice")));
        }
    }
    Ok(a)
}

/// The Mac owner's files for `create`: both of --owner-container and
/// --owner-mount, or neither (and --owner only with them).
fn create_owner(a: &Args) -> Result<Option<owner::OwnerFiles>, Error> {
    let usage = |what: &str| Error::Usage(format!("{what}\n\n{USAGE}"));
    match (&a.owner_container, &a.owner_mount) {
        (Some(cont), Some(mount)) => {
            let explicit = match &a.owner {
                Some(u) => Some(stub::parse_uuid(u).ok_or_else(|| usage("--owner is not a UUID"))?),
                None => None,
            };
            Ok(Some(owner::OwnerFiles::from_macos(cont, mount, explicit)?))
        }
        (None, None) if a.owner.is_none() => Ok(None),
        _ => Err(usage(
            "create needs --owner-container and --owner-mount together (and --owner only with them)",
        )),
    }
}

fn run(a: Args) -> Result<(), Error> {
    let usage = |what: &str| Error::Usage(format!("{what}\n\n{USAGE}"));
    if a.command == "sysfw" {
        if a.device.is_some() || a.commit || a.journal.is_some() || a.container.is_some() {
            return Err(usage("sysfw takes only --isc, --disk, --target, --route and --ipsw"));
        }
        if a.sysfw_action.as_deref() == Some("status") && (a.route.is_some() || a.ipsw.is_some()) {
            return Err(usage("--route and --ipsw belong to sysfw plan"));
        }
        let verdict = sysfw::run(&sysfw::Args {
            action: a.sysfw_action.unwrap_or_default(),
            isc: a.isc,
            target: a.target,
            route: a.route,
            ipsw: a.ipsw,
            disk: a.disk,
        })?;
        return Err(Error::Exit(match verdict {
            sysfw::Verdict::Meets => 0,
            sysfw::Verdict::Below => sysfw::EXIT_BELOW,
            sysfw::Verdict::Unknown => sysfw::EXIT_UNKNOWN,
            sysfw::Verdict::Inconsistent => sysfw::EXIT_INCONSISTENT,
        }));
    }
    let Some(device) = a.device.clone() else {
        return Err(usage("name the stub with --device"));
    };
    let container = match &a.container {
        Some(text) => {
            Some(stub::parse_uuid(text).ok_or_else(|| usage("--container-uuid is not a UUID"))?)
        }
        None => None,
    };
    if a.command == "create" {
        if a.journal.is_some() {
            return Err(usage("create takes no --journal"));
        }
        let owner = create_owner(&a)?;
        let Some(ipsw) = a.ipsw else {
            return Err(usage("create needs --ipsw"));
        };
        let vgid = match &a.vgid {
            Some(text) => Some(stub::parse_uuid(text).ok_or_else(|| usage("--vgid is not a UUID"))?),
            None => None,
        };
        let replace_container = match &a.replace_container {
            Some(text) => Some(
                stub::parse_uuid(text)
                    .ok_or_else(|| usage("--replace-container is not a UUID"))?,
            ),
            None => None,
        };
        let data = match a.data.as_deref() {
            None => create::DataMode::Auto,
            Some("encrypted") => create::DataMode::Encrypted,
            Some("plain") => create::DataMode::Plain,
            Some(_) => return Err(usage("--data is encrypted or plain")),
        };
        let format = match a.format.as_deref() {
            None => m1n1::Format::Raw,
            Some(f) => m1n1::Format::parse(f).ok_or_else(|| usage("--format is raw or macho"))?,
        };
        return create::run(&create::CreateArgs {
            device,
            container_uuid: container,
            replace_container,
            vgid,
            data,
            name: a.name.unwrap_or_else(|| "Aurora Linux".into()),
            ipsw,
            basesystem: a.basesystem,
            device_class: a.device_class,
            board_id: a.board_id,
            chip_id: a.chip_id,
            ecid: a.ecid,
            security_domain: a.security_domain,
            ap_nonce: a.ap_nonce,
            sep_nonce: a.sep_nonce,
            apticket: a.apticket,
            tss_url: a.tss_url,
            tss_cacert: a.tss_cacert,
            no_personalize: a.no_personalize,
            system_firmware: a.system_firmware,
            isc: a.isc,
            object: a.object,
            format,
            esp_uuid: a.esp_uuid,
            chainload: a.chainload,
            esp: a.esp,
            step2: a.step2,
            app_name: a.app_name.unwrap_or_else(|| "Finish Installation.app".into()),
            app_dir: a.app,
            force: a.force,
            commit: a.commit,
            owner,
        });
    }
    if a.command == "policy" {
        return policy_command(a, device, container, false);
    }
    if a.command == "policy-update" {
        return policy_command(a, device, container, true);
    }
    let writes = match a.command.as_str() {
        "inspect" => false,
        "update-firmware" => a.mode != Some(firmware::Mode::DryRun),
        "update-inplace" => a.commit,
        _ => true,
    };
    if a.commit && !writes {
        return Err(usage(&format!("{} never writes; drop --commit", a.command)));
    }
    let opts = Options {
        device,
        container,
        journal: a.journal,
        isc: a.isc,
        commit: a.commit,
    };
    let partition = std::fs::metadata(&opts.device)
        .map(|m| std::os::unix::fs::FileTypeExt::is_block_device(&m.file_type()))
        .unwrap_or(false);
    let mut s = Session::open(opts, writes)?;
    if writes && !s.commit {
        println!("plan only: nothing is written without --commit");
    }
    match a.command.as_str() {
        "inspect" => inspect::run(&s, partition),
        "stage-stage1" => {
            let format = match a.format.as_deref() {
                None => m1n1::Format::Raw,
                Some(f) => {
                    m1n1::Format::parse(f).ok_or_else(|| usage("--format is raw or macho"))?
                }
            };
            let Some(object) = a.object else {
                return Err(usage("stage-stage1 needs --object"));
            };
            stage1::stage(
                &mut s,
                &stage1::Stage1Args {
                    object,
                    format,
                    step2: a.step2,
                    esp: a.esp,
                },
            )
        }
        "owner-sync" => {
            let (Some(cont), Some(mount)) = (a.owner_container, a.owner_mount) else {
                return Err(usage("owner-sync needs --owner-container and --owner-mount"));
            };
            let explicit = match &a.owner {
                Some(u) => Some(stub::parse_uuid(u).ok_or_else(|| usage("--owner is not a UUID"))?),
                None => None,
            };
            owner::sync(&mut s, &owner::OwnerFiles::from_macos(&cont, &mount, explicit)?)
        }
        "arm-finish" => stage1::arm(&mut s),
        "disarm" => stage1::disarm(&mut s),
        "rollback" => stage1::rollback(&mut s),
        "update-firmware" => {
            let Some(mode) = a.mode else {
                return Err(usage(
                    "update-firmware needs --dry-run, --stage or --finalize",
                ));
            };
            firmware::run(
                &mut s,
                &firmware::Args {
                    ipsw: a.ipsw,
                    basesystem: a.basesystem,
                    mode,
                },
            )
        }
        "update-inplace" => {
            let mode = match (a.mode, a.rollback_mode) {
                (Some(firmware::Mode::Finalize), false) => inplace::Mode::Finalize,
                (None, true) => inplace::Mode::Rollback,
                (None, false) => inplace::Mode::Upgrade,
                _ => return Err(usage("give at most one of --finalize or --rollback")),
            };
            inplace::run(
                &mut s,
                &inplace::Args {
                    mode,
                    ipsw: a.ipsw,
                    apticket: a.apticket,
                    basesystem: a.basesystem,
                    force: a.force,
                    owner_container: a.owner_container,
                    owner_mount: a.owner_mount,
                    owner: a.owner,
                    uid: a.uid,
                    password_fd: a.password_fd,
                },
            )
        }
        _ => unreachable!("command checked by parse"),
    }
}

/// `policy` / `policy-update`: the stub is only read; iSCPreboot is written
/// from the write phase on, and the enclave's nonce state changes from the txn
/// phase on.
fn policy_command(
    a: Args,
    device: PathBuf,
    container: Option<[u8; 16]>,
    update: bool,
) -> Result<(), Error> {
    // Its messages leave the machine in reports: every diagnostic, from
    // setup to cleanup, without UUIDs or nonce digests.
    policy_steps(a, device, container, update).map_err(|e| match e {
        Error::Refused(m) => Error::Refused(policy::redact(&m)),
        Error::Verify(m) => Error::Verify(policy::redact(&m)),
        Error::Usage(m) => Error::Usage(policy::redact(&m)),
        other => other,
    })
}

fn policy_steps(
    a: Args,
    device: PathBuf,
    container: Option<[u8; 16]>,
    update: bool,
) -> Result<(), Error> {
    let usage = |what: &str| Error::Usage(format!("{what}\n\n{USAGE}"));
    let phase = match a.phase.as_deref() {
        None => policy::Phase::Plan,
        Some(p) => {
            policy::Phase::parse(p).ok_or_else(|| usage("--phase is plan, txn, write or commit"))?
        }
    };
    if phase > policy::Phase::Plan && !a.commit {
        return Err(usage("phases past plan need --commit"));
    }
    if phase == policy::Phase::Plan && a.commit {
        return Err(usage("the plan phase never writes; drop --commit"));
    }
    let Some(isc_path) = a.isc else {
        return Err(usage("policy needs --isc <iSCPreboot partition>"));
    };
    let s = Session::open(
        Options {
            device,
            container,
            journal: a.journal,
            isc: None,
            commit: false,
        },
        false,
    )?;
    // iBoot does not boot a volume group whose Data volume is unencrypted:
    // a LocalPolicy for one would only arm an unbootable stub.
    if !s.stub.vol(stub::Role::Data).encrypted {
        return Err(Error::Refused(
            "the stub's Data volume is unencrypted, so iBoot will not boot it; recreate it with `create --data encrypted` before a policy".into(),
        ));
    }
    // The stub must not be newer than the Mac's system firmware: checked
    // before the enclave or iSCPreboot is touched.
    let manifest = if let Some(path) = &a.manifest {
        let bytes = std::fs::read(path)?;
        image4::Manifest::parse(&bytes)?;
        bytes
    } else {
        firmware::policy_preflight(&s.stub, &isc_path)?
    };
    // From here a run may owe cleanup (a reset, files to remove), so losing
    // stdout must not end it: SIGPIPE is ignored and progress is best effort.
    // SAFETY: setting a signal disposition; the call takes integers only.
    unsafe {
        libc::signal(libc::SIGPIPE, libc::SIG_IGN);
    }
    let mut isc = iscp::Isc::open(&isc_path, phase >= policy::Phase::Write)?;
    let mut sep = sepdev::SepPnon::open()?;
    let uid = match &a.uid {
        Some(u) => u.parse().map_err(|_| usage("--uid is a number"))?,
        None => 501,
    };
    let (password, unlock, volume_key) = if phase > policy::Phase::Plan {
        let (Some(cont), Some(mount), Some(fd)) = (a.owner_container, a.owner_mount, a.password_fd)
        else {
            return Err(usage(
                "past plan, policy needs --owner-container, --owner-mount and --password-fd",
            ));
        };
        let (volume, group) = owner::macos_data_volume(&cont)?;
        let explicit = match &a.owner {
            Some(u) => Some(stub::parse_uuid(u).ok_or_else(|| usage("--owner is not a UUID"))?),
            None => None,
        };
        let user = owner::choose_owner(&mount, &group, explicit)?;
        let (unlock, key) = owner::records(&mount, &volume, &group, &user)?;
        let fd = fd.parse().map_err(|_| usage("--password-fd is a number"))?;
        (owner::password_from_fd(fd)?, unlock, key)
    } else {
        (owner::SecretBytes::empty(), Vec::new(), Vec::new())
    };
    let inp = policy::Inputs {
        vgid: s.stub.vgid,
        manifest: &manifest,
        unlock: &unlock,
        volume_key: &volume_key,
        password: &password,
        uid,
    };
    let mut log_fn = |line: &str| {
        use std::io::Write;
        let mut out = std::io::stdout().lock();
        let _ = writeln!(out, "{line}");
        let _ = out.flush();
    };
    let result = if update {
        policy::run_update(&mut sep, &mut isc, &inp, phase, &mut log_fn)
    } else {
        policy::run(&mut sep, &mut isc, &inp, phase, &mut log_fn)
    };
    drop(password);
    result
}

fn main() -> ExitCode {
    // A reader that stops reading (`| head`) ends the run at its next print.
    // Nothing prints inside a transaction, so that is between steps, where the
    // journal already says what has landed.
    // SAFETY: restoring the default disposition of SIGPIPE, which Rust's
    // runtime ignores; the call takes integers only.
    unsafe {
        libc::signal(libc::SIGPIPE, libc::SIG_DFL);
    }
    match parse(std::env::args().skip(1)).and_then(run) {
        Ok(()) | Err(Error::Exit(0)) => ExitCode::SUCCESS,
        Err(Error::Exit(code)) => ExitCode::from(code),
        Err(Error::Usage(text)) => {
            eprintln!("{text}");
            ExitCode::from(2)
        }
        Err(e) => {
            eprintln!("aurora-stub: {e}");
            ExitCode::FAILURE
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn parse_args(args: &[&str]) -> Result<Args, Error> {
        parse(args.iter().map(|s| (*s).to_string()))
    }

    #[test]
    fn parses_create_flags() {
        let a = parse_args(&[
            "create",
            "--device=/tmp/stub.img",
            "--ipsw",
            "/tmp/macOS.ipsw",
            "--name",
            "Aurora Linux",
            "--device-class=j413ap",
            "--vgid",
            "AAAAAAAA-BBBB-CCCC-DDDD-EEEEEEEEEEEE",
            "--ecid=0x123456789abcdef0",
            "--security-domain",
            "0x1",
            "--ap-nonce",
            "00112233445566778899aabbccddeeff00112233445566778899aabbccddeeff",
            "--sep-nonce=00112233445566778899aabbccddeeff00112233",
            "--tss-url=http://127.0.0.1:8080/TSS/controller?action=2",
            "--tss-cacert",
            "/tmp/apple-root.pem",
            "--force",
            "--replace-container=11111111-2222-4333-8444-555555555555",
            "--commit",
        ])
        .unwrap();
        assert_eq!(a.command, "create");
        assert_eq!(a.device.as_deref(), Some(std::path::Path::new("/tmp/stub.img")));
        assert_eq!(a.ipsw.as_deref(), Some("/tmp/macOS.ipsw"));
        assert_eq!(a.name.as_deref(), Some("Aurora Linux"));
        assert_eq!(a.device_class.as_deref(), Some("j413ap"));
        assert_eq!(a.ecid.as_deref(), Some("0x123456789abcdef0"));
        assert_eq!(a.security_domain.as_deref(), Some("0x1"));
        assert!(a.ap_nonce.is_some());
        assert!(a.sep_nonce.is_some());
        assert_eq!(
            a.tss_url.as_deref(),
            Some("http://127.0.0.1:8080/TSS/controller?action=2")
        );
        assert_eq!(
            a.tss_cacert.as_deref(),
            Some(std::path::Path::new("/tmp/apple-root.pem"))
        );
        assert!(a.force);
        assert_eq!(
            a.replace_container.as_deref(),
            Some("11111111-2222-4333-8444-555555555555")
        );
        assert!(a.commit);

        let no_pers = parse_args(&[
            "create",
            "--device=/tmp/stub.img",
            "--ipsw=/tmp/macOS.ipsw",
            "--no-personalize",
        ])
        .unwrap();
        assert!(no_pers.no_personalize);

        let offline = parse_args(&[
            "create",
            "--device=/tmp/stub.img",
            "--ipsw=/tmp/macOS.ipsw",
            "--apticket=/tmp/ticket.im4m",
        ])
        .unwrap();
        assert_eq!(
            offline.apticket.as_deref(),
            Some(std::path::Path::new("/tmp/ticket.im4m"))
        );
    }

    #[test]
    fn rejects_create_only_flags_on_inspect() {
        assert!(parse_args(&["inspect", "--device", "/tmp/x", "--force"]).is_err());
        assert!(parse_args(&["inspect", "--device", "/tmp/x", "--replace-container", "11111111-2222-4333-8444-555555555555"]).is_err());
        assert!(parse_args(&["inspect", "--device", "/tmp/x", "--name", "Foo"]).is_err());
        assert!(parse_args(&["inspect", "--device", "/tmp/x", "--ecid", "0x1"]).is_err());
        assert!(parse_args(&["inspect", "--device", "/tmp/x", "--no-personalize"]).is_err());
        assert!(parse_args(&["inspect", "--device", "/tmp/x", "--apticket", "/tmp/t"]).is_err());
    }

    #[test]
    fn create_owner_flags_go_together() {
        let base = ["create", "--device=/tmp/stub.img", "--ipsw=/tmp/macOS.ipsw"];
        let with = |extra: &[&str]| parse_args(&[&base[..], extra].concat()).unwrap();
        assert!(create_owner(&with(&[])).unwrap().is_none());
        for extra in [
            &["--owner-container=/dev/nvme0n1p2"][..],
            &["--owner-mount=/run/macos-preboot"][..],
            &["--owner=11111111-2222-4333-8444-555555555555"][..],
            &["--owner-mount=/run/macos-preboot", "--owner=11111111-2222-4333-8444-555555555555"][..],
        ] {
            let e = create_owner(&with(extra)).err().expect("refused");
            assert!(e.to_string().contains("--owner-container and --owner-mount together"), "{extra:?}: {e}");
        }
    }
}
