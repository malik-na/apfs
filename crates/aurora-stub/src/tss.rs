// SPDX-License-Identifier: MIT OR GPL-2.0-only
//! Apple TSS personalization and `boot/<nsih>` materialization from Linux.
//!
//! Fetches a per-Mac personalized `ApImg4Ticket` (`IM4M`) from Apple's Ticket
//! Signing Service (matching `libtatsu` / `idevicerestore` AP IMG4 requests),
//! verifies its hardware properties and component digests, stitches each
//! `bootcaches.plist` `bless2.BootObjects` payload into an `IMG4`, and prepares
//! the `Preboot/<vgid>/boot/<nsih>` and `Recovery/<vgid>/boot/<nsih>` trees so
//! the stub can enter One True recoveryOS (1TR) without booting macOS.

use std::collections::{BTreeMap, BTreeSet};
use std::fs::{self, File, OpenOptions};
use std::io::{Read, Write};
use std::os::unix::fs::OpenOptionsExt;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::Arc;

use apfuse_fs::{Container, Volume};

use crate::edit::{Content, Op};
use crate::error::{Result, refuse};
use crate::firmware;
use crate::hash::{hex, hex_upper, sha384};
use crate::image4::{self, Im4p, Manifest};
use crate::plist::{self, Value};
use crate::stub;

/// Default Apple Ticket Signing Service endpoint (authenticated HTTPS).
///
/// Apple's HTTPS TSS host (`gs.apple.com:443`) chains to Apple's public
/// `Apple Root CA`, which is not included in standard Linux CA bundles. When
/// targeting `gs.apple.com` without an explicit `--tss-cacert`, `send_request`
/// supplies the bundled Apple Root CA certificates to `curl` so TLS
/// authentication and encryption are always enforced (never plain HTTP and
/// never `--insecure`). Every returned `ApImg4Ticket` is additionally verified
/// against the target identity and every component's SHA-384 digest.
pub const DEFAULT_TSS_URL: &str = "https://gs.apple.com/TSS/controller?action=2";

/// Apple's official Root CA certificates (`Apple Root CA`, `Apple Root CA - G2`,
/// `Apple Root CA - G3`) used to authenticate `https://gs.apple.com` on Linux
/// hosts whose system CA bundle omits Apple's Root CAs.
const APPLE_ROOT_CA_PEM: &str = include_str!("apple-root-ca.pem");

const TSS_VERSION_INFO: &str = "libauthinstall-1033.0.2";
const TSS_USER_AGENT: &str = "InetURL/1.0";

/// Relative symlink target from
/// `Recovery/<vgid>/boot/<nsih>/usr/standalone/firmware/arm64eBaseSystem.dmg`
/// to `Recovery/<vgid>/usr/standalone/firmware/arm64eBaseSystem.dmg`.
pub const RECOVERY_BASESYSTEM_LINK: &str =
    "../../../../../usr/standalone/firmware/arm64eBaseSystem.dmg";

/// Hardware identity extracted read-only from `iSCPreboot/SFR/current/apticket.der`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct IscIdentity {
    pub ecid: u64,
    pub board_id: u64,
    pub chip_id: u64,
    pub security_domain: u64,
    pub production_mode: bool,
    pub security_mode: bool,
}

/// Target hardware parameters sent to Apple's TSS.
#[derive(Clone, Debug)]
pub struct TargetIdentity {
    pub ecid: u64,
    pub board_id: Option<u64>,
    pub chip_id: Option<u64>,
    pub security_domain: Option<u64>,
    pub production_mode: bool,
    pub security_mode: bool,
    pub ap_nonce: [u8; 32],
    pub sep_nonce: [u8; 20],
}

/// Personalized ticket and materialized `boot/<nsih>` files ready to commit
/// into Preboot and Recovery.
pub struct PersonalizedBoot {
    pub ticket: Vec<u8>,
    pub nsih: String,
    pub ecid: u64,
    pub files: Vec<(String, Vec<u8>)>,
    pub stitched_count: usize,
    pub raw_count: usize,
    pub(crate) layout: BootLayout,
}

/// Global-ticket boot directory payload produced offline by [`materialize_global`].
///
/// The private inner field prevents personalized (`ECID`-bound) tickets from
/// reaching [`crate::inplace`] via the type system.
pub struct GlobalBoot(PersonalizedBoot);

impl std::ops::Deref for GlobalBoot {
    type Target = PersonalizedBoot;

    fn deref(&self) -> &Self::Target {
        &self.0
    }
}

impl PersonalizedBoot {
    /// Filename Apple's Bootability uses inside `Preboot/<vgid>/Restore/`.
    pub fn restore_ticket_name(&self, device_class: &str) -> String {
        format!("apticket.{device_class}.{:X}.im4m", self.ecid)
    }

    /// Approximate container bytes required for both Preboot and Recovery
    /// `boot/<nsih>` trees plus the personalized ticket copy in Restore.
    pub fn needed_bytes(&self, block: u64) -> u64 {
        let blocks = |n: u64| n.div_ceil(block) * block + block;
        let one_dir: u64 = self.files.iter().map(|(_, b)| blocks(b.len() as u64)).sum();
        // Preboot + Recovery copies, two boot/active markers, Recovery symlink,
        // and the personalized ticket copy inside Restore.
        one_dir * 2 + blocks(self.ticket.len() as u64) + blocks(96) * 2 + block * 4
    }

    /// Operations that write `<vgid>/boot/<nsih>/...` and `<vgid>/boot/active`
    /// on Preboot.
    pub fn preboot_ops(&self, vgid: &str) -> Vec<Op> {
        self.boot_ops(vgid, false)
    }

    /// Operations that write `<vgid>/boot/<nsih>/...`, the BaseSystem symlink,
    /// and `<vgid>/boot/active` on Recovery.
    pub fn recovery_ops(&self, vgid: &str) -> Vec<Op> {
        self.boot_ops(vgid, true)
    }

    /// Operations that materialize `<vgid>/boot/<nsih>/...` plus any extra
    /// relative files (for example `System/Library/Caches/com.apple.kernelcaches/kernelcache.custom.<coih>`)
    /// without touching `<vgid>/boot/active`.
    pub fn dir_ops(
        &self,
        vgid: &str,
        boot_dir_exists: bool,
        with_recovery_basesystem_link: bool,
        extra_files: &[(&str, &[u8])],
    ) -> Vec<Op> {
        let boot_root = format!("{vgid}/boot");
        let dir_root = format!("{boot_root}/{}", self.nsih);
        let mut ops = Vec::new();
        if !boot_dir_exists {
            ops.push(Op::Mkdir {
                path: boot_root.clone(),
            });
        }
        ops.push(Op::Mkdir {
            path: dir_root.clone(),
        });
        let mut dirs = BTreeSet::new();
        dirs.insert(vgid.to_lowercase());
        dirs.insert(boot_root.to_lowercase());
        dirs.insert(dir_root.to_lowercase());

        let mut push_parents = |full: &str, ops: &mut Vec<Op>| {
            let mut at = 0;
            while let Some(i) = full[at..].find('/') {
                let dir = &full[..at + i];
                if !dir.is_empty() && dirs.insert(dir.to_lowercase()) {
                    ops.push(Op::Mkdir {
                        path: dir.to_string(),
                    });
                }
                at += i + 1;
            }
        };

        let mut sorted: Vec<(&str, &[u8])> =
            self.files.iter().map(|(k, v)| (k.as_str(), v.as_slice())).collect();
        sorted.extend_from_slice(extra_files);
        sorted.sort_by_key(|a| a.0.to_lowercase());
        for (rel, bytes) in sorted {
            let full = format!("{dir_root}/{rel}");
            push_parents(&full, &mut ops);
            ops.push(Op::Write {
                path: full,
                content: Content::Bytes(bytes.to_vec()),
                mode: 0o644,
            });
        }
        if with_recovery_basesystem_link {
            let link_path = format!("{dir_root}/{}", firmware::BASESYSTEM);
            push_parents(&link_path, &mut ops);
            ops.push(Op::Symlink {
                path: link_path,
                target: RECOVERY_BASESYSTEM_LINK.to_string(),
            });
        }
        ops
    }

    fn boot_ops(&self, vgid: &str, with_recovery_basesystem_link: bool) -> Vec<Op> {
        let mut ops = self.dir_ops(vgid, false, with_recovery_basesystem_link, &[]);
        ops.push(Op::Write {
            path: format!("{vgid}/boot/active"),
            content: Content::Bytes(self.nsih.as_bytes().to_vec()),
            mode: 0o644,
        });
        ops
    }
}

/// Parse a hex (`0x...`) or decimal `u64`.
pub fn parse_u64(text: &str, label: &str) -> Result<u64> {
    let trimmed = text.trim();
    let parsed = if let Some(hex) = trimmed
        .strip_prefix("0x")
        .or_else(|| trimmed.strip_prefix("0X"))
    {
        u64::from_str_radix(hex, 16)
    } else {
        trimmed.parse::<u64>()
    };
    parsed.map_err(|_| {
        if label == "--ecid" {
            crate::Error::Refused("invalid --ecid".into())
        } else {
            crate::Error::Refused(format!("invalid {label} {text:?}"))
        }
    })
}

/// Parse a hex string into a fixed-length byte array.
pub fn parse_hex_array<const N: usize>(text: &str, label: &str) -> Result<[u8; N]> {
    let hex = text
        .trim()
        .strip_prefix("0x")
        .or_else(|| text.trim().strip_prefix("0X"))
        .unwrap_or_else(|| text.trim());
    if hex.len() != N * 2 || !hex.is_ascii() {
        refuse!("{label} must be {} hex characters ({N} bytes)", N * 2);
    }
    let mut out = [0u8; N];
    for (i, slot) in out.iter_mut().enumerate() {
        let pair = &hex[i * 2..i * 2 + 2];
        *slot = u8::from_str_radix(pair, 16)
            .map_err(|_| crate::Error::Refused(format!("invalid hex in {label}")))?;
    }
    Ok(out)
}

/// Read `N` cryptographically random bytes from `/dev/urandom`.
pub fn random_bytes<const N: usize>() -> Result<[u8; N]> {
    let mut buf = [0u8; N];
    let mut f = File::open("/dev/urandom")?;
    f.read_exact(&mut buf)?;
    Ok(buf)
}

fn random_uuid_v4() -> Result<String> {
    let mut b = random_bytes::<16>()?;
    b[6] = (b[6] & 0x0f) | 0x40;
    b[8] = (b[8] & 0x3f) | 0x80;
    Ok(stub::uuid_text(&b))
}

/// Extract target hardware identity read-only from `iSCPreboot/SFR/current/apticket.der`.
pub fn identity_from_isc(isc: &Path) -> Result<IscIdentity> {
    let dev = stub::open_device(isc, false)?;
    let cx = Arc::new(Container::open(dev)?);
    for (_, oid) in cx.volume_slots() {
        let Ok(vol) = Volume::open(&cx, oid) else {
            continue;
        };
        let Some(node) = stub::find(&vol, "SFR/current/apticket.der")? else {
            continue;
        };
        let bytes = stub::read(&vol, &node, 1 << 20)?;
        return identity_from_apticket(&bytes);
    }
    refuse!(
        "no SFR/current/apticket.der in iSCPreboot {}",
        isc.display()
    )
}

/// Extract `IscIdentity` from the `MANP` section of a personalized `IM4M`.
pub fn identity_from_apticket(ticket: &[u8]) -> Result<IscIdentity> {
    let m = Manifest::parse(ticket)?;
    let req_int = |k: &str| -> Result<u64> {
        m.property(k)
            .and_then(image4::Value::int)
            .ok_or_else(|| crate::Error::Refused(format!("apticket lacks {k} property")))
    };
    Ok(IscIdentity {
        ecid: req_int("ECID")?,
        board_id: req_int("BORD")?,
        chip_id: req_int("CHIP")?,
        security_domain: m
            .property("SDOM")
            .and_then(image4::Value::int)
            .unwrap_or(1),
        production_mode: m
            .property("CPRO")
            .and_then(image4::Value::bool)
            .unwrap_or(true),
        security_mode: m
            .property("CSEC")
            .and_then(image4::Value::bool)
            .unwrap_or(true),
    })
}

fn identity_hex_u64(identity: &Value, key: &str) -> Result<u64> {
    let Some(s) = identity.string_at(&[key]) else {
        refuse!("BuildManifest identity lacks {key}");
    };
    parse_u64(s, key)
}

fn apply_restore_request_rules(
    tss_entry: &mut Vec<(String, Value)>,
    rules: &[Value],
    prod: bool,
    sec: bool,
) {
    for rule in rules {
        let Some(conds) = rule.get("Conditions").and_then(Value::as_dict) else {
            continue;
        };
        let mut matched = true;
        for (ck, cv) in conds {
            let expected = match ck.as_str() {
                "ApRawProductionMode" | "ApCurrentProductionMode" => Value::Bool(prod),
                "ApRawSecurityMode" => Value::Bool(sec),
                "ApRequiresImage4" => Value::Bool(true),
                _ => {
                    matched = false;
                    break;
                }
            };
            if *cv != expected {
                matched = false;
                break;
            }
        }
        if !matched {
            continue;
        }
        let Some(actions) = rule.get("Actions").and_then(Value::as_dict) else {
            continue;
        };
        for (ak, av) in actions {
            if let Some(b) = av.as_bool() {
                tss_entry.retain(|(k, _)| k != ak);
                tss_entry.push((ak.clone(), Value::Bool(b)));
            }
        }
    }
}

/// Build an Apple TSS AP IMG4 XML plist request for `identity` and `target`.
///
/// Mirrors `libtatsu` (`tss_request_new`, `tss_parameters_add_from_manifest`,
/// `tss_request_add_ap_img4_tags`, and `tss_request_add_ap_tags`).
pub fn build_request(identity: &Value, target: &TargetIdentity) -> Result<Value> {
    let board_id = identity_hex_u64(identity, "ApBoardID")?;
    let chip_id = identity_hex_u64(identity, "ApChipID")?;
    let identity_sdom = identity
        .string_at(&["ApSecurityDomain"])
        .map(|s| parse_u64(s, "ApSecurityDomain"))
        .transpose()?
        .unwrap_or(1);

    if let Some(want) = target.board_id
        && want != board_id
    {
        refuse!("target board {want:#x} does not match BuildManifest identity {board_id:#x}");
    }
    if let Some(want) = target.chip_id
        && want != chip_id
    {
        refuse!("target chip {want:#x} does not match BuildManifest identity {chip_id:#x}");
    }
    let security_domain = target.security_domain.unwrap_or(identity_sdom);

    let mut req: Vec<(String, Value)> = vec![
        ("@HostPlatformInfo".into(), Value::String("mac".into())),
        ("@VersionInfo".into(), Value::String(TSS_VERSION_INFO.into())),
        ("@UUID".into(), Value::String(random_uuid_v4()?)),
        ("@ApImg4Ticket".into(), Value::Bool(true)),
        ("ApECID".into(), Value::Integer(i128::from(target.ecid))),
        ("ApBoardID".into(), Value::Integer(i128::from(board_id))),
        ("ApChipID".into(), Value::Integer(i128::from(chip_id))),
        (
            "ApSecurityDomain".into(),
            Value::Integer(i128::from(security_domain)),
        ),
        ("ApProductionMode".into(), Value::Bool(target.production_mode)),
        ("ApSecurityMode".into(), Value::Bool(target.security_mode)),
        ("ApNonce".into(), Value::Data(target.ap_nonce.to_vec())),
        ("SepNonce".into(), Value::Data(target.sep_nonce.to_vec())),
    ];

    if let Some(ubid) = identity.get("UniqueBuildID").and_then(Value::as_data) {
        req.push(("UniqueBuildID".into(), Value::Data(ubid.to_vec())));
    }
    for key in [
        "Ap,OSEnvironment",
        "Ap,OSLongVersion",
        "Ap,OSReleaseType",
        "Ap,ProductMarketingVersion",
        "Ap,ProductType",
        "Ap,SDKPlatform",
        "Ap,Target",
        "Ap,TargetType",
        "Ap,Timestamp",
    ] {
        if let Some(v) = identity.get(key) {
            req.push((key.into(), v.clone()));
        }
    }
    if !req.iter().any(|(k, _)| k == "Ap,Timestamp")
        && let Some(ts) = identity.get("Info").and_then(|i| i.get("Ap,Timestamp"))
    {
        req.push(("Ap,Timestamp".into(), ts.clone()));
    }
    // When the identity's Info has RequiresUIDMode, Apple's TSS refuses the request (STATUS=69,
    // "This device isn't eligible for the requested build") unless it carries UID_MODE=false and
    // Ap,SikaFuse=0. libtatsu's tss_request_add_ap_tags sends the same pair.
    if identity
        .get("Info")
        .and_then(|i| i.get("RequiresUIDMode"))
        .and_then(Value::as_bool)
        == Some(true)
    {
        req.push(("UID_MODE".into(), Value::Bool(false)));
        req.push(("Ap,SikaFuse".into(), Value::Integer(0)));
    }

    let Some(manifest) = identity.get("Manifest").and_then(Value::as_dict) else {
        refuse!("BuildManifest identity has no Manifest");
    };

    const SKIP_COMPONENTS: [&str; 3] = ["BaseSystem", "RestoreRamDisk", "RestoreTrustCache"];
    let mut component_count = 0usize;

    for (key, entry) in manifest {
        if SKIP_COMPONENTS.contains(&key.as_str()) || key.starts_with("Cryptex") {
            continue;
        }
        let Some(entry_dict) = entry.as_dict() else {
            continue;
        };
        let info = entry.get("Info");
        if info
            .and_then(|i| i.get("IsFTAB"))
            .and_then(Value::as_bool)
            .unwrap_or(false)
        {
            continue;
        }
        let trusted = entry
            .get("Trusted")
            .and_then(Value::as_bool)
            .unwrap_or(false);
        let rules = info
            .and_then(|i| i.get("RestoreRequestRules"))
            .and_then(Value::as_array);
        if rules.is_none() && !trusted {
            continue;
        }
        if entry.get("Digest").is_none() && !trusted {
            continue;
        }

        let mut tss_entry: Vec<(String, Value)> = entry_dict
            .iter()
            .filter(|(k, _)| k != "Info")
            .cloned()
            .collect();

        if let Some(rules) = rules {
            apply_restore_request_rules(
                &mut tss_entry,
                rules,
                target.production_mode,
                target.security_mode,
            );
        } else {
            tss_entry.retain(|(k, _)| k != "EPRO" && k != "ESEC");
            tss_entry.push(("EPRO".into(), Value::Bool(target.production_mode)));
            tss_entry.push(("ESEC".into(), Value::Bool(target.security_mode)));
        }
        if trusted && !tss_entry.iter().any(|(k, _)| k == "Digest") {
            tss_entry.push(("Digest".into(), Value::Data(Vec::new())));
        }
        if !tss_entry.is_empty() {
            req.push((key.clone(), Value::Dict(tss_entry)));
            component_count += 1;
        }
    }

    if component_count == 0 {
        refuse!("BuildManifest identity produced zero TSS personalization components");
    }

    Ok(Value::Dict(req))
}

/// Parse an Apple TSS HTTP response body (`STATUS=0&MESSAGE=SUCCESS&REQUEST_STRING=...`)
/// and return the raw `ApImg4Ticket` DER bytes.
pub fn parse_response(body: &[u8]) -> Result<Vec<u8>> {
    let text = core::str::from_utf8(body)
        .map_err(|_| crate::Error::Refused("TSS response is not UTF-8".into()))?;

    let (header, request_string) = match text.split_once("&REQUEST_STRING=") {
        Some((h, r)) => (h, Some(r)),
        None => match text.strip_prefix("REQUEST_STRING=") {
            Some(r) => ("", Some(r)),
            None => (text, None),
        },
    };

    let mut status: Option<&str> = None;
    let mut message: Option<&str> = None;
    for part in header.split('&') {
        if let Some((k, v)) = part.split_once('=') {
            match k.trim() {
                "STATUS" => status = Some(v.trim()),
                "MESSAGE" => message = Some(v.trim()),
                _ => {}
            }
        }
    }

    if status != Some("0") {
        refuse!(
            "TSS refused personalization (STATUS={}, MESSAGE={})",
            status.unwrap_or("missing"),
            message.unwrap_or("unknown")
        );
    }

    let Some(xml) = request_string else {
        refuse!("TSS returned STATUS=0 without REQUEST_STRING");
    };
    let doc = plist::parse(xml.as_bytes())?;
    let Some(ticket) = doc.get("ApImg4Ticket").and_then(Value::as_data) else {
        refuse!("TSS response plist lacks ApImg4Ticket");
    };
    Ok(ticket.to_vec())
}

fn https_host(url: &str) -> Option<&str> {
    let rest = url.strip_prefix("https://")?;
    let authority = rest.split(['/', '?', '#']).next()?;
    if authority.is_empty() || authority.contains('@') {
        return None;
    }
    if authority.starts_with('[') {
        let end = authority.find(']')?;
        Some(&authority[..=end])
    } else {
        Some(authority.split(':').next()?)
    }
}

fn is_apple_tss_host(url: &str) -> bool {
    https_host(url).is_some_and(|h| h.eq_ignore_ascii_case("gs.apple.com"))
}

struct TempCaFile(PathBuf);

impl TempCaFile {
    fn write_apple_roots() -> Result<Self> {
        let suffix = hex(&random_bytes::<16>()?);
        let path = std::env::temp_dir().join(format!("aurora-stub-apple-ca-{suffix}.pem"));
        let mut f = OpenOptions::new()
            .write(true)
            .create_new(true)
            .mode(0o600)
            .open(&path)?;
        f.write_all(APPLE_ROOT_CA_PEM.as_bytes())?;
        Ok(Self(path))
    }

    fn path(&self) -> &Path {
        &self.0
    }
}

impl Drop for TempCaFile {
    fn drop(&mut self) {
        let _ = fs::remove_file(&self.0);
    }
}

/// POST a TSS XML request to `url` over authenticated HTTPS using `curl` and
/// extract `ApImg4Ticket`.
pub fn send_request(url: &str, cacert: Option<&Path>, xml_body: &[u8]) -> Result<Vec<u8>> {
    send_request_inner(url, cacert, xml_body, &[])
}

fn send_request_inner(
    url: &str,
    cacert: Option<&Path>,
    xml_body: &[u8],
    extra_env: &[(&str, &std::ffi::OsStr)],
) -> Result<Vec<u8>> {
    if !url.starts_with("https://") || https_host(url).is_none() {
        refuse!("--tss-url must use https:// (got {url:?})");
    }
    let bundled_ca = if cacert.is_none() && is_apple_tss_host(url) {
        Some(TempCaFile::write_apple_roots()?)
    } else {
        None
    };

    // `-q` must be the very first argument so `curl` ignores any ambient
    // `.curlrc` (such as a user config setting `insecure`).
    let mut cmd = Command::new("curl");
    cmd.arg("-q").args([
        "--silent",
        "--show-error",
        "--fail",
        "--max-time",
        "30",
        "--proto",
        "=https",
        "--proto-redir",
        "=https",
        "-H",
        "Cache-Control: no-cache",
        "-H",
        "Content-Type: text/xml; charset=\"utf-8\"",
        "-H",
        "Expect:",
        "-A",
        TSS_USER_AGENT,
        "--data-binary",
        "@-",
    ]);
    if let Some(ca) = cacert {
        cmd.arg("--cacert").arg(ca);
    } else if let Some(ca) = &bundled_ca {
        cmd.arg("--cacert").arg(ca.path());
    }
    for (k, v) in extra_env {
        cmd.env(k, v);
    }
    cmd.arg("--")
        .arg(url)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped());

    struct IgnoreSigpipe(libc::sighandler_t);
    impl IgnoreSigpipe {
        fn enter() -> Self {
            // SAFETY: changing SIGPIPE disposition takes integers only; restored on drop.
            let prev = unsafe { libc::signal(libc::SIGPIPE, libc::SIG_IGN) };
            Self(prev)
        }
    }
    impl Drop for IgnoreSigpipe {
        fn drop(&mut self) {
            if self.0 != libc::SIG_ERR {
                // SAFETY: restoring the previous SIGPIPE disposition.
                unsafe {
                    libc::signal(libc::SIGPIPE, self.0);
                }
            }
        }
    }

    let _sigpipe = IgnoreSigpipe::enter();
    let mut child = cmd.spawn()?;
    let stdin = child.stdin.take();
    let (write_res, out_res) = std::thread::scope(|s| {
        let writer = s.spawn(move || -> std::io::Result<()> {
            if let Some(mut stdin) = stdin {
                if let Err(e) = stdin.write_all(xml_body)
                    && e.kind() != std::io::ErrorKind::BrokenPipe
                {
                    return Err(e);
                }
            }
            Ok(())
        });
        let out_res = child.wait_with_output();
        let write_res = writer.join().unwrap_or(Ok(()));
        (write_res, out_res)
    });
    let out = out_res?;
    if !out.status.success() {
        let code = out
            .status
            .code()
            .map(|c| c.to_string())
            .unwrap_or_else(|| "signal".into());
        refuse!(
            "TSS request to {url} failed (curl exit {code}): {}",
            String::from_utf8_lossy(&out.stderr).trim()
        );
    }
    write_res?;
    parse_response(&out.stdout)
}

fn verify_manifest_identity(
    ticket: &[u8],
    kind_label: &str,
    expected_board: u64,
    expected_chip: u64,
    expected_sdom: Option<u64>,
) -> Result<Manifest> {
    let manifest = Manifest::parse(ticket)?;
    let prop_int = |k: &str| manifest.property(k).and_then(image4::Value::int);

    if prop_int("BORD") != Some(expected_board) {
        refuse!(
            "{kind_label} BORD ({:?}) does not match target {expected_board:#x}",
            prop_int("BORD")
        );
    }
    if prop_int("CHIP") != Some(expected_chip) {
        refuse!(
            "{kind_label} CHIP ({:?}) does not match target {expected_chip:#x}",
            prop_int("CHIP")
        );
    }
    if let Some(sdom) = expected_sdom
        && prop_int("SDOM") != Some(sdom)
    {
        refuse!(
            "{kind_label} SDOM ({:?}) does not match target {sdom:#x}",
            prop_int("SDOM")
        );
    }
    Ok(manifest)
}

/// Verify a personalized `ApImg4Ticket` against the target hardware and nonce.
pub fn verify_ticket(
    ticket: &[u8],
    expected_board: u64,
    expected_chip: u64,
    expected_sdom: Option<u64>,
    expected_ecid: Option<u64>,
    expected_nonce: Option<&[u8]>,
) -> Result<(Manifest, u64)> {
    let manifest = verify_manifest_identity(
        ticket,
        "personalized ticket",
        expected_board,
        expected_chip,
        expected_sdom,
    )?;
    let Some(ecid) = manifest.property("ECID").and_then(image4::Value::int) else {
        refuse!("ticket has no ECID property (expected a personalized ApImg4Ticket, not a global ticket)");
    };
    if let Some(want_ecid) = expected_ecid
        && ecid != want_ecid
    {
        refuse!("personalized ticket ECID does not match target ECID");
    }
    if let Some(nonce) = expected_nonce {
        let bnch = manifest.property("BNCH").and_then(image4::Value::bytes);
        if bnch != Some(nonce) {
            refuse!("personalized ticket BNCH does not match requested ApNonce");
        }
    }
    Ok((manifest, ecid))
}

/// Verify an Apple-signed Global manifest (`apticket.<class>.im4m`) used for
/// Permissive Security (`smb0=1`) boots.
pub fn verify_global_ticket(
    ticket: &[u8],
    expected_board: u64,
    expected_chip: u64,
    expected_sdom: Option<u64>,
) -> Result<Manifest> {
    let manifest = verify_manifest_identity(
        ticket,
        "global manifest",
        expected_board,
        expected_chip,
        expected_sdom,
    )?;
    if manifest.property("ECID").is_some() {
        refuse!("expected a global manifest (no ECID) for Permissive Security, got a personalized ticket");
    }
    if manifest.property("BNCH").is_some() {
        refuse!("expected a global manifest (no BNCH) for Permissive Security");
    }
    Ok(manifest)
}

fn clean_boot_rel_path(raw: &str) -> Result<String> {
    let trimmed = raw.trim().trim_start_matches("./");
    if trimmed.is_empty()
        || trimmed.starts_with('/')
        || trimmed.split('/').any(|p| p.is_empty() || p == "." || p == "..")
    {
        refuse!("unsafe bootcaches.plist destination path {raw:?}");
    }
    Ok(trimmed.to_string())
}

/// Normalized non-IMG4 paths declared in `usr/standalone/bootcaches.plist`
/// (`ManifestRule == 0` BootObjects and `ExtraPaths` destinations) resolved
/// for the selected BuildManifest identity so `boot::check_dir` agrees with
/// `build_boot_dir`.
#[derive(Default)]
pub(crate) struct BootLayout {
    raw_boot_objects: BTreeSet<String>,
    img4_files: BTreeSet<String>,
    extra_prefixes: Vec<String>,
}

impl BootLayout {
    /// Whether `rel_path` (relative to `boot/<nsih>/`) is a raw (`ManifestRule == 0`)
    /// BootObject (such as `Ap,ExclaveOS.dmg` or `ftab.bin`) rather than a
    /// stitched IMG4 (`ManifestRule == 1`).
    pub(crate) fn is_raw_boot_object(&self, rel_path: &str) -> bool {
        let lower = rel_path.to_ascii_lowercase();
        !self.img4_files.contains(&lower) && self.raw_boot_objects.contains(&lower)
    }

    /// Whether `rel_path` falls under a `bless2.ExtraPaths` raw copy tree.
    pub(crate) fn is_extra_path(&self, rel_path: &str) -> bool {
        let lower = rel_path.to_ascii_lowercase();
        !self.img4_files.contains(&lower)
            && self
                .extra_prefixes
                .iter()
                .any(|prefix| lower.starts_with(prefix))
    }
}

/// Extract the raw (`ManifestRule == 0`), stitched (`ManifestRule == 1`), and
/// `ExtraPaths` destination layout from `bootcaches.plist`, filtered to the
/// components present in `identity` when a selected `BuildIdentity` is known.
pub(crate) fn boot_layout_for_identity(
    bootcaches_xml: &[u8],
    identity: Option<&Value>,
) -> Result<BootLayout> {
    let mut layout = BootLayout::default();
    let bootcaches = plist::parse(bootcaches_xml)?;
    let Some(bless2) = bootcaches.get("bless2") else {
        return Ok(layout);
    };
    let id_manifest = identity.and_then(|id| id.get("Manifest").and_then(Value::as_dict));
    if let Some(boot_objects) = bless2.get("BootObjects").and_then(Value::as_dict) {
        for (key, spec) in boot_objects {
            if let Some(manifest) = id_manifest {
                let present = manifest
                    .iter()
                    .find(|(k, _)| k == key)
                    .and_then(|(_, v)| v.string_at(&["Info", "Path"]))
                    .is_some();
                if !present {
                    continue;
                }
            }
            let Some(dest_raw) = spec.string_at(&["DestinationPath"]) else {
                continue;
            };
            let Ok(dest) = clean_boot_rel_path(dest_raw) else {
                continue;
            };
            let lower = dest.to_ascii_lowercase();
            match spec
                .get("ManifestRule")
                .and_then(Value::as_int)
                .unwrap_or(1)
            {
                0 => {
                    layout.raw_boot_objects.insert(lower);
                }
                1 => {
                    layout.img4_files.insert(lower);
                }
                _ => {}
            }
        }
    }
    if let Some(extra_paths) = bless2.get("ExtraPaths").and_then(Value::as_array) {
        for spec in extra_paths {
            let Some(dst_raw) = spec.string_at(&["DestinationPath"]) else {
                continue;
            };
            let trimmed = dst_raw.trim().trim_start_matches("./").trim_end_matches('/');
            if let Ok(clean) = clean_boot_rel_path(trimmed) {
                layout
                    .extra_prefixes
                    .push(format!("{}/", clean.to_ascii_lowercase()));
            }
        }
    }
    Ok(layout)
}

/// Stitch every `bootcaches.plist` `bless2.BootObjects` entry present in
/// `identity` and `bundle` against `ticket`, producing the contents of
/// `boot/<nsih>/`.
pub fn build_boot_dir(
    bootcaches_xml: &[u8],
    identity: &Value,
    bundle: &[firmware::Item],
    ticket: &[u8],
    manifest: &Manifest,
    ecid: u64,
) -> Result<PersonalizedBoot> {
    let bootcaches = plist::parse(bootcaches_xml)?;
    let Some(bless2) = bootcaches.get("bless2") else {
        refuse!("bootcaches.plist lacks bless2 dictionary");
    };
    let Some(boot_objects) = bless2.get("BootObjects").and_then(Value::as_dict) else {
        refuse!("bootcaches.plist lacks bless2.BootObjects");
    };
    let Some(id_manifest) = identity.get("Manifest").and_then(Value::as_dict) else {
        refuse!("BuildManifest identity lacks Manifest");
    };

    let mut bundle_files: BTreeMap<&str, &[u8]> = BTreeMap::new();
    for item in bundle {
        if let firmware::Item::File(path, bytes) = item {
            bundle_files.insert(path.as_str(), bytes.as_slice());
        }
    }

    let mut id_map: BTreeMap<&str, &Value> = BTreeMap::new();
    for (k, v) in id_manifest {
        id_map.insert(k.as_str(), v);
    }

    let mut files: Vec<(String, Vec<u8>)> = Vec::new();
    let mut written_paths: BTreeSet<String> = BTreeSet::new();
    let mut layout = BootLayout::default();
    let mut stitched_count = 0usize;
    let mut raw_count = 0usize;

    for (key, spec) in boot_objects {
        let Some(entry) = id_map.get(key.as_str()) else {
            continue;
        };
        let Some(src_path) = entry.string_at(&["Info", "Path"]) else {
            continue;
        };
        let Some(raw) = bundle_files.get(src_path) else {
            continue;
        };
        let Some(dest_raw) = spec.string_at(&["DestinationPath"]) else {
            refuse!("bootcaches.plist BootObjects.{key} lacks DestinationPath");
        };
        let dest = clean_boot_rel_path(dest_raw)?;
        let dest_key = dest.to_ascii_lowercase();
        if !written_paths.insert(dest_key.clone()) {
            refuse!("bootcaches.plist maps multiple BootObjects to {dest}");
        }
        let rule = spec
            .get("ManifestRule")
            .and_then(Value::as_int)
            .unwrap_or(1);

        let payload = match rule {
            1 => {
                let im4p = Im4p::parse(raw).map_err(|_| {
                    crate::Error::Refused(format!("{src_path} is not a valid IM4P"))
                })?;
                let tag: [u8; 4] = match entry.string_at(&["Info", "Img4PayloadType"]) {
                    Some(t) => t.as_bytes().try_into().map_err(|_| {
                        crate::Error::Refused(format!("{key}: bad Img4PayloadType {t:?}"))
                    })?,
                    None => im4p.kind,
                };
                let normalized = im4p.with_tag(tag);
                let digest = sha384(&normalized);
                let tag_text = String::from_utf8_lossy(&tag);
                if manifest.digest(&tag_text) != Some(&digest[..]) {
                    refuse!(
                        "personalized ticket does not sign {key} ({src_path}) as {tag_text}"
                    );
                }
                layout.img4_files.insert(dest_key);
                stitched_count += 1;
                image4::stitch_img4(&normalized, ticket)?
            }
            0 => {
                layout.raw_boot_objects.insert(dest_key);
                raw_count += 1;
                raw.to_vec()
            }
            other => refuse!("unsupported bootcaches.plist ManifestRule {other} for {key}"),
        };

        files.push((dest, payload));
    }

    if stitched_count == 0 {
        refuse!("no bootcaches.plist BootObjects matched this BuildManifest identity");
    }

    // Copy any ExtraPaths (such as ./centauri/ -> ./usr/standalone/firmware/Centauri/)
    // present in the bundle.
    if let Some(extra_paths) = bless2.get("ExtraPaths").and_then(Value::as_array) {
        for spec in extra_paths {
            let (Some(src_raw), Some(dst_raw)) = (
                spec.string_at(&["SourcePath"]),
                spec.string_at(&["DestinationPath"]),
            ) else {
                continue;
            };
            let src_prefix = src_raw.trim().trim_start_matches("./");
            let dst_prefix = dst_raw.trim().trim_start_matches("./").trim_end_matches('/');
            if src_prefix.is_empty() || dst_prefix.is_empty() {
                continue;
            }
            if let Ok(clean) = clean_boot_rel_path(dst_prefix) {
                layout
                    .extra_prefixes
                    .push(format!("{}/", clean.to_ascii_lowercase()));
            }
            for (bpath, bytes) in &bundle_files {
                if let Some(tail) = bpath.strip_prefix(src_prefix) {
                    let dest = clean_boot_rel_path(&format!("{dst_prefix}/{tail}"))?;
                    if written_paths.insert(dest.to_lowercase()) {
                        files.push((dest, bytes.to_vec()));
                    }
                }
            }
        }
    }

    files.push((
        "System/Library/Caches/apticket.der".into(),
        ticket.to_vec(),
    ));

    let nsih = hex_upper(&sha384(ticket));
    Ok(PersonalizedBoot {
        ticket: ticket.to_vec(),
        nsih,
        ecid,
        files,
        stitched_count,
        raw_count,
        layout,
    })
}

/// Offline boot-directory materialization using the IPSW's Apple-signed
/// Global manifest (`apticket.<device_class>.im4m`), required when booting in
/// Permissive Security (`smb0=1`) with an enrolled custom Stage 1 (`coih`).
pub fn materialize_global(
    plan: &firmware::Plan,
    apticket_override: Option<&[u8]>,
) -> Result<GlobalBoot> {
    let expected_board = identity_hex_u64(&plan.identity, "ApBoardID")?;
    let expected_chip = identity_hex_u64(&plan.identity, "ApChipID")?;
    let expected_sdom = plan
        .identity
        .string_at(&["ApSecurityDomain"])
        .and_then(|s| parse_u64(s, "ApSecurityDomain").ok());

    let ticket_name = format!("apticket.{}.im4m", plan.release.device_class);
    let ticket: &[u8] = match apticket_override {
        Some(bytes) => bytes,
        None => plan
            .bundle
            .iter()
            .find_map(|item| match item {
                firmware::Item::File(path, bytes) if path.eq_ignore_ascii_case(&ticket_name) => {
                    Some(bytes.as_slice())
                }
                _ => None,
            })
            .ok_or_else(|| {
                crate::Error::Refused(format!(
                    "Restore bundle does not contain global manifest {ticket_name}"
                ))
            })?,
    };

    let manifest = verify_global_ticket(ticket, expected_board, expected_chip, expected_sdom)?;
    Ok(GlobalBoot(build_boot_dir(
        &plan.bootcaches,
        &plan.identity,
        &plan.bundle,
        ticket,
        &manifest,
        0,
    )?))
}

/// Complete Linux-side personalization: either verify a pre-fetched `apticket`
/// or query Apple's TSS, then stitch all `bootcaches.plist` objects.
#[allow(clippy::too_many_arguments)]
pub fn personalize(
    plan: &firmware::Plan,
    target: Option<&TargetIdentity>,
    apticket_override: Option<&[u8]>,
    tss_url: &str,
    tss_cacert: Option<&Path>,
) -> Result<PersonalizedBoot> {
    let expected_board = identity_hex_u64(&plan.identity, "ApBoardID")?;
    let expected_chip = identity_hex_u64(&plan.identity, "ApChipID")?;
    let expected_sdom = target
        .and_then(|t| t.security_domain)
        .or_else(|| {
            plan.identity
                .string_at(&["ApSecurityDomain"])
                .and_then(|s| parse_u64(s, "ApSecurityDomain").ok())
        });

    let (ticket, expected_ecid, expected_nonce) = match apticket_override {
        Some(bytes) => (
            bytes.to_vec(),
            target.map(|t| t.ecid),
            None,
        ),
        None => {
            let Some(target) = target else {
                refuse!(
                    "personalization requires a target ECID: pass --isc <iSCPreboot>, --ecid <hex>, or --apticket <im4m> (or --no-personalize to skip boot directories)"
                );
            };
            let req = build_request(&plan.identity, target)?;
            let xml = plist::to_xml(&req);
            println!(
                "Personalizing via TSS ({tss_url}, board {expected_board:#x}, chip {expected_chip:#x})"
            );
            let ticket = send_request(tss_url, tss_cacert, &xml)?;
            (ticket, Some(target.ecid), Some(target.ap_nonce.as_slice()))
        }
    };

    let (manifest, ecid) = verify_ticket(
        &ticket,
        expected_board,
        expected_chip,
        expected_sdom,
        expected_ecid,
        expected_nonce,
    )?;

    build_boot_dir(
        &plan.bootcaches,
        &plan.identity,
        &plan.bundle,
        &ticket,
        &manifest,
        ecid,
    )
}

#[cfg(test)]
pub(crate) mod test_tls {
    use std::fs;
    use std::io::{BufRead, BufReader};
    use std::net::SocketAddr;
    use std::path::{Path, PathBuf};
    use std::process::{Child, Command, Stdio};

    pub(crate) struct TlsProxy {
        child: Child,
        cert_dir: PathBuf,
        cert: PathBuf,
        pub(crate) url: String,
    }

    impl TlsProxy {
        /// Start a one-shot local TLS 1.2/1.3 frontend on `127.0.0.1:0` with a
        /// fresh self-signed certificate for `127.0.0.1`, forwarding one
        /// connection to `backend` (or closing after handshake if `None`).
        pub(crate) fn start(backend: Option<SocketAddr>) -> Self {
            let suffix = super::hex(&super::random_bytes::<8>().unwrap());
            let cert_dir = std::env::temp_dir().join(format!(
                "aurora-stub-test-tls-{}-{suffix}",
                std::process::id()
            ));
            fs::create_dir_all(&cert_dir).unwrap();
            let cnf = cert_dir.join("openssl.cnf");
            let cert = cert_dir.join("cert.pem");
            let key = cert_dir.join("key.pem");
            fs::write(
                &cnf,
                "[req]\n\
                 distinguished_name = dn\n\
                 x509_extensions = v3_ext\n\
                 prompt = no\n\
                 [dn]\n\
                 CN = 127.0.0.1\n\
                 [v3_ext]\n\
                 basicConstraints = critical,CA:TRUE\n\
                 keyUsage = critical,digitalSignature,keyEncipherment,keyCertSign\n\
                 extendedKeyUsage = serverAuth\n\
                 subjectAltName = IP:127.0.0.1\n",
            )
            .unwrap();
            let status = Command::new("openssl")
                .args([
                    "req",
                    "-x509",
                    "-newkey",
                    "ec",
                    "-pkeyopt",
                    "ec_paramgen_curve:prime256v1",
                    "-nodes",
                    "-days",
                    "1",
                    "-config",
                ])
                .arg(&cnf)
                .arg("-keyout")
                .arg(&key)
                .arg("-out")
                .arg(&cert)
                .stdout(Stdio::null())
                .stderr(Stdio::piped())
                .status()
                .expect("openssl required for HTTPS TSS tests");
            assert!(status.success(), "openssl cert generation failed");

            let script = r#"
import socket, ssl, sys, threading

cert, key, backend_port = sys.argv[1], sys.argv[2], int(sys.argv[3])
ctx = ssl.SSLContext(ssl.PROTOCOL_TLS_SERVER)
ctx.load_cert_chain(certfile=cert, keyfile=key)

srv = socket.socket(socket.AF_INET, socket.SOCK_STREAM)
srv.setsockopt(socket.SOL_SOCKET, socket.SO_REUSEADDR, 1)
srv.bind(("127.0.0.1", 0))
srv.listen(1)
print(srv.getsockname()[1], flush=True)

conn, _ = srv.accept()
srv.close()
try:
    tls = ctx.wrap_socket(conn, server_side=True)
    # In TLS 1.3, server-side wrap_socket returns before the client validates
    # the server certificate and sends its alert; wait for the first byte of
    # application data so a rejected handshake never connects to the backend.
    first = tls.recv(16384)
except (ssl.SSLError, OSError):
    conn.close()
    sys.exit(0)

if not first or backend_port == 0:
    tls.close()
    sys.exit(0)

up = socket.create_connection(("127.0.0.1", backend_port))
up.sendall(first)

def pump(src, dst, shutdown_write):
    try:
        while True:
            data = src.recv(16384)
            if not data:
                break
            dst.sendall(data)
    except OSError:
        pass
    finally:
        if shutdown_write:
            try:
                dst.shutdown(socket.SHUT_WR)
            except OSError:
                pass

t1 = threading.Thread(target=pump, args=(tls, up, True))
t2 = threading.Thread(target=pump, args=(up, tls, True))
t1.start()
t2.start()
t1.join()
t2.join()
try:
    tls.close()
except OSError:
    pass
try:
    up.close()
except OSError:
    pass
"#;
            let backend_port = backend.map_or(0, |a| a.port()).to_string();
            let mut child = Command::new("python3")
                .args(["-I", "-c", script])
                .arg(&cert)
                .arg(&key)
                .arg(&backend_port)
                .stdin(Stdio::null())
                .stdout(Stdio::piped())
                .stderr(Stdio::inherit())
                .spawn()
                .expect("python3 required for HTTPS TSS tests");
            let stdout = child.stdout.take().unwrap();
            let mut line = String::new();
            BufReader::new(stdout).read_line(&mut line).unwrap();
            let port: u16 = line.trim().parse().expect("TLS proxy port");
            Self {
                child,
                cert_dir,
                cert,
                url: format!("https://127.0.0.1:{port}/TSS/controller?action=2"),
            }
        }

        pub(crate) fn ca_cert(&self) -> &Path {
            &self.cert
        }

        pub(crate) fn join(mut self) {
            let status = self.child.wait().unwrap();
            assert!(status.success(), "TLS proxy exited with {status}");
        }
    }

    impl Drop for TlsProxy {
        fn drop(&mut self) {
            let _ = self.child.kill();
            let _ = self.child.wait();
            let _ = fs::remove_dir_all(&self.cert_dir);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::io::{BufRead, BufReader};
    use std::net::TcpListener;
    use std::thread;

    use crate::image4::tests::{im4m, im4p, int, octets};

    fn der_u64(v: u64) -> Vec<u8> {
        let bytes = v.to_be_bytes();
        let first = bytes.iter().position(|&b| b != 0).unwrap_or(7);
        let mut slice = bytes[first..].to_vec();
        if slice[0] & 0x80 != 0 {
            slice.insert(0, 0);
        }
        let mut out = vec![0x02, slice.len() as u8];
        out.extend_from_slice(&slice);
        out
    }

    fn der_bool(b: bool) -> Vec<u8> {
        vec![0x01, 0x01, if b { 0xff } else { 0x00 }]
    }

    fn sample_identity(ibot_digest: [u8; 48], dcp2_digest: [u8; 48]) -> Value {
        Value::Dict(vec![
            ("ApBoardID".into(), Value::String("0x28".into())),
            ("ApChipID".into(), Value::String("0x8112".into())),
            ("ApSecurityDomain".into(), Value::String("0x01".into())),
            ("UniqueBuildID".into(), Value::Data(vec![0x11; 20])),
            (
                "Ap,OSLongVersion".into(),
                Value::String("26.2.123.0.0,0".into()),
            ),
            (
                "Info".into(),
                Value::Dict(vec![
                    ("DeviceClass".into(), Value::String("j413ap".into())),
                    ("RestoreBehavior".into(), Value::String("Erase".into())),
                    ("Variant".into(), Value::String("macOS Customer".into())),
                    ("Ap,Timestamp".into(), Value::Integer(1_700_000_000)),
                ]),
            ),
            (
                "Manifest".into(),
                Value::Dict(vec![
                    (
                        "iBoot".into(),
                        Value::Dict(vec![
                            ("Digest".into(), Value::Data(ibot_digest.to_vec())),
                            ("Trusted".into(), Value::Bool(true)),
                            (
                                "Info".into(),
                                Value::Dict(vec![
                                    (
                                        "Path".into(),
                                        Value::String(
                                            "Firmware/all_flash/iBoot.j413.RELEASE.im4p".into(),
                                        ),
                                    ),
                                    ("Personalize".into(), Value::Bool(true)),
                                    (
                                        "RestoreRequestRules".into(),
                                        Value::Array(vec![
                                            Value::Dict(vec![
                                                (
                                                    "Conditions".into(),
                                                    Value::Dict(vec![
                                                        (
                                                            "ApRawProductionMode".into(),
                                                            Value::Bool(true),
                                                        ),
                                                        (
                                                            "ApRequiresImage4".into(),
                                                            Value::Bool(true),
                                                        ),
                                                    ]),
                                                ),
                                                (
                                                    "Actions".into(),
                                                    Value::Dict(vec![(
                                                        "EPRO".into(),
                                                        Value::Bool(true),
                                                    )]),
                                                ),
                                            ]),
                                            Value::Dict(vec![
                                                (
                                                    "Conditions".into(),
                                                    Value::Dict(vec![
                                                        (
                                                            "ApRawSecurityMode".into(),
                                                            Value::Bool(true),
                                                        ),
                                                        (
                                                            "ApRequiresImage4".into(),
                                                            Value::Bool(true),
                                                        ),
                                                    ]),
                                                ),
                                                (
                                                    "Actions".into(),
                                                    Value::Dict(vec![(
                                                        "ESEC".into(),
                                                        Value::Bool(true),
                                                    )]),
                                                ),
                                            ]),
                                        ]),
                                    ),
                                ]),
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
                                    (
                                        "Path".into(),
                                        Value::String("Firmware/dcp/ipad14dcp.im4p".into()),
                                    ),
                                    ("Img4PayloadType".into(), Value::String("dcp2".into())),
                                    ("Personalize".into(), Value::Bool(true)),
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
                ]),
            ),
        ])
    }

    fn sample_bootcaches() -> Vec<u8> {
        plist::to_xml(&Value::Dict(vec![(
            "bless2".into(),
            Value::Dict(vec![(
                "BootObjects".into(),
                Value::Dict(vec![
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
                    (
                        "SEP".into(),
                        Value::Dict(vec![
                            (
                                "DestinationPath".into(),
                                Value::String(
                                    "./usr/standalone/firmware/sep-firmware.img4".into(),
                                ),
                            ),
                            ("ManifestRule".into(), Value::Integer(1)),
                        ]),
                    ),
                ]),
            )]),
        )]))
    }

    #[test]
    fn builds_tss_request_and_applies_restore_request_rules() {
        let ibot = im4p(b"ibot", b"iboot-payload");
        let dcpf = im4p(b"dcpf", b"dcp-payload");
        let ibot_d = sha384(&ibot);
        let dcp2_d = Im4p::parse(&dcpf).unwrap().digest_as(*b"dcp2");
        let id = sample_identity(ibot_d, dcp2_d);

        let target = TargetIdentity {
            ecid: 0x1234_5678_9abc,
            board_id: Some(0x28),
            chip_id: Some(0x8112),
            security_domain: Some(1),
            production_mode: true,
            security_mode: true,
            ap_nonce: [0xaa; 32],
            sep_nonce: [0xbb; 20],
        };

        let req = build_request(&id, &target).unwrap();
        assert_eq!(req.get("@ApImg4Ticket"), Some(&Value::Bool(true)));
        assert_eq!(
            req.get("ApECID"),
            Some(&Value::Integer(0x1234_5678_9abc))
        );
        assert_eq!(req.get("ApBoardID"), Some(&Value::Integer(0x28)));
        assert_eq!(req.get("ApChipID"), Some(&Value::Integer(0x8112)));
        assert_eq!(req.get("ApSecurityDomain"), Some(&Value::Integer(1)));
        assert_eq!(req.get("ApNonce"), Some(&Value::Data(vec![0xaa; 32])));
        assert_eq!(req.get("BaseSystem"), None);

        let iboot_req = req.get("iBoot").unwrap();
        assert_eq!(iboot_req.get("Info"), None);
        assert_eq!(iboot_req.get("EPRO"), Some(&Value::Bool(true)));
        assert_eq!(iboot_req.get("ESEC"), Some(&Value::Bool(true)));

        let dcp_req = req.get("Ap,DCP2").unwrap();
        assert_eq!(dcp_req.get("EPRO"), Some(&Value::Bool(true)));
        assert_eq!(dcp_req.get("ESEC"), Some(&Value::Bool(true)));
    }

    #[test]
    fn requires_uid_mode_adds_uid_mode_and_sika_fuse() {
        let ibot = im4p(b"ibot", b"iboot-payload");
        let dcpf = im4p(b"dcpf", b"dcp-payload");
        let ibot_d = sha384(&ibot);
        let dcp2_d = Im4p::parse(&dcpf).unwrap().digest_as(*b"dcp2");
        let target = TargetIdentity {
            ecid: 0x1234_5678_9abc,
            board_id: Some(0x28),
            chip_id: Some(0x8112),
            security_domain: Some(1),
            production_mode: true,
            security_mode: true,
            ap_nonce: [0xaa; 32],
            sep_nonce: [0xbb; 20],
        };

        // Without RequiresUIDMode the request carries neither key.
        let id = sample_identity(ibot_d, dcp2_d);
        let req = build_request(&id, &target).unwrap();
        assert_eq!(req.get("UID_MODE"), None);
        assert_eq!(req.get("Ap,SikaFuse"), None);

        // With Info.RequiresUIDMode = true the request carries UID_MODE = false and
        // Ap,SikaFuse = 0, as libtatsu sends them; Apple's TSS answers STATUS=69 otherwise.
        let mut id = sample_identity(ibot_d, dcp2_d);
        let Value::Dict(top) = &mut id else { unreachable!() };
        let (_, info) = top.iter_mut().find(|(k, _)| k == "Info").unwrap();
        let Value::Dict(info) = info else { unreachable!() };
        info.push(("RequiresUIDMode".into(), Value::Bool(true)));
        let req = build_request(&id, &target).unwrap();
        assert_eq!(req.get("UID_MODE"), Some(&Value::Bool(false)));
        assert_eq!(req.get("Ap,SikaFuse"), Some(&Value::Integer(0)));
    }

    #[test]
    fn parses_tss_success_and_error_responses() {
        let ticket_bytes = vec![0x30, 0x05, 0x16, 0x03, b'a', b'b', b'c'];
        let xml = String::from_utf8(plist::to_xml(&Value::Dict(vec![
            ("ApImg4Ticket".into(), Value::Data(ticket_bytes.clone())),
            ("Note".into(), Value::String("a & b".into())),
        ])))
        .unwrap();
        let body = format!("STATUS=0&MESSAGE=SUCCESS&REQUEST_STRING={xml}");
        assert_eq!(parse_response(body.as_bytes()).unwrap(), ticket_bytes);

        let err = parse_response(b"STATUS=94&MESSAGE=This device isn't eligible for the requested build.");
        assert!(err.is_err());
        assert!(err.unwrap_err().to_string().contains("STATUS=94"));
    }

    #[test]
    fn verifies_ticket_and_stitches_boot_dir_with_tag_rewrite() {
        let ibot = im4p(b"ibot", b"iboot-payload");
        let dcpf = im4p(b"dcpf", b"dcp-payload");
        let ibot_d = sha384(&ibot);
        let dcp2_d = Im4p::parse(&dcpf).unwrap().digest_as(*b"dcp2");
        let id = sample_identity(ibot_d, dcp2_d);
        let nonce = [0x42u8; 32];
        let ecid = 0x1234_5678_9abc;

        let ticket = im4m(
            &[
                (b"BORD", int(0x28)),
                (b"CHIP", der_u64(0x8112)),
                (b"SDOM", int(1)),
                (b"ECID", der_u64(ecid)),
                (b"BNCH", octets(&nonce)),
                (b"CPRO", der_bool(true)),
                (b"CSEC", der_bool(true)),
            ],
            &[(b"ibot", ibot_d), (b"dcp2", dcp2_d)],
        );

        let isc_id = identity_from_apticket(&ticket).unwrap();
        assert_eq!(isc_id.ecid, ecid);
        assert_eq!(isc_id.board_id, 0x28);
        assert_eq!(isc_id.chip_id, 0x8112);
        assert!(isc_id.production_mode);
        assert!(isc_id.security_mode);

        let (m, verified_ecid) =
            verify_ticket(&ticket, 0x28, 0x8112, Some(1), Some(ecid), Some(&nonce)).unwrap();
        assert_eq!(verified_ecid, ecid);

        // Wrong ECID or wrong BNCH is refused.
        assert!(verify_ticket(&ticket, 0x28, 0x8112, Some(1), Some(ecid + 1), Some(&nonce)).is_err());
        assert!(verify_ticket(&ticket, 0x28, 0x8112, Some(1), Some(ecid), Some(&[0x99; 32])).is_err());

        let bundle = vec![
            firmware::Item::File("Firmware/all_flash/iBoot.j413.RELEASE.im4p".into(), ibot),
            firmware::Item::File("Firmware/dcp/ipad14dcp.im4p".into(), dcpf),
        ];
        let boot = build_boot_dir(&sample_bootcaches(), &id, &bundle, &ticket, &m, ecid).unwrap();
        assert_eq!(boot.stitched_count, 2);
        assert_eq!(boot.nsih, hex_upper(&sha384(&ticket)));

        let dcp_file = boot
            .files
            .iter()
            .find(|(p, _)| p == "usr/standalone/firmware/FUD/DCP.img4")
            .unwrap();
        let parsed = image4::Img4::parse(&dcp_file.1).unwrap();
        assert_eq!(&parsed.im4p.kind, b"dcp2");
        assert_eq!(parsed.im4m, ticket.as_slice());
        assert_eq!(m.digest("dcp2"), Some(&sha384(parsed.im4p.raw)[..]));
    }

    #[test]
    fn default_tss_url_is_https_and_rejects_plain_http() {
        assert_eq!(
            DEFAULT_TSS_URL,
            "https://gs.apple.com/TSS/controller?action=2"
        );
        assert!(is_apple_tss_host(DEFAULT_TSS_URL));
        assert!(is_apple_tss_host("https://GS.APPLE.COM:443/TSS/controller?action=2"));
        assert!(!is_apple_tss_host("https://gs.apple.com@evil.example/TSS"));
        assert!(!is_apple_tss_host("https://gs.apple.com.evil.example/TSS"));
        assert!(!is_apple_tss_host("https://127.0.0.1:4443/TSS"));
        assert_eq!(
            APPLE_ROOT_CA_PEM.matches("-----BEGIN CERTIFICATE-----").count(),
            3
        );

        let err = send_request("http://gs.apple.com/TSS/controller?action=2", None, b"<plist/>")
            .unwrap_err();
        assert!(err.to_string().contains("https://"), "got: {err}");

        let err = send_request("http://127.0.0.1:9999/TSS/controller?action=2", None, b"<plist/>")
            .unwrap_err();
        assert!(err.to_string().contains("https://"), "got: {err}");

        // Invalid --ecid errors must not echo the user-supplied value.
        let err = parse_u64("0x123456789ABCDEFZ", "--ecid").unwrap_err();
        assert!(!err.to_string().contains("123456789ABCDEFZ"), "got: {err}");
    }

    #[test]
    fn send_request_roundtrips_over_https_and_rejects_untrusted_cert() {
        let ibot = im4p(b"ibot", b"mock-iboot");
        let ibot_d = sha384(&ibot);
        let nonce = [0x77u8; 32];
        let ecid = 0xfeed_beef_0001;
        let ticket = im4m(
            &[
                (b"BORD", int(0x28)),
                (b"CHIP", der_u64(0x8112)),
                (b"SDOM", int(1)),
                (b"ECID", der_u64(ecid)),
                (b"BNCH", octets(&nonce)),
            ],
            &[(b"ibot", ibot_d)],
        );
        let ticket_for_server = ticket.clone();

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
            assert_eq!(req.get("@ApImg4Ticket"), Some(&Value::Bool(true)));
            assert_eq!(req.get("ApECID"), Some(&Value::Integer(i128::from(ecid))));

            let resp_xml = String::from_utf8(plist::to_xml(&Value::Dict(vec![(
                "ApImg4Ticket".into(),
                Value::Data(ticket_for_server),
            )])))
            .unwrap();
            let resp_body = format!("STATUS=0&MESSAGE=SUCCESS&REQUEST_STRING={resp_xml}");
            let http = format!(
                "HTTP/1.1 200 OK\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{resp_body}",
                resp_body.len()
            );
            stream.write_all(http.as_bytes()).unwrap();
        });

        let proxy = test_tls::TlsProxy::start(Some(addr));
        let req_xml = plist::to_xml(&Value::Dict(vec![
            ("@ApImg4Ticket".into(), Value::Bool(true)),
            ("ApECID".into(), Value::Integer(i128::from(ecid))),
        ]));
        let got = send_request(&proxy.url, Some(proxy.ca_cert()), &req_xml).unwrap();
        proxy.join();
        handle.join().unwrap();
        assert_eq!(got, ticket);

        // Without --tss-cacert, the self-signed TLS server must be rejected
        // with a certificate verification error (curl exit 60), even when an
        // ambient `.curlrc` sets `insecure`, and must never reach the backend.
        let curl_home = std::env::temp_dir().join(format!(
            "aurora-stub-curlrc-test-{}-{}",
            std::process::id(),
            hex(&random_bytes::<8>().unwrap())
        ));
        fs::create_dir_all(&curl_home).unwrap();
        fs::write(curl_home.join(".curlrc"), b"insecure\n").unwrap();

        let untrusted_listener = TcpListener::bind("127.0.0.1:0").unwrap();
        untrusted_listener.set_nonblocking(true).unwrap();
        let untrusted_addr = untrusted_listener.local_addr().unwrap();
        let untrusted = test_tls::TlsProxy::start(Some(untrusted_addr));
        let err = send_request_inner(
            &untrusted.url,
            None,
            &req_xml,
            &[("CURL_HOME", curl_home.as_os_str())],
        )
        .unwrap_err();
        untrusted.join();
        let _ = fs::remove_dir_all(&curl_home);
        assert!(
            err.to_string().contains("curl exit 60"),
            "expected TLS certificate verification failure (curl exit 60), got: {err}"
        );
        assert!(
            untrusted_listener.accept().is_err(),
            "untrusted TLS handshake must never forward a request to the backend"
        );
    }

    #[test]
    fn verify_global_ticket_accepts_global_and_refuses_personalized() {
        let ibot = im4p(b"ibot", b"iboot-payload");
        let ibot_d = sha384(&ibot);
        let global = im4m(
            &[
                (b"BORD", int(0x46)),
                (b"CHIP", der_u64(0x6031)),
                (b"SDOM", int(1)),
                (b"augs", int(1)),
            ],
            &[(b"ibot", ibot_d)],
        );
        verify_global_ticket(&global, 0x46, 0x6031, Some(1)).unwrap();

        let with_ecid = im4m(
            &[
                (b"BORD", int(0x46)),
                (b"CHIP", der_u64(0x6031)),
                (b"SDOM", int(1)),
                (b"ECID", der_u64(0x0011_2233_4455_6677)),
            ],
            &[(b"ibot", ibot_d)],
        );
        let err = verify_global_ticket(&with_ecid, 0x46, 0x6031, Some(1)).unwrap_err();
        assert!(err.to_string().contains("no ECID"), "got: {err}");

        let with_bnch = im4m(
            &[
                (b"BORD", int(0x46)),
                (b"CHIP", der_u64(0x6031)),
                (b"SDOM", int(1)),
                (b"BNCH", octets(&[0x11; 32])),
            ],
            &[(b"ibot", ibot_d)],
        );
        let err = verify_global_ticket(&with_bnch, 0x46, 0x6031, Some(1)).unwrap_err();
        assert!(err.to_string().contains("no BNCH"), "got: {err}");
    }

    #[test]
    fn materialize_global_extracts_bundle_ticket_offline_and_stitches_boot_dir() {
        let ibot = im4p(b"ibot", b"iboot-payload");
        let dcpf = im4p(b"dcpf", b"dcp-payload");
        let ibot_d = sha384(&ibot);
        let dcp2_d = Im4p::parse(&dcpf).unwrap().digest_as(*b"dcp2");
        let id = sample_identity(ibot_d, dcp2_d);
        let global_ticket = im4m(
            &[
                (b"BORD", int(0x28)),
                (b"CHIP", der_u64(0x8112)),
                (b"SDOM", int(1)),
                (b"augs", int(1)),
            ],
            &[(b"ibot", ibot_d), (b"dcp2", dcp2_d)],
        );
        let want_nsih = hex_upper(&sha384(&global_ticket));

        let plan = firmware::Plan {
            release: firmware::Release {
                version: "27.2".into(),
                build: "26B123".into(),
                device_class: "j413ap".into(),
                board: "0x28".into(),
                chip: "0x8112".into(),
            },
            identity: id,
            bootcaches: sample_bootcaches(),
            restore_path: "Restore".into(),
            ticket: global_ticket.clone(),
            nsih: want_nsih.clone(),
            bundle: vec![
                firmware::Item::File("Firmware/all_flash/iBoot.j413.RELEASE.im4p".into(), ibot),
                firmware::Item::File("Firmware/dcp/ipad14dcp.im4p".into(), dcpf),
                firmware::Item::File("APTicket.J413AP.im4m".into(), global_ticket.clone()),
            ],
            system: Vec::new(),
            basesystem: None,
        };

        let pb = materialize_global(&plan, None).unwrap();
        assert_eq!(pb.nsih, want_nsih);
        assert_eq!(pb.ecid, 0);
        assert_eq!(pb.stitched_count, 2);
        let apt_file = pb
            .files
            .iter()
            .find(|(p, _)| p == "System/Library/Caches/apticket.der")
            .unwrap();
        assert_eq!(apt_file.1, global_ticket);
    }

    #[test]
    fn early_curl_exit_surfaces_stderr_instead_of_broken_pipe_or_sigpipe() {
        // Large body (> pipe buffer) + nonexistent CA path forces curl to exit
        // before draining stdin. We must reap curl and surface its stderr rather
        // than dying on SIGPIPE or returning raw BrokenPipe.
        let large_body = vec![b'x'; 256 * 1024];
        let missing_ca = Path::new("/nonexistent/aurora-stub-missing-ca.pem");
        let err = send_request("https://127.0.0.1:1/TSS/controller", Some(missing_ca), &large_body)
            .unwrap_err();
        assert!(
            matches!(err, crate::Error::Refused(_)),
            "expected Refused with curl exit/stderr, got: {err:?}"
        );
        assert!(
            err.to_string().contains("curl exit"),
            "expected curl exit diagnostic, got: {err}"
        );
    }
}
