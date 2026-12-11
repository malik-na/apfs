// SPDX-License-Identifier: MIT OR GPL-2.0-only
//! Image4 containers: payloads (IM4P), manifests (IM4M) and the IMG4 that
//! joins them.
//!
//! Everything the stub's trust chain is checked by is here: a manifest names
//! each object by its four-character tag and binds it with a SHA-384 `DGST` of
//! the whole IM4P, and a LocalPolicy is a manifest whose `MANP` properties
//! (`nsih`, `coih`, …) name the boot objects it allows. Only parsing; nothing
//! here checks a signature.

use std::collections::BTreeMap;

use crate::Error;

/// One DER element.
struct Tlv<'a> {
    class: u8,
    constructed: bool,
    tag: u64,
    value: &'a [u8],
    /// The element including its header.
    raw: &'a [u8],
}

const UNIVERSAL: u8 = 0;
const CONTEXT: u8 = 2;
const PRIVATE: u8 = 3;
const BOOLEAN: u64 = 1;
const INTEGER: u64 = 2;
const OCTET_STRING: u64 = 4;
const UTF8_STRING: u64 = 12;
const SEQUENCE: u64 = 16;
const SET: u64 = 17;
const IA5_STRING: u64 = 22;

fn malformed(what: &'static str) -> Error {
    Error::Image4(what)
}

/// Split the first element off `input`.
fn next(input: &[u8]) -> Result<(Tlv<'_>, &[u8]), Error> {
    let short = || malformed("truncated DER element");
    let first = *input.first().ok_or_else(short)?;
    let mut at = 1;
    let mut tag = u64::from(first & 0x1f);
    if tag == 0x1f {
        tag = 0;
        loop {
            let b = *input.get(at).ok_or_else(short)?;
            at += 1;
            if tag >> 57 != 0 {
                return Err(malformed("DER tag too large"));
            }
            tag = tag << 7 | u64::from(b & 0x7f);
            if b & 0x80 == 0 {
                break;
            }
        }
    }
    let lead = *input.get(at).ok_or_else(short)?;
    at += 1;
    let len = if lead & 0x80 == 0 {
        usize::from(lead)
    } else {
        let n = usize::from(lead & 0x7f);
        if n == 0 || n > 8 {
            return Err(malformed("unsupported DER length"));
        }
        let bytes = input.get(at..at + n).ok_or_else(short)?;
        at += n;
        let len = bytes.iter().fold(0u64, |acc, &b| acc << 8 | u64::from(b));
        usize::try_from(len).map_err(|_| short())?
    };
    let end = at
        .checked_add(len)
        .filter(|&e| e <= input.len())
        .ok_or_else(short)?;
    Ok((
        Tlv {
            class: first >> 6,
            constructed: first & 0x20 != 0,
            tag,
            value: &input[at..end],
            raw: &input[..end],
        },
        &input[end..],
    ))
}

/// Every element of a constructed value, in order.
fn children(mut value: &[u8]) -> Result<Vec<Tlv<'_>>, Error> {
    let mut out = Vec::new();
    while !value.is_empty() {
        let (tlv, rest) = next(value)?;
        out.push(tlv);
        value = rest;
    }
    Ok(out)
}

/// The one element `input` must consist of.
fn whole(input: &[u8]) -> Result<Tlv<'_>, Error> {
    let (tlv, rest) = next(input)?;
    if !rest.is_empty() {
        return Err(malformed("trailing bytes after DER element"));
    }
    Ok(tlv)
}

fn ia5<'a>(tlv: &Tlv<'a>) -> Result<&'a [u8], Error> {
    if tlv.class == UNIVERSAL && !tlv.constructed && tlv.tag == IA5_STRING {
        Ok(tlv.value)
    } else {
        Err(malformed("expected an IA5String"))
    }
}

fn uint(tlv: &Tlv<'_>) -> Result<u64, Error> {
    if tlv.class != UNIVERSAL || tlv.constructed || tlv.tag != INTEGER {
        return Err(malformed("expected an integer"));
    }
    let bytes = tlv.value;
    if bytes.is_empty() || (bytes[0] & 0x80) != 0 {
        return Err(malformed("expected a non-negative integer"));
    }
    let trimmed = match bytes {
        [0, rest @ ..] if !rest.is_empty() => rest,
        _ => bytes,
    };
    if trimmed.len() > 8 {
        return Err(malformed("integer exceeds u64"));
    }
    Ok(trimmed.iter().fold(0u64, |acc, &b| acc << 8 | u64::from(b)))
}

/// A sequence that begins with the given IA5String magic.
fn tagged_sequence<'a>(input: &'a [u8], magic: &[u8]) -> Result<Vec<Tlv<'a>>, Error> {
    let tlv = whole(input)?;
    if tlv.class != UNIVERSAL || tlv.tag != SEQUENCE {
        return Err(malformed("expected a sequence"));
    }
    let items = children(tlv.value)?;
    match items.first() {
        Some(first) if ia5(first)? == magic => Ok(items),
        _ => Err(malformed("wrong Image4 magic")),
    }
}

/// Optional compression metadata following an IM4P payload octet string.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Compression {
    #[cfg_attr(not(test), allow(dead_code))]
    pub algorithm: u64,
    pub uncompressed_size: u64,
}

/// An Image4 payload.
#[derive(Debug)]
pub struct Im4p<'a> {
    /// The whole IM4P element, which is what a manifest digests.
    pub raw: &'a [u8],
    pub kind: [u8; 4],
    /// Where `kind` sits in `raw`.
    kind_at: usize,
    pub description: &'a [u8],
    pub payload: &'a [u8],
    pub compression: Option<Compression>,
}

impl<'a> Im4p<'a> {
    pub fn parse(input: &'a [u8]) -> Result<Self, Error> {
        let items = tagged_sequence(input, b"IM4P")?;
        let [_, kind, description, payload, tail @ ..] = items.as_slice() else {
            return Err(malformed("short IM4P"));
        };
        let kind = ia5(kind)?;
        let kind_at = kind.as_ptr() as usize - input.as_ptr() as usize;
        let kind = kind
            .try_into()
            .map_err(|_| malformed("IM4P type is not four characters"))?;
        if payload.class != UNIVERSAL || payload.tag != OCTET_STRING {
            return Err(malformed("IM4P payload is not an octet string"));
        }
        let mut compression = None;
        for extra in tail {
            if extra.class == UNIVERSAL && extra.constructed && extra.tag == SEQUENCE {
                let parts = children(extra.value)?;
                let [algo, uncomp] = parts.as_slice() else {
                    return Err(malformed("malformed IM4P compression info"));
                };
                compression = Some(Compression {
                    algorithm: uint(algo)
                        .map_err(|_| malformed("malformed IM4P compression info"))?,
                    uncompressed_size: uint(uncomp)
                        .map_err(|_| malformed("malformed IM4P compression info"))?,
                });
                break;
            }
        }
        Ok(Self {
            raw: input,
            kind,
            kind_at,
            description: ia5(description)?,
            payload: payload.value,
            compression,
        })
    }

    /// Return the logical payload size: uncompressed size when compressed, or
    /// raw octet-string length otherwise.
    #[cfg_attr(not(test), allow(dead_code))]
    pub fn effective_payload_len(&self) -> u64 {
        self.compression
            .map(|c| c.uncompressed_size)
            .filter(|&n| n > 0)
            .unwrap_or(self.payload.len() as u64)
    }

    /// Return the raw IM4P bytes with its four-character type rewritten to `tag`
    /// when `tag` differs from `self.kind` (e.g. `dcpf` -> `dcp2`).
    pub fn with_tag(&self, tag: [u8; 4]) -> Vec<u8> {
        let mut copy = self.raw.to_vec();
        if tag != self.kind {
            copy[self.kind_at..self.kind_at + 4].copy_from_slice(&tag);
        }
        copy
    }

    /// The SHA-384 a manifest records for this payload under `tag`.
    ///
    /// A manifest may sign a payload under a tag other than the one it was
    /// built with (macOS signs the `dcpf` DCP image as `dcp2`). The type is a
    /// fixed four-byte string, so rewriting it leaves every length intact.
    pub fn digest_as(&self, tag: [u8; 4]) -> [u8; 48] {
        if tag == self.kind {
            return crate::hash::sha384(self.raw);
        }
        crate::hash::sha384(&self.with_tag(tag))
    }
}

fn push_der_len(out: &mut Vec<u8>, len: usize) {
    if len < 0x80 {
        out.push(len as u8);
    } else {
        let bytes = (len as u64).to_be_bytes();
        let first = bytes.iter().position(|&b| b != 0).unwrap_or(7);
        let n = 8 - first;
        out.push(0x80 | n as u8);
        out.extend_from_slice(&bytes[first..]);
    }
}

/// Stitch a DER-encoded `IM4P` payload and `IM4M` manifest into an `IMG4`
/// container: `SEQUENCE { IA5String("IMG4"), IM4P, [0] EXPLICIT IM4M }`.
pub fn stitch_img4(im4p: &[u8], im4m: &[u8]) -> Result<Vec<u8>, Error> {
    Im4p::parse(im4p)?;
    Manifest::parse(im4m)?;

    // [0] EXPLICIT wrapping the IM4M element.
    let mut ctx0 = Vec::with_capacity(1 + 9 + im4m.len());
    ctx0.push(0xa0);
    push_der_len(&mut ctx0, im4m.len());
    ctx0.extend_from_slice(im4m);

    // IA5String("IMG4") = 0x16 0x04 "IMG4"
    let magic = b"\x16\x04IMG4";
    let body_len = magic.len() + im4p.len() + ctx0.len();

    let mut out = Vec::with_capacity(1 + 9 + body_len);
    out.push(0x30);
    push_der_len(&mut out, body_len);
    out.extend_from_slice(magic);
    out.extend_from_slice(im4p);
    out.extend_from_slice(&ctx0);
    Ok(out)
}

/// A payload and the manifest it is bundled with.
pub struct Img4<'a> {
    pub im4p: Im4p<'a>,
    /// The bundled IM4M element, byte for byte.
    pub im4m: &'a [u8],
}

impl<'a> Img4<'a> {
    pub fn parse(input: &'a [u8]) -> Result<Self, Error> {
        let items = tagged_sequence(input, b"IMG4")?;
        let [_, im4p, manifest, ..] = items.as_slice() else {
            return Err(malformed("short IMG4"));
        };
        if manifest.class != CONTEXT || manifest.tag != 0 || !manifest.constructed {
            return Err(malformed("IMG4 has no manifest"));
        }
        let im4m = whole(manifest.value)?.raw;
        Ok(Self {
            im4p: Im4p::parse(im4p.raw)?,
            im4m,
        })
    }
}

/// A manifest property value.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Value {
    Int(u64),
    Bool(bool),
    Bytes(Vec<u8>),
    Text(String),
}

impl Value {
    pub fn bytes(&self) -> Option<&[u8]> {
        match self {
            Value::Bytes(b) => Some(b),
            _ => None,
        }
    }

    pub fn int(&self) -> Option<u64> {
        match self {
            Value::Int(n) => Some(*n),
            _ => None,
        }
    }

    pub fn bool(&self) -> Option<bool> {
        match self {
            Value::Bool(b) => Some(*b),
            _ => None,
        }
    }
}

impl core::fmt::Display for Value {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            Value::Int(n) => write!(f, "{n:#x}"),
            Value::Bool(b) => write!(f, "{b}"),
            Value::Text(s) => write!(f, "{s:?}"),
            Value::Bytes(b) if !b.is_empty() && b.iter().all(|c| c.is_ascii_graphic()) => {
                write!(f, "{:?}", String::from_utf8_lossy(b))
            }
            Value::Bytes(b) => f.write_str(&crate::hash::hex_upper(b)),
        }
    }
}

type Properties = BTreeMap<String, Value>;

/// An Image4 manifest: the `MANP` properties and each object's properties,
/// keyed by four-character tag.
#[derive(Debug, Default)]
pub struct Manifest {
    pub properties: Properties,
    pub objects: BTreeMap<String, Properties>,
}

impl Manifest {
    pub fn parse(input: &[u8]) -> Result<Self, Error> {
        let items = tagged_sequence(input, b"IM4M")?;
        let set = items
            .get(2)
            .filter(|t| t.class == UNIVERSAL && t.tag == SET)
            .ok_or_else(|| malformed("IM4M has no body"))?;
        let mut manifest = Self::default();
        for entry in children(set.value)? {
            let (name, body) = private_entry(&entry)?;
            if name != "MANB" {
                continue;
            }
            for object in children(body?.value)? {
                let (tag, body) = private_entry(&object)?;
                let properties = properties(body?.value)?;
                if tag == "MANP" {
                    manifest.properties = properties;
                } else {
                    manifest.objects.insert(tag, properties);
                }
            }
        }
        Ok(manifest)
    }

    pub fn property(&self, name: &str) -> Option<&Value> {
        self.properties.get(name)
    }

    /// The digest the manifest binds the object `tag` with.
    pub fn digest(&self, tag: &str) -> Option<&[u8]> {
        self.objects.get(tag)?.get("DGST")?.bytes()
    }
}

/// A private-class entry: its four-character name and what follows the name
/// inside it, which is a set for a container and a value for a property.
fn private_entry<'a>(tlv: &Tlv<'a>) -> Result<(String, Result<Tlv<'a>, Error>), Error> {
    if tlv.class != PRIVATE || !tlv.constructed {
        return Err(malformed("expected a private-class entry"));
    }
    let inner = whole(tlv.value)?;
    let mut items = children(inner.value)?.into_iter();
    let name = items
        .next()
        .ok_or_else(|| malformed("empty manifest entry"))?;
    let name = String::from_utf8_lossy(ia5(&name)?).into_owned();
    let body = items
        .next()
        .ok_or_else(|| malformed("manifest entry has no value"));
    Ok((name, body))
}

fn properties(set: &[u8]) -> Result<Properties, Error> {
    let mut out = Properties::new();
    for entry in children(set)? {
        let (name, value) = private_entry(&entry)?;
        let value = value?;
        let value = match (value.class, value.tag) {
            (UNIVERSAL, INTEGER) => {
                let digits = value.value;
                if digits.len() > 9 || (digits.len() == 9 && digits[0] != 0) {
                    return Err(malformed("manifest integer too large"));
                }
                Value::Int(digits.iter().fold(0, |acc, &b| acc << 8 | u64::from(b)))
            }
            (UNIVERSAL, BOOLEAN) => Value::Bool(value.value.first().is_some_and(|&b| b != 0)),
            (UNIVERSAL, IA5_STRING | UTF8_STRING) => {
                Value::Text(String::from_utf8_lossy(value.value).into_owned())
            }
            _ => Value::Bytes(value.value.to_vec()),
        };
        out.insert(name, value);
    }
    Ok(out)
}

#[cfg(test)]
pub(crate) mod tests {
    use super::*;

    fn tlv(first: &[u8], value: &[u8]) -> Vec<u8> {
        let mut out = first.to_vec();
        push_der_len(&mut out, value.len());
        out.extend_from_slice(value);
        out
    }

    fn ia5s(s: &[u8]) -> Vec<u8> {
        tlv(&[0x16], s)
    }

    fn seq(parts: &[Vec<u8>]) -> Vec<u8> {
        tlv(&[0x30], &parts.concat())
    }

    fn set(parts: &[Vec<u8>]) -> Vec<u8> {
        tlv(&[0x31], &parts.concat())
    }

    /// A private-class constructed tag for a four-character name.
    fn private(name: &[u8; 4], inner: Vec<u8>) -> Vec<u8> {
        let n = u32::from_be_bytes(*name);
        let mut head = vec![0xff];
        let mut groups = Vec::new();
        let mut v = n;
        while v != 0 {
            groups.push((v & 0x7f) as u8);
            v >>= 7;
        }
        for (i, g) in groups.iter().rev().enumerate() {
            head.push(if i + 1 == groups.len() { *g } else { g | 0x80 });
        }
        tlv(&head, &inner)
    }

    fn property(name: &[u8; 4], value: Vec<u8>) -> Vec<u8> {
        private(name, seq(&[ia5s(name), value]))
    }

    pub fn im4p_with_desc(kind: &[u8; 4], desc: &[u8], payload: &[u8]) -> Vec<u8> {
        seq(&[
            ia5s(b"IM4P"),
            ia5s(kind),
            ia5s(desc),
            tlv(&[0x04], payload),
        ])
    }

    pub fn im4p(kind: &[u8; 4], payload: &[u8]) -> Vec<u8> {
        im4p_with_desc(kind, b"test", payload)
    }

    /// A manifest with `MANP` properties and one `DGST` per object.
    pub fn im4m(manp: &[(&[u8; 4], Vec<u8>)], objects: &[(&[u8; 4], [u8; 48])]) -> Vec<u8> {
        let manp: Vec<_> = manp.iter().map(|(n, v)| property(n, v.clone())).collect();
        let mut body = vec![private(b"MANP", seq(&[ia5s(b"MANP"), set(&manp)]))];
        for (tag, digest) in objects {
            let dgst = property(b"DGST", tlv(&[0x04], digest));
            body.push(private(tag, seq(&[ia5s(*tag), set(&[dgst])])));
        }
        let manb = private(b"MANB", seq(&[ia5s(b"MANB"), set(&body)]));
        seq(&[
            ia5s(b"IM4M"),
            tlv(&[0x02], &[0]),
            set(&[manb]),
            tlv(&[0x04], b"signature"),
        ])
    }

    pub fn img4(im4p: &[u8], im4m: &[u8]) -> Vec<u8> {
        seq(&[ia5s(b"IMG4"), im4p.to_vec(), tlv(&[0xa0], im4m)])
    }

    pub fn int(n: u8) -> Vec<u8> {
        tlv(&[0x02], &[n])
    }

    pub fn int_u64(n: u64) -> Vec<u8> {
        let bytes = n.to_be_bytes();
        let first = bytes.iter().position(|&b| b != 0).unwrap_or(7);
        let mut out = Vec::new();
        if bytes[first] & 0x80 != 0 {
            out.push(0);
        }
        out.extend_from_slice(&bytes[first..]);
        tlv(&[0x02], &out)
    }

    pub fn boolean(b: bool) -> Vec<u8> {
        tlv(&[0x01], &[if b { 0xff } else { 0x00 }])
    }

    pub fn octets(b: &[u8]) -> Vec<u8> {
        tlv(&[0x04], b)
    }

    #[test]
    fn parses_payload_manifest_and_bundle() {
        let payload = im4p(b"fuos", b"boot object");
        let parsed = Im4p::parse(&payload).unwrap();
        assert_eq!(&parsed.kind, b"fuos");
        assert_eq!(parsed.payload, b"boot object");

        let digest = parsed.digest_as(*b"fuos");
        let manifest = im4m(
            &[(b"CHIP", int(0x60)), (b"nsih", octets(&[0xab; 48]))],
            &[(b"fuos", digest)],
        );
        let m = Manifest::parse(&manifest).unwrap();
        assert_eq!(m.property("CHIP"), Some(&Value::Int(0x60)));
        assert_eq!(
            m.property("nsih").and_then(Value::bytes),
            Some(&[0xab; 48][..])
        );
        assert_eq!(m.digest("fuos"), Some(&digest[..]));

        let bundle = img4(&payload, &manifest);
        let img = Img4::parse(&bundle).unwrap();
        assert_eq!(img.im4m, &manifest[..]);
        assert_eq!(img.im4p.raw, &payload[..]);
    }

    #[test]
    fn digest_as_rewrites_only_the_type() {
        let dcpf = im4p(b"dcpf", b"display firmware");
        let dcp2 = im4p(b"dcp2", b"display firmware");
        let parsed = Im4p::parse(&dcpf).unwrap();
        assert_eq!(parsed.digest_as(*b"dcp2"), crate::hash::sha384(&dcp2));
        assert_eq!(parsed.digest_as(*b"dcpf"), crate::hash::sha384(&dcpf));
    }

    #[test]
    fn stitch_img4_handles_large_payloads_and_tag_rewrite() {
        let payload = vec![0x5au8; 70_000];
        let dcpf = im4p(b"dcpf", &payload);
        let parsed = Im4p::parse(&dcpf).unwrap();
        let dcp2 = parsed.with_tag(*b"dcp2");
        assert_eq!(crate::hash::sha384(&dcp2), parsed.digest_as(*b"dcp2"));

        let manifest = im4m(
            &[(b"CHIP", int_u64(0x8112)), (b"CPRO", boolean(true))],
            &[(b"dcp2", parsed.digest_as(*b"dcp2"))],
        );
        let stitched = stitch_img4(&dcp2, &manifest).unwrap();
        let img = Img4::parse(&stitched).unwrap();
        assert_eq!(&img.im4p.kind, b"dcp2");
        assert_eq!(img.im4p.payload.len(), 70_000);
        assert_eq!(img.im4m, manifest.as_slice());

        let m = Manifest::parse(img.im4m).unwrap();
        assert_eq!(m.property("CHIP"), Some(&Value::Int(0x8112)));
        assert_eq!(m.property("CPRO").and_then(Value::bool), Some(true));
        assert_eq!(m.digest("dcp2"), Some(&crate::hash::sha384(img.im4p.raw)[..]));
    }

    #[test]
    fn refuses_truncated_or_mislabelled_input() {
        let payload = im4p(b"fuos", b"x");
        assert!(Im4p::parse(&payload[..payload.len() - 1]).is_err());
        assert!(Manifest::parse(&payload).is_err());
        let mut long = payload.clone();
        long.push(0);
        assert!(Im4p::parse(&long).is_err());
    }

    #[test]
    fn parses_im4p_compression_tuple_with_and_without_keybag() {
        let raw = im4p(b"fuos", b"raw-bytes");
        let parsed_raw = Im4p::parse(&raw).unwrap();
        assert_eq!(parsed_raw.compression, None);
        assert_eq!(parsed_raw.effective_payload_len(), 9);

        let comp = seq(&[int(1), int_u64(153_190_400)]);
        let without_kbag = seq(&[
            ia5s(b"IM4P"),
            ia5s(b"fuos"),
            ia5s(b"comp"),
            octets(&[0x5au8; 702]),
            comp.clone(),
        ]);
        let parsed = Im4p::parse(&without_kbag).unwrap();
        assert_eq!(
            parsed.compression,
            Some(Compression {
                algorithm: 1,
                uncompressed_size: 153_190_400,
            })
        );
        assert_eq!(parsed.payload.len(), 702);
        assert_eq!(parsed.effective_payload_len(), 153_190_400);

        let with_kbag = seq(&[
            ia5s(b"IM4P"),
            ia5s(b"fuos"),
            ia5s(b"comp"),
            octets(&[0x5au8; 702]),
            octets(b"kbag"),
            comp,
        ]);
        let parsed_kbag = Im4p::parse(&with_kbag).unwrap();
        assert_eq!(
            parsed_kbag.compression,
            Some(Compression {
                algorithm: 1,
                uncompressed_size: 153_190_400,
            })
        );
        assert_eq!(parsed_kbag.effective_payload_len(), 153_190_400);

        let bad_comp = seq(&[
            ia5s(b"IM4P"),
            ia5s(b"fuos"),
            ia5s(b"comp"),
            octets(b"x"),
            seq(&[int(1)]),
        ]);
        assert!(Im4p::parse(&bad_comp).is_err());
    }
}
