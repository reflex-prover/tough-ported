// The port's host for the tests: upstream's own types and libraries behind `ports::tuf::host::Host`, and the obligations of
// docs/ghost-log/tuf/host-contract.md checked on every call where a run can check them.
use std::cell::Cell;
use std::collections::HashMap;
use std::io::Write;
use std::num::NonZeroU64;
use std::path::PathBuf;

use serde_json::value::RawValue;
use serde_json::{json, Value};
use tough::schema as up;
use tough::TransportErrorKind as UpKind;
use tuf_port::ports::tuf::error::TransportErrorKind;
use tuf_port::ports::tuf::host::{Host, Way};
use tuf_port::ports::tuf::map::VecMap;
use tuf_port::ports::tuf::schema as port;
use tuf_port::protocol::ghost_log_handle::GLog;
use tuf_port::protocol::Tuf::client::{Msg, Want, P};
use url::Url;
use vstd::prelude::*;
use vstd::seq::Seq;

use crate::repo::{canonical_json, role_file, sha256, Server};

/// Upstream's types, behind the port's. `rest` is the whole document, so that nothing of it is lost.
pub struct Real {
    pub store: PathBuf,
    pub server: Server,
    /// F9: a pattern was asked for whose wildcard matches a slash upstream and not here
    pub glob_split: Cell<bool>,
}

pub struct Part { given: Vec<u8>, left: std::vec::IntoIter<Result<Vec<u8>, UpKind>> }
pub struct Sum(Vec<u8>);
/// The path, and whether `path_join` made it.
pub struct Place(pub PathBuf, bool);
impl Place { pub fn base(p: PathBuf) -> Self { Place(p, false) } }
/// The address, and whether `url_join` made it.
pub struct Address(pub Url, bool);
impl Address { pub fn base(u: Url) -> Self { Address(u, false) } }
pub struct Temp(tempfile::NamedTempFile);

// specification functions: never called
impl View for Part { type V = Seq<u8>; fn view(&self) -> Seq<u8> { unreachable!() } }
impl View for Sum { type V = Seq<u8>; fn view(&self) -> Seq<u8> { unreachable!() } }
impl View for Temp { type V = Seq<u8>; fn view(&self) -> Seq<u8> { unreachable!() } }
impl View for Place { type V = Seq<Seq<char>>; fn view(&self) -> Seq<Seq<char>> { unreachable!() } }
impl View for Address { type V = Seq<Seq<char>>; fn view(&self) -> Seq<Seq<char>> { unreachable!() } }

fn kind(k: UpKind) -> TransportErrorKind {
    match k {
        UpKind::UnsupportedUrlScheme => TransportErrorKind::UnsupportedUrlScheme,
        UpKind::FileNotFound => TransportErrorKind::FileNotFound,
        _ => TransportErrorKind::Other,
    }
}

// ---- documents ----

fn bytes_of<T: serde::Serialize>(v: &T) -> Vec<u8> { serde_json::to_vec(&serde_json::to_value(v).unwrap()).unwrap() }
fn time(t: jiff::Timestamp) -> i128 { t.as_nanosecond() }

/// Two keys have the same form when upstream's `==` says so: the octets of the public key count, not their spelling.
fn key(k: &up::key::Key) -> port::Key {
    use up::key::Key as K;
    let (word, public, rest) = match k {
        K::Rsa { keyval, scheme, _extra } => ("rsa", keyval.public.to_vec(), json!([scheme, keyval._extra, _extra])),
        K::Ed25519 { keyval, scheme, _extra } => ("ed25519", keyval.public.to_vec(), json!([scheme, keyval._extra, _extra])),
        K::Ecdsa { keyval, scheme, _extra } => ("ecdsa", keyval.public.to_vec(), json!([scheme, keyval._extra, _extra])),
        K::EcdsaOld { keyval, scheme, _extra } => ("ecdsa-old", keyval.public.to_vec(), json!([scheme, keyval._extra, _extra])),
    };
    let text = canonical_json(k);
    assert_eq!(sha256(&text), k.key_id().unwrap().to_vec(), "host contract: `text` is what upstream calculates the key ID from");
    port::Key { text, form: serde_json::to_vec(&json!([word, hex::encode(public), rest])).unwrap() }
}

type Keys = HashMap<up::decoded::Decoded<up::decoded::Hex>, up::key::Key>;
/// The keys of a list, whatever their IDs: whether those are right is for the port to say. No ID may come twice.
struct AnyKeys(Keys);
impl<'de> serde::Deserialize<'de> for AnyKeys {
    fn deserialize<D: serde::Deserializer<'de>>(d: D) -> Result<Self, D::Error> {
        struct V;
        impl<'de> serde::de::Visitor<'de> for V {
            type Value = AnyKeys;
            fn expecting(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result { f.write_str("a map") }
            fn visit_map<M: serde::de::MapAccess<'de>>(self, mut m: M) -> Result<AnyKeys, M::Error> {
                let mut out = HashMap::new();
                while let Some((id, k)) = m.next_entry()? { if out.insert(id, k).is_some() { return Err(serde::de::Error::custom("a key ID twice")); } }
                Ok(AnyKeys(out))
            }
        }
        d.deserialize_map(V)
    }
}
#[derive(serde::Deserialize)]
struct Whole<T> { signed: T }
#[derive(serde::Deserialize)]
struct WithKeys<'a> { #[serde(borrow)] keys: &'a RawValue }
#[derive(serde::Deserialize)]
struct WithDelegations<'a> { #[serde(borrow)] delegations: Option<WithKeys<'a>> }

/// Upstream checks the key IDs while it reads a file. So that the port's own check is what the tests see, upstream is given the file without its keys,
/// and they are read apart.
fn without_keys(b: &[u8], keys: Option<&RawValue>) -> Option<(Vec<u8>, Keys)> {
    let Some(k) = keys else { return Some((b.to_vec(), HashMap::new())) };
    let at = k.get().as_ptr() as usize - b.as_ptr() as usize;
    Some(([&b[..at], b"{}", &b[at + k.get().len()..]].concat(), serde_json::from_str::<AnyKeys>(k.get()).ok()?.0))
}
fn any_root(b: &[u8]) -> Option<up::Signed<up::Root>> {
    let w: Whole<WithKeys> = serde_json::from_slice(b).ok()?;
    let (blank, keys) = without_keys(b, Some(w.signed.keys))?;
    let mut d: up::Signed<up::Root> = serde_json::from_slice(&blank).ok()?;
    d.signed.keys = keys;
    Some(d)
}
fn any_targets(b: &[u8]) -> Option<up::Signed<up::Targets>> {
    let w: Whole<WithDelegations> = serde_json::from_slice(b).ok()?;
    let (blank, keys) = without_keys(b, w.signed.delegations.map(|d| d.keys))?;
    let mut d: up::Signed<up::Targets> = serde_json::from_slice(&blank).ok()?;
    if let Some(x) = &mut d.signed.delegations { x.keys = keys; }
    Some(d)
}
fn keys(m: &Keys) -> VecMap<Vec<u8>, port::Key> {
    let mut out = VecMap::new();
    for (id, k) in m { out.insert(id.to_vec(), key(k)); }
    out
}
fn role_type(r: up::RoleType) -> port::RoleType {
    match r {
        up::RoleType::Root => port::RoleType::Root,
        up::RoleType::Snapshot => port::RoleType::Snapshot,
        up::RoleType::Targets => port::RoleType::Targets,
        up::RoleType::Timestamp => port::RoleType::Timestamp,
        _ => port::RoleType::DelegatedTargets,
    }
}
fn metas(m: &HashMap<String, up::Metafile>) -> VecMap<String, port::Metafile> {
    let mut out = VecMap::new();
    for (name, f) in m {
        let hashes = f.hashes.as_ref().map(|h| port::Hashes { sha256: h.sha256.to_vec() });
        out.insert(name.clone(), port::Metafile { length: f.length, hashes, version: f.version, rest: bytes_of(f) });
    }
    out
}
fn sigs(s: &[up::Signature]) -> Vec<port::Signature> { s.iter().map(|x| port::Signature { keyid: x.keyid.to_vec(), sig: x.sig.to_vec() }).collect() }

fn root(d: &up::Root) -> port::Root {
    let mut roles = VecMap::new();
    for (r, k) in &d.roles { roles.insert(role_type(*r), port::RoleKeys { keyids: k.keyids.iter().map(|i| i.to_vec()).collect(), threshold: k.threshold }); }
    port::Root { consistent_snapshot: d.consistent_snapshot, version: d.version, expires: time(d.expires), keys: keys(&d.keys), roles, rest: bytes_of(d) }
}
fn targets(d: &up::Targets) -> port::Targets {
    let mut list = VecMap::new();
    for (n, t) in &d.targets {
        list.insert(target_name(n), port::Target { length: t.length, hashes: port::Hashes { sha256: t.hashes.sha256.to_vec() }, rest: bytes_of(t) });
    }
    let delegations = d.delegations.as_ref().map(|d| port::Delegations {
        keys: keys(&d.keys),
        roles: d.roles.iter().map(|r| port::DelegatedRole {
            name: r.name.clone(),
            keyids: r.keyids.iter().map(|i| i.to_vec()).collect(),
            threshold: r.threshold,
            paths: match &r.paths {
                up::PathSet::Paths(p) => port::PathSet::Paths(p.iter().map(|x| port::PathPattern { value: x.value().to_string() }).collect()),
                up::PathSet::PathHashPrefixes(p) => port::PathSet::PathHashPrefixes(p.iter().map(|x| port::PathHashPrefix(x.value().to_string())).collect()),
            },
            terminating: r.terminating,
            targets: None,
        }).collect(),
    });
    port::Targets { version: d.version, expires: time(d.expires), targets: list, delegations, rest: bytes_of(d) }
}
pub fn target_name(n: &tough::TargetName) -> port::TargetName {
    port::TargetName { raw: n.raw().to_string(), resolved: if n.raw() == n.resolved() { None } else { Some(n.resolved().to_string()) } }
}

/// The document of the port as upstream's, from `rest`; its other fields say the same.
fn back<T: serde::de::DeserializeOwned>(rest: &[u8], version: NonZeroU64, expires: i128) -> T { serde_json::from_value(back_json(rest, version, expires)).unwrap() }
fn back_root(d: &port::Root) -> up::Root {
    let mut v = back_json(&d.rest, d.version, d.expires);
    let keys: AnyKeys = serde_json::from_value(std::mem::replace(&mut v["keys"], json!({}))).unwrap();
    up::Root { keys: keys.0, ..serde_json::from_value(v).unwrap() }
}
fn back_targets(d: &port::Targets) -> up::Targets {
    let mut v = back_json(&d.rest, d.version, d.expires);
    let keys = v.pointer_mut("/delegations/keys").map(|k| serde_json::from_value::<AnyKeys>(std::mem::replace(k, json!({}))).unwrap().0);
    let mut out: up::Targets = serde_json::from_value(v).unwrap();
    if let (Some(d), Some(k)) = (&mut out.delegations, keys) { d.keys = k; }
    out
}
fn back_json(rest: &[u8], version: NonZeroU64, expires: i128) -> Value {
    let v: Value = serde_json::from_slice(rest).unwrap();
    assert_eq!(v["version"], json!(version), "the port changed a version");
    let t: jiff::Timestamp = serde_json::from_value(v["expires"].clone()).unwrap();
    assert_eq!(time(t), expires, "the port changed a date");
    v
}
fn file<T: serde::Serialize>(signed: T, signatures: &[port::Signature]) -> Option<Vec<u8>> {
    let signatures = signatures.iter().map(|s| up::Signature { keyid: s.keyid.clone().into(), sig: s.sig.clone().into() }).collect();
    serde_json::to_vec_pretty(&up::Signed { signed, signatures }).ok()
}
fn canonical<T: up::Role>(d: T) -> Option<Vec<u8>> { d.canonical_form().ok() }

/// The tree of loaded roles, as JSON: each role's file, and what is below it.
pub fn port_tree(t: &port::Signed<port::Targets>) -> Value {
    let below: Vec<Value> = t.signed.delegations.iter().flat_map(|d| &d.roles).map(|r| json!([r.name, r.targets.as_ref().map(port_tree)])).collect();
    json!({"file": as_json(&t.signed.rest, &t.signatures), "below": below})
}
pub fn as_json(rest: &[u8], signatures: &[port::Signature]) -> Value {
    let sigs: Vec<Value> = signatures.iter().map(|s| json!({"keyid": hex::encode(&s.keyid), "sig": hex::encode(&s.sig)})).collect();
    json!({"signed": serde_json::from_slice::<Value>(rest).unwrap(), "signatures": sigs})
}

type Res<T> = Result<T, ()>;
fn ok<T, E>(r: Result<T, E>) -> Res<T> { r.map_err(|_| ()) }

impl Host for Real {
    type Stream = Part;
    type Digest = Sum;
    type Url = Address;
    type Path = Place;
    type Temp = Temp;

    // specification functions: never called
    fn env(&self) -> tuf_port::protocol::Tuf::Env { unreachable!() }
    fn disk(&self) -> Map<Seq<char>, Seq<u8>> { unreachable!() }
    fn heard(&self) -> Seq<Msg> { unreachable!() }
    fn requests(&self) -> Seq<Seq<Seq<char>>> { unreachable!() }
    fn written(&self) -> Seq<(Seq<Seq<char>>, Option<Seq<u8>>)> { unreachable!() }
    fn request_of(_: Part) -> int { unreachable!() }
    fn under_way(_: Part) -> bool { unreachable!() }
    fn joined(_: Place, _: Seq<char>, _: Place) -> bool { unreachable!() }
    fn no_dir(_: Place) -> bool { unreachable!() }
    fn leads_to(_: Place, _: Place) -> bool { unreachable!() }
    fn inside(_: Place, _: Place) -> bool { unreachable!() }
    fn parent_of(_: Place, _: Place) -> bool { unreachable!() }
    fn is_there(_: Place) -> bool { unreachable!() }
    fn named(_: Place) -> bool { unreachable!() }
    fn lies_in(_: Temp, _: Place) -> bool { unreachable!() }
    fn slashed(_: Address) -> bool { unreachable!() }
    fn as_joined(_: Address) -> bool { unreachable!() }

    fn root_from(&self, b: &Vec<u8>) -> Option<port::Signed<port::Root>> {
        let d = any_root(b)?;
        Some(port::Signed { signed: root(&d.signed), signatures: sigs(&d.signatures) })
    }
    fn timestamp_from(&self, b: &Vec<u8>) -> Option<port::Signed<port::TimestampRole>> {
        let d: up::Signed<up::Timestamp> = serde_json::from_slice(b).ok()?;
        let signed = port::TimestampRole { version: d.signed.version, expires: time(d.signed.expires), meta: metas(&d.signed.meta), rest: bytes_of(&d.signed) };
        Some(port::Signed { signed, signatures: sigs(&d.signatures) })
    }
    fn snapshot_from(&self, b: &Vec<u8>) -> Option<port::Signed<port::Snapshot>> {
        let d: up::Signed<up::Snapshot> = serde_json::from_slice(b).ok()?;
        let signed = port::Snapshot { version: d.signed.version, expires: time(d.signed.expires), meta: metas(&d.signed.meta), rest: bytes_of(&d.signed) };
        Some(port::Signed { signed, signatures: sigs(&d.signatures) })
    }
    fn targets_from(&self, b: &Vec<u8>) -> Option<port::Signed<port::Targets>> {
        let d = any_targets(b)?;
        assert!(d.signed.delegations.iter().flat_map(|d| &d.roles).all(|r| r.targets.is_none()), "host contract: a parsed file holds no loaded role");
        Some(port::Signed { signed: targets(&d.signed), signatures: sigs(&d.signatures) })
    }
    fn time_from(&self, b: &Vec<u8>) -> Option<port::Timestamp> { serde_json::from_slice::<jiff::Timestamp>(b).ok().map(time) }

    fn root_to(&self, d: &port::Signed<port::Root>) -> Option<Vec<u8>> {
        let b = file(back_root(&d.signed), &d.signatures)?;
        let again = self.root_from(&b).expect("host contract: a written root does not parse");
        assert!(again.signed.rest == d.signed.rest && again.signed.consistent_snapshot == d.signed.consistent_snapshot, "host contract: a written root reads otherwise");
        Some(b)
    }
    fn timestamp_to(&self, d: &port::Signed<port::TimestampRole>) -> Option<Vec<u8>> {
        let b = file(back::<up::Timestamp>(&d.signed.rest, d.signed.version, d.signed.expires), &d.signatures)?;
        assert!(self.timestamp_from(&b).unwrap().signed.rest == d.signed.rest, "host contract: a written timestamp reads otherwise");
        Some(b)
    }
    fn snapshot_to(&self, d: &port::Signed<port::Snapshot>) -> Option<Vec<u8>> {
        let b = file(back::<up::Snapshot>(&d.signed.rest, d.signed.version, d.signed.expires), &d.signatures)?;
        assert!(self.snapshot_from(&b).unwrap().signed.rest == d.signed.rest, "host contract: a written snapshot reads otherwise");
        Some(b)
    }
    fn targets_to(&self, d: &port::Signed<port::Targets>) -> Option<Vec<u8>> {
        let b = file(back_targets(&d.signed), &d.signatures)?;
        assert!(self.targets_from(&b).unwrap().signed.rest == d.signed.rest, "host contract: a written targets file reads otherwise");
        Some(b)
    }
    fn time_to(&self, t: port::Timestamp) -> Option<Vec<u8>> {
        let b = serde_json::to_vec_pretty(&jiff::Timestamp::from_nanosecond(t).ok()?).ok()?;
        assert_eq!(self.time_from(&b), Some(t), "host contract: a written time reads otherwise");
        Some(b)
    }
    fn canonical_root(&self, d: &port::Root) -> Option<Vec<u8>> { canonical(back_root(d)) }
    fn canonical_timestamp(&self, d: &port::TimestampRole) -> Option<Vec<u8>> { canonical(back::<up::Timestamp>(&d.rest, d.version, d.expires)) }
    fn canonical_snapshot(&self, d: &port::Snapshot) -> Option<Vec<u8>> { canonical(back::<up::Snapshot>(&d.rest, d.version, d.expires)) }
    fn canonical_targets(&self, d: &port::Targets) -> Option<Vec<u8>> { canonical(back_targets(d)) }

    fn verify(&self, k: &port::Key, data: &Vec<u8>, sig: &Vec<u8>) -> bool {
        use aws_lc_rs::signature::{UnparsedPublicKey, VerificationAlgorithm, ECDSA_P256_SHA256_ASN1, ED25519, RSA_PSS_2048_8192_SHA256};
        let form: Value = serde_json::from_slice(&k.form).unwrap();
        let alg: &'static dyn VerificationAlgorithm = match form[0].as_str().unwrap() { "rsa" => &RSA_PSS_2048_8192_SHA256, "ed25519" => &ED25519, _ => &ECDSA_P256_SHA256_ASN1 };
        UnparsedPublicKey::new(alg, hex::decode(form[1].as_str().unwrap()).unwrap()).verify(data, sig).is_ok()
    }
    fn digest_new(&self) -> Sum { Sum(vec![]) }
    fn digest_update(&self, d: &mut Sum, b: &Vec<u8>) { d.0.extend_from_slice(b); }
    fn digest_finish(&self, d: &Sum) -> Vec<u8> { sha256(&d.0) }
    fn hex(&self, b: &Vec<u8>) -> String { hex::encode(b) }

    fn glob_match(&self, pattern: &str, literal_separator: bool, path: &str) -> bool {
        let says = |l: bool| globset::GlobBuilder::new(pattern).literal_separator(l).build().unwrap().compile_matcher().is_match(path);
        if says(true) != says(false) { self.glob_split.set(true); }
        says(literal_separator)
    }
    fn path_digest(&self, path: &str) -> String { hex::encode(sha256(path.as_bytes())) }
    fn encode_filename(&self, name: &str) -> String { role_file(name) }
    fn normalize(&self, name: &str) -> String { String::from_utf8(typed_path::UnixPath::new("/").join(name).normalize().into_vec()).unwrap() }

    fn now(&mut self) -> port::Timestamp { time(jiff::Timestamp::now()) }

    fn read(&mut self, file: &str) -> Res<Option<Vec<u8>>> {
        match std::fs::read(self.store.join(file)) {
            Ok(b) => Ok(Some(b)),
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => Ok(None),
            Err(_) => Err(()),
        }
    }
    fn replace(&mut self, file: &str, bytes: Vec<u8>, _: Tracked<&GLog<P>>) -> Res<()> {
        let mut f = ok(tempfile::NamedTempFile::new_in(self.store.parent().unwrap()))?;
        ok(f.write_all(&bytes))?;
        ok(f.persist(self.store.join(file)))?;
        assert_eq!(self.read(file), Ok(Some(bytes)), "host contract: a stored file reads otherwise");
        Ok(())
    }
    fn remove(&mut self, file: &str, _: Tracked<&GLog<P>>) -> Res<()> {
        match std::fs::remove_file(self.store.join(file)) { Err(e) if e.kind() != std::io::ErrorKind::NotFound => Err(()), _ => Ok(()) }
    }

    fn url_join(&self, base: &Address, path: &str) -> Option<Address> { base.0.join(path).ok().map(|u| Address(u, true)) }
    fn url_ends_with_slash(&self, u: &Address) -> bool { u.0.as_str().ends_with('/') }
    fn url_push_slash(&self, u: &Address) -> Option<Address> { assert!(!u.0.as_str().ends_with('/'), "obligation: a second slash"); Url::parse(&format!("{}/", u.0)).ok().map(Address::base) }
    fn url_starts_with(&self, u: &Address, base: &Address) -> bool { u.0.as_str().starts_with(base.0.as_str()) }
    fn url_clone(&self, u: &Address) -> Address { Address(u.0.clone(), u.1) }
    fn fetch(&mut self, url: &Address, _: Tracked<&GLog<P>>) -> Result<Part, TransportErrorKind> {
        assert!(url.1, "obligation: an address is asked for that no join made");
        self.server.get(&url.0).map(|p| Part { given: vec![], left: p.into_iter() }).map_err(kind)
    }
    fn next(&mut self, s: &mut Part, _: Ghost<Want>, _: Tracked<&GLog<P>>) -> Option<Result<Vec<u8>, TransportErrorKind>> {
        loop {
            match s.left.next()? {
                Ok(b) if b.is_empty() => continue,
                Ok(b) => { s.given.extend_from_slice(&b); return Some(Ok(b)); }
                Err(k) => return Some(Err(kind(k))),
            }
        }
    }
    fn stop(&mut self, _: &mut Part, _: Ghost<Want>, _: Tracked<&GLog<P>>) {}

    fn canonicalize(&mut self, p: &Place) -> Res<Place> { ok(p.0.canonicalize()).map(Place::base) }
    fn is_dir(&mut self, p: &Place) -> bool { p.0.is_dir() }
    fn create_dir_all(&mut self, p: &Place, _: Ghost<Place>) -> Res<()> { ok(std::fs::create_dir_all(&p.0)) }
    fn path_join(&self, p: &Place, name: &str) -> Place { Place(p.0.join(name), true) }
    fn path_parent(&self, p: &Place) -> Option<Place> { p.0.parent().map(|x| Place::base(x.to_path_buf())) }
    fn path_starts_with(&self, p: &Place, base: &Place) -> bool { p.0.starts_with(&base.0) }
    fn temp_in(&mut self, dir: &Place, _: Ghost<Place>) -> Res<Temp> { ok(tempfile::NamedTempFile::new_in(&dir.0)).map(Temp) }
    fn temp_write(&mut self, t: &mut Temp, b: &Vec<u8>) -> Res<()> { ok(t.0.write_all(b)) }
    fn persist(&mut self, t: Temp, p: &Place, _: Ghost<Way<Place>>, _: Tracked<&GLog<P>>) -> Res<()> { assert!(p.1, "obligation: a target is put where no join leads"); ok(t.0.persist(&p.0)).map(|_| ()) }
    fn write_file(&mut self, p: &Place, b: &Vec<u8>, _: Ghost<Place>, _: Tracked<&GLog<P>>) -> Res<()> { assert!(p.1, "obligation: a copy is written where no join leads"); ok(std::fs::write(&p.0, b)) }
}
