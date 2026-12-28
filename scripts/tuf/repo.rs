// A TUF repository for the tests: it signs its own metadata, can make one mistake at a time, and serves its files in memory.
#![allow(dead_code)]
use std::cell::Cell;
use std::collections::{BTreeMap, BTreeSet};
use std::sync::{Arc, Mutex};

use aws_lc_rs::digest::{digest, SHA256};
use aws_lc_rs::signature::{Ed25519KeyPair, KeyPair};
use futures::StreamExt;
use serde_json::{json, Map, Value};
use tough::schema::{Role as _, Root, Signed, Snapshot, Targets, Timestamp};
use tough::{Bytes, Transport, TransportError, TransportErrorKind, TransportStream};
use url::Url;

pub const METADATA: &str = "https://repo.test/metadata/";
pub const TARGETS: &str = "https://repo.test/targets/";

// ---- the clock, which the tests set ----

thread_local! { static NOW: Cell<i64> = const { Cell::new(0) }; }
/// The time from now on, in this thread, in seconds; it stands still.
pub fn set_now(at: i64) { NOW.set(at); }
pub fn now() -> i64 { NOW.get() }

/// The program's own `clock_gettime` comes before libc's: `SystemTime::now` reads the time that the test has set.
///
/// # Safety
/// As libc's.
#[no_mangle]
pub unsafe extern "C" fn clock_gettime(clock: libc::clockid_t, out: *mut libc::timespec) -> libc::c_int {
    if clock == libc::CLOCK_REALTIME && NOW.get() != 0 {
        unsafe { (*out).tv_sec = NOW.get(); (*out).tv_nsec = 0; }
        return 0;
    }
    unsafe { libc::syscall(libc::SYS_clock_gettime, clock, out) as libc::c_int }
}

// ---- random choices, from a seed ----

pub struct Rng(pub u64);
impl Rng {
    pub fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }
    pub fn below(&mut self, n: usize) -> usize { (self.next() % n as u64) as usize }
    pub fn one_in(&mut self, n: usize) -> bool { self.below(n) == 0 }
    pub fn pick<'a, T>(&mut self, from: &'a [T]) -> &'a T { &from[self.below(from.len())] }
}

// ---- keys and signatures ----

pub struct Signer { pair: Ed25519KeyPair, pub id: String, pub json: Value }

pub fn sha256(b: &[u8]) -> Vec<u8> { digest(&SHA256, b).as_ref().to_vec() }

/// Key number `n`, always the same.
pub fn signer(n: usize) -> Signer {
    let pair = Ed25519KeyPair::from_seed_unchecked(&sha256(format!("key {n}").as_bytes())).unwrap();
    let json = json!({"keytype": "ed25519", "scheme": "ed25519", "keyval": {"public": hex::encode(pair.public_key().as_ref())}});
    let key: tough::schema::key::Key = serde_json::from_value(json.clone()).unwrap();
    Signer { pair, id: hex::encode(key.key_id().unwrap().as_ref() as &[u8]), json }
}

/// Canonical JSON.
pub fn canonical_json<T: serde::Serialize>(v: &T) -> Vec<u8> {
    let mut out = vec![];
    v.serialize(&mut serde_json::Serializer::with_formatter(&mut out, olpc_cjson::CanonicalFormatter::new())).unwrap();
    out
}
fn canonical(body: &Value) -> Vec<u8> {
    let b = body.clone();
    let theirs = match body["_type"].as_str().unwrap() {
        // upstream does not read a document with a wrong key ID
        "root" => serde_json::from_value::<Root>(b).ok().map(|d| d.canonical_form()),
        "timestamp" => Some(serde_json::from_value::<Timestamp>(b).unwrap().canonical_form()),
        "snapshot" => Some(serde_json::from_value::<Snapshot>(b).unwrap().canonical_form()),
        _ => serde_json::from_value::<Targets>(b).ok().map(|d| d.canonical_form()),
    };
    let ours = canonical_json(body);
    if let Some(d) = theirs { assert_eq!(d.unwrap(), ours, "canonical JSON"); }
    ours
}

/// The file with `body`, signed by these keys, in this order.
pub fn sign(body: &Value, by: &[usize]) -> Vec<u8> { sign_as(body, by, None) }
/// The same, and key `also.0` signs once more under the key ID `also.1`.
fn sign_as(body: &Value, by: &[usize], also: Option<(usize, String)>) -> Vec<u8> {
    let data = canonical(body);
    let by = by.iter().map(|k| (*k, signer(*k).id)).chain(also);
    let sigs: Vec<Value> = by.map(|(k, id)| json!({"keyid": id, "sig": hex::encode(signer(k).pair.sign(&data).as_ref())})).collect();
    serde_json::to_vec_pretty(&json!({"signed": body, "signatures": sigs})).unwrap()
}

/// A key ID that is no key's.
pub fn made_up(id: &str) -> String { hex::encode(sha256(id.as_bytes())) }
/// A mistake in the key IDs of `at`, which lists keys and roles (a root, or delegations), about key `id`: it stands under a made-up ID, or under its
/// own and a made-up one, both of which count for the roles that it signs for.
fn wrong_ids(at: &mut Value, id: &str, how: How) {
    let made = made_up(id);
    let key = at["keys"][id].clone();
    let keys = at["keys"].as_object_mut().unwrap();
    if how == How::KeyId { keys.remove(id); }
    keys.insert(made.clone(), key);
    let roles: Vec<&mut Value> = match &mut at["roles"] { Value::Object(m) => m.values_mut().collect(), Value::Array(v) => v.iter_mut().collect(), _ => vec![] };
    for r in roles {
        let ids = r["keyids"].as_array_mut().unwrap();
        if !ids.contains(&json!(id)) { continue; }
        if how == How::KeyId { for x in ids.iter_mut().filter(|x| **x == json!(id)) { *x = json!(made); } } else {
            ids.push(json!(made));
            r["threshold"] = json!(r["threshold"].as_u64().unwrap() + 1);
        }
    }
}
/// The file with its first key listed twice, under the same ID.
fn doubled(file: Vec<u8>) -> Vec<u8> {
    let v: Value = serde_json::from_slice(&file).unwrap();
    let at = if v["signed"]["_type"] == "root" { &v["signed"] } else { &v["signed"]["delegations"] };
    let Some((id, key)) = at["keys"].as_object().and_then(|m| m.iter().next()) else { return file };
    let text = String::from_utf8(file).unwrap();
    let (before, after) = text.split_once("\"keys\": {").unwrap();
    format!("{before}\"keys\": {{\"{id}\": {key},{after}").into_bytes()
}

pub const DAY: i64 = 24 * 3600;
pub fn date(days: i64) -> String { jiff::Timestamp::from_second(now() + DAY * days).unwrap().strftime("%Y-%m-%dT%H:%M:%SZ").to_string() }

// ---- what a repository says ----

#[derive(Clone, PartialEq, Debug)]
pub struct Quorum { pub keys: Vec<usize>, pub need: u64 }
impl Quorum {
    pub fn of(keys: &[usize], need: u64) -> Quorum { Quorum { keys: keys.to_vec(), need } }
    fn json(&self) -> Value { json!({"keyids": self.keys.iter().map(|k| signer(*k).id).collect::<Vec<_>>(), "threshold": self.need}) }
}
#[derive(Clone, Debug)]
pub enum Paths { Globs(Vec<String>), Hashes(Vec<String>) }
#[derive(Clone, Debug)]
pub struct Edge { pub by: Quorum, pub paths: Paths, pub terminating: bool, pub role: Role }
#[derive(Clone, Debug)]
pub struct Role { pub name: String, pub version: u64, pub days: i64, pub targets: Vec<(String, Vec<u8>)>, pub below: Vec<Edge>, pub delegates: bool }
impl Role {
    pub fn new(name: &str, targets: &[(&str, &str)]) -> Role {
        Role { name: name.into(), version: 1, days: 20, targets: targets.iter().map(|(n, b)| (n.to_string(), b.as_bytes().to_vec())).collect(), below: vec![], delegates: true }
    }
    pub fn with(mut self, e: Edge) -> Role { self.below.push(e); self }
    /// Every role below this one, in the order in which they are searched.
    pub fn all(&self) -> Vec<&Role> { self.below.iter().flat_map(|e| std::iter::once(&e.role).chain(e.role.all())).collect() }
    pub fn all_mut(&mut self) -> Vec<&mut Role> {
        let mut out = vec![];
        let mut todo: Vec<&mut Role> = self.below.iter_mut().map(|e| &mut e.role).collect();
        while let Some(r) = todo.pop() {
            let r: *mut Role = r;
            // SAFETY: the vector holds each role once, and nobody uses `below` through it while this list is made.
            unsafe { todo.extend((*r).below.iter_mut().map(|e| &mut e.role)); out.push(&mut *r); }
        }
        out
    }
}
pub fn edge(name: &str, key: usize, globs: &[&str], targets: &[(&str, &str)]) -> Edge {
    Edge { by: Quorum::of(&[key], 1), paths: Paths::Globs(globs.iter().map(|g| g.to_string()).collect()), terminating: false, role: Role::new(name, targets) }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Which { Root, Timestamp, Snapshot, Targets, Role(usize), File(usize) }
/// One mistake, or one attack.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum How { Garbage, WrongKeys, TooFew, Twice, Expired, Missing, Refused, Cut, CutMissing, Hash, Length, Version, NoEntry, Extra, OnlyOld, OnlyNew, KeyId, Alias, Doubled }
/// Mistakes in the key IDs of a file that lists keys: one stands under another ID, or under a second one too, or twice under its own.
pub const IDS: [How; 3] = [How::KeyId, How::Alias, How::Doubled];
pub const HOW: [How; 19] = [How::Garbage, How::WrongKeys, How::TooFew, How::Twice, How::Expired, How::Missing, How::Refused, How::Cut, How::CutMissing,
    How::Hash, How::Length, How::Version, How::NoEntry, How::Extra, How::OnlyOld, How::OnlyNew, How::KeyId, How::Alias, How::Doubled];
pub type Bad = Option<(Which, How)>;

#[derive(Clone, Debug)]
pub struct Repo {
    /// Every root file so far, version 1 first.
    pub roots: Vec<Vec<u8>>,
    pub root: Quorum,
    pub timestamp: Quorum,
    pub snapshot: Quorum,
    pub targets: Quorum,
    pub consistent: bool,
    pub timestamp_version: u64,
    /// For how long a timestamp file is good.
    pub timestamp_days: i64,
    pub snapshot_version: u64,
    pub top: Role,
    /// Lengths and hashes are listed.
    pub listed: bool,
    /// When the root files expire.
    pub root_dates: Vec<i64>,
    /// With consistent snapshots, a target is also where upstream looks for it.
    pub both_places: bool,
}

/// `HASH.dir/name`, as upstream writes it, the way TUF does: `dir/HASH.name`. Every other path stays as it is.
pub fn in_place(path: &str) -> String {
    let start = path.match_indices('/').map(|(i, _)| i + 1).chain([0]).find(|i| {
        let b = &path.as_bytes()[*i..];
        b.len() > 65 && b[..64].iter().all(u8::is_ascii_hexdigit) && b[64] == b'.'
    });
    let Some(i) = start else { return path.to_string() };
    let (before, hash, rest) = (&path[..i], &path[i..i + 65], &path[i + 65..]);
    let file = rest.rfind('/').map_or(0, |j| j + 1);
    format!("{before}{}{hash}{}", &rest[..file], &rest[file..])
}

pub fn role_file(name: &str) -> String {
    const ESCAPE: percent_encoding::AsciiSet = percent_encoding::NON_ALPHANUMERIC.remove(b'_').remove(b'.').remove(b'-').remove(b'~');
    percent_encoding::utf8_percent_encode(name, &ESCAPE).to_string()
}

impl Repo {
    /// A repository with one root file; its top-level roles have a key each.
    pub fn new(top: Role) -> Repo {
        let mut r = Repo {
            roots: vec![], root: Quorum::of(&[0], 1), timestamp: Quorum::of(&[1], 1), snapshot: Quorum::of(&[2], 1), targets: Quorum::of(&[3], 1),
            consistent: true, timestamp_version: 1, timestamp_days: 1, snapshot_version: 1, top, listed: true, root_dates: vec![], both_places: true,
        };
        r.new_root(&r.root.clone(), None);
        r
    }
    fn root_body(&self, version: u64, expires: &str) -> Value {
        let mut keys = Map::new();
        for k in [&self.root, &self.timestamp, &self.snapshot, &self.targets].into_iter().flat_map(|q| &q.keys) { let s = signer(*k); keys.insert(s.id, s.json); }
        json!({"_type": "root", "spec_version": "1.0.0", "consistent_snapshot": self.consistent, "version": version, "expires": expires, "keys": keys,
            "roles": {"root": self.root.json(), "timestamp": self.timestamp.json(), "snapshot": self.snapshot.json(), "targets": self.targets.json()}, "x-note": "as is"})
    }
    /// Publishes the next root file, signed by the root keys before it and by its own.
    pub fn new_root(&mut self, before: &Quorum, how: Option<How>) {
        let version = self.roots.len() as u64 + 1;
        let mut body = self.root_body(if how == Some(How::Version) { version + 1 } else { version }, &date(if how == Some(How::Expired) { -1 } else { 30 }));
        self.root_dates.push(now() + 30 * DAY);
        let own: Vec<usize> = self.root.keys.iter().copied().take(self.root.need as usize).collect();
        let mut by: Vec<usize> = before.keys.iter().copied().take(before.need as usize).collect();
        match how {
            Some(How::OnlyOld) => (),
            Some(How::OnlyNew) => by = own,
            Some(How::WrongKeys) => by = vec![40],
            Some(How::TooFew) => { by.pop(); }
            Some(How::Twice) => { let k = by[0]; by.push(k); }
            _ => { for k in own { if !by.contains(&k) { by.push(k); } } }
        }
        self.roots.push(match how {
            Some(How::Garbage) => b"{\"signed\":".to_vec(),
            Some(h @ (How::KeyId | How::Alias)) => {
                let k = self.root.keys[0];
                wrong_ids(&mut body, &signer(k).id, h);
                sign_as(&body, &by, Some((k, made_up(&signer(k).id))))
            }
            Some(How::Doubled) => doubled(sign(&body, &by)),
            _ => sign(&body, &by),
        });
    }

    fn seal(body: &mut Value, by: &Quorum, how: Option<How>) -> Vec<u8> {
        if how == Some(How::Expired) { body["expires"] = json!(date(-1)); }
        if how == Some(How::Version) { body["version"] = json!(body["version"].as_u64().unwrap() + 1); }
        let mut keys: Vec<usize> = vec![];
        for k in &by.keys { if keys.len() < by.need as usize && !keys.contains(k) { keys.push(*k); } }
        match how {
            Some(How::Garbage) => return b"not json".to_vec(),
            Some(How::WrongKeys) => keys = vec![40, 41],
            Some(How::TooFew) => { keys.pop(); }
            Some(How::Twice) => { let k = keys[0]; keys.push(k); }
            Some(How::Extra) => { keys.insert(0, 42); }
            Some(h @ (How::KeyId | How::Alias)) => {
                let first = body["delegations"]["keys"].as_object().and_then(|m| m.keys().next().cloned());
                if let Some(id) = first { wrong_ids(&mut body["delegations"], &id, h); }
            }
            Some(How::Doubled) => return doubled(sign(body, &keys)),
            _ => (),
        }
        sign(body, &keys)
    }
    /// The entry of a file in a listing.
    fn entry(&self, file: &[u8], version: u64, how: Option<How>) -> Value {
        let mut e = json!({"version": version});
        if self.listed || matches!(how, Some(How::Hash | How::Length)) {
            e["length"] = json!(if how == Some(How::Length) { file.len() - 1 } else { file.len() });
            e["hashes"] = json!({"sha256": hex::encode(sha256(if how == Some(How::Hash) { b"another" } else { file }))});
        }
        e
    }
    fn role_body(&self, r: &Role) -> Value {
        let targets: Map<String, Value> = r.targets.iter()
            .map(|(n, b)| (n.clone(), json!({"length": b.len(), "hashes": {"sha256": hex::encode(sha256(b))}, "custom": {"of": r.name}}))).collect();
        let mut body = json!({"_type": "targets", "spec_version": "1.0.0", "version": r.version, "expires": date(r.days), "targets": targets});
        if r.delegates {
            let mut keys = Map::new();
            for k in r.below.iter().flat_map(|e| &e.by.keys) { let s = signer(*k); keys.insert(s.id, s.json); }
            let roles: Vec<Value> = r.below.iter().map(|e| {
                let mut v = e.by.json();
                v["name"] = json!(e.role.name);
                v["terminating"] = json!(e.terminating);
                match &e.paths { Paths::Globs(g) => v["paths"] = json!(g), Paths::Hashes(h) => v["path_hash_prefixes"] = json!(h) }
                v
            }).collect();
            body["delegations"] = json!({"keys": keys, "roles": roles});
        }
        body
    }

    /// The files of the repository as it is now, with one mistake.
    pub fn files(&self, bad: Bad) -> Files {
        let on = |w: Which| bad.and_then(|(x, h)| if x == w { Some(h) } else { None });
        let mut files = Files { bad, ..Files::default() };
        let numbered = |v: u64, name: &str| if self.consistent { format!("{v}.{name}") } else { name.to_string() };
        let mut meta = Map::new();

        // targets, and every role below
        let mut n_file = 0;
        let mut roles: Vec<(&Role, &Quorum, Which)> = vec![(&self.top, &self.targets, Which::Targets)];
        fn collect<'a>(r: &'a Role, out: &mut Vec<(&'a Role, &'a Quorum, Which)>) {
            for e in &r.below { out.push((&e.role, &e.by, Which::Role(out.len() - 1))); collect(&e.role, out); }
        }
        collect(&self.top, &mut roles);
        for (r, by, w) in roles {
            let how = on(w);
            let name = format!("{}.json", r.name);
            let bytes = Self::seal(&mut self.role_body(r), by, how);
            if w == Which::Targets { files.dates.insert(now() + r.days * DAY); } else { files.role_dates.insert(now() + if how == Some(How::Expired) { -1 } else { r.days } * DAY); }
            if how != Some(How::NoEntry) { meta.insert(name, self.entry(&bytes, r.version, how)); }
            let file = if w == Which::Targets { "targets.json".to_string() } else { format!("{}.json", role_file(&r.name)) };
            files.put(METADATA, &numbered(r.version, &file), bytes, how);
            for (n, b) in &r.targets {
                let how = on(Which::File(n_file));
                n_file += 1;
                let Ok(name) = tough::TargetName::new(n.as_str()) else { continue };
                let served = match how { Some(How::Hash | How::Garbage) => b"something else".to_vec(), Some(How::Length) => b[..b.len() / 2].to_vec(), Some(How::Extra) => [&b[..], b"and more"].concat(), _ => b.clone() };
                if self.consistent {
                    // where TUF puts it, and where upstream looks for it (F10)
                    let theirs = format!("{}.{}", hex::encode(sha256(b)), name.resolved());
                    files.put(TARGETS, &in_place(&theirs), served.clone(), how);
                    if self.both_places { files.put(TARGETS, &theirs, served, how); }
                } else { files.put(TARGETS, name.resolved(), served, how); }
            }
        }

        let how = on(Which::Snapshot);
        let mut body = json!({"_type": "snapshot", "spec_version": "1.0.0", "version": self.snapshot_version, "expires": date(10), "meta": meta});
        let bytes = Self::seal(&mut body, &self.snapshot, how);
        files.put(METADATA, &numbered(self.snapshot_version, "snapshot.json"), bytes.clone(), how);

        let mut meta = Map::new();
        if how != Some(How::NoEntry) { meta.insert("snapshot.json".into(), self.entry(&bytes, self.snapshot_version, how)); }
        let how = on(Which::Timestamp);
        if how == Some(How::NoEntry) { meta.insert("more.json".into(), json!({"version": 1})); }
        if how == Some(How::Hash) { let e = meta.remove("snapshot.json"); meta.extend(e.map(|e| ("other.json".to_string(), e))); }
        files.dates.extend([now() + self.timestamp_days * DAY, now() + 10 * DAY]);
        files.dates.extend(&self.root_dates);
        let mut body = json!({"_type": "timestamp", "spec_version": "1.0.0", "version": self.timestamp_version, "expires": date(self.timestamp_days), "meta": meta});
        files.put(METADATA, "timestamp.json", Self::seal(&mut body, &self.timestamp, how), how);

        for (i, b) in self.roots.iter().enumerate() {
            let how = if i + 1 == self.roots.len() && i > 0 { on(Which::Root) } else { None };
            files.put(METADATA, &format!("{}.root.json", i + 1), b.clone(), how);
        }
        files
    }
}

// ---- the server ----

#[derive(Clone, Debug)]
pub struct Answer { pub bytes: Vec<u8>, pub refuse: Option<TransportErrorKind>, pub cut: Option<(usize, TransportErrorKind)>, pub step: usize }

#[derive(Clone, Default, Debug)]
pub struct Files {
    pub at: BTreeMap<String, Answer>,
    /// When the metadata expires: the top-level files, and the roles below.
    pub dates: BTreeSet<i64>,
    pub role_dates: BTreeSet<i64>,
    pub bad: Bad,
}
impl Files {
    pub fn put(&mut self, base: &str, name: &str, bytes: Vec<u8>, how: Option<How>) {
        let Ok(url) = Url::parse(base).unwrap().join(name) else { return };
        let half = bytes.len() / 2;
        let (refuse, cut) = match how {
            Some(How::Missing) => return,
            Some(How::Refused) => (Some(TransportErrorKind::Other), None),
            Some(How::Cut) => (None, Some((half, TransportErrorKind::Other))),
            Some(How::CutMissing) => (None, Some((0, TransportErrorKind::FileNotFound))),
            _ => (None, None),
        };
        let step = 1 + bytes.len() / 3;
        self.at.insert(url.to_string(), Answer { bytes, refuse, cut, step });
    }
    pub fn answer(&self, url: &str) -> Result<Vec<Result<Vec<u8>, TransportErrorKind>>, TransportErrorKind> {
        let a = self.at.get(url).ok_or(TransportErrorKind::FileNotFound)?;
        if let Some(k) = a.refuse { return Err(k); }
        let whole = match a.cut { Some((n, _)) => &a.bytes[..n], None => &a.bytes[..] };
        let mut parts: Vec<Result<Vec<u8>, TransportErrorKind>> = whole.chunks(a.step).map(|c| Ok(c.to_vec())).collect();
        if let Some((_, k)) = a.cut { parts.push(Err(k)); }
        Ok(parts)
    }
}

/// What the server gives now, and what it was asked.
#[derive(Default, Debug)]
pub struct Served { pub files: Files, pub asked: Vec<String> }

#[derive(Clone, Default, Debug)]
pub struct Server(pub Arc<Mutex<Served>>);
impl Server {
    pub fn with(files: Files) -> Server { let s = Server::default(); s.serve(files); s }
    pub fn serve(&self, files: Files) { self.0.lock().unwrap().files = files; }
    pub fn take_asked(&self) -> Vec<String> { std::mem::take(&mut self.0.lock().unwrap().asked) }
    pub fn get(&self, url: &Url) -> Result<Vec<Result<Vec<u8>, TransportErrorKind>>, TransportErrorKind> {
        let mut s = self.0.lock().unwrap();
        s.asked.push(url.to_string());
        s.files.answer(url.as_str())
    }
}

#[async_trait::async_trait]
impl Transport for Server {
    async fn fetch(&self, url: Url) -> Result<TransportStream, TransportError> {
        let parts = self.get(&url).map_err(|k| TransportError::new(k, &url))?;
        Ok(futures::stream::iter(parts).map(move |p| p.map(Bytes::from).map_err(|k| TransportError::new(k, &url))).boxed_sync())
    }
}
trait BoxedSync { fn boxed_sync(self) -> TransportStream; }
impl<S: futures::Stream<Item = Result<Bytes, TransportError>> + Send + Sync + 'static> BoxedSync for S { fn boxed_sync(self) -> TransportStream { Box::pin(self) } }

pub fn doc<T: serde::de::DeserializeOwned>(b: &[u8]) -> Option<Signed<T>> { serde_json::from_slice(b).ok() }
