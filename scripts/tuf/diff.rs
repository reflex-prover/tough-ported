// The Verus-compiled port and the pinned upstream crate, side by side: each history gives both the same repository, datastore,
// directories and calls, and after every call compares the answer, what was asked of the server, and every file on disk.
//
// A history that reaches one of the port's fixes is counted, and may end in a difference (docs/ghost-log/tuf/findings.md).
mod host;
mod repo;

use std::cell::Cell;
use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};

use futures::StreamExt;
use host::{as_json, port_tree, target_name, Address, Place, Real};
use repo::*;
use serde_json::{json, Value};
use tough::schema::{Root, Signed, Targets};
use tough::{ExpirationEnforcement, IntoVec, Limits, Prefix, Repository, RepositoryLoader, TargetName};
use tuf_port::ports::tuf as port;
use tuf_port::ports::tuf::client::{Done, Op, Session};
use url::Url;
use vstd::prelude::Ghost;

const NAMES: [&str; 12] = ["a.txt", "b.txt", "dir/a.txt", "dir/b.bin", "dir/sub/c.txt", "x/../d.txt", "../e.txt", "/f.txt", "g h.txt", "dir//i.txt", "\u{e9}.txt", "%2e%2e/j"];
const GLOBS: [&str; 9] = ["*", "a.*", "dir/*", "dir/*/*", "*.txt", "?.txt", "dir/a.txt", "[ab].txt", "{a,b}.txt"];

/// What a full run must have seen.
const REACHED: [&str; 58] = [
    "Cache: CacheTargetMissing", "Cache: Cached", "Cache: ExpiredMetadata", "Cache: HashMismatch", "Cache: InvalidTargetName",
    "Cache: SaveTargetNotFound", "Cache: SaveTargetUnsafePath", "Cache: Transport(FileNotFound)", "CacheMetadata: Cached", "Load: DatastoreOpen",
    "Load: DatastoreRemove", "Load: ExpiredMetadata", "Load: HashMismatch", "Load: InvalidPath", "Load: MaxSizeExceeded", "Load: MaxUpdatesExceeded",
    "Load: MissingSnapshotMeta", "Load: OlderMetadata", "Load: OlderSnapshotInTimestamp", "Load: ParseMetadata", "Load: ParseTrustedMetadata",
    "Load: ReservedRoleName", "Load: SnapshotRoleMissing", "Load: SnapshotRoleRollback", "Load: SnapshotTargetsMetaMissing",
    "Load: SystemTimeSteppedBackward", "Load: TimestampMetaLength", "Load: Transport(FileNotFound)", "Load: Transport(Other)", "Load: VerifyMetadata",
    "Load: VerifyTrustedMetadata", "Load: VersionMismatch", "Load: ok", "Next: Complete", "Next: NoStream", "Next: Part", "Open: Absent",
    "Open: ExpiredMetadata", "Open: Opened", "Read: Absent", "Read: Data", "Read: ExpiredMetadata", "Read: HashMismatch", "Read: InvalidTargetName",
    "Read: SystemTimeSteppedBackward", "Read: Transport(FileNotFound)", "Read: UnsafeTargetNameDotDot", "Read: UnsafeTargetNameEmpty",
    "Read: UnsafeTargetNameSlash", "Restart: Ready", "Save: Absent", "Save: CacheTargetMissing", "Save: ExpiredMetadata", "Save: HashMismatch",
    "Save: SaveTargetOutdir", "Save: SaveTargetOutdirCanonicalize", "Save: SaveTargetUnsafePath", "Save: Saved",
];

/// What the caller is told, by either side.
#[derive(Clone, PartialEq, Debug)]
enum Out { Ready, Loaded(Value), NotLoaded, Failed(String), Absent, Data(Vec<u8>), Opened, Part(Vec<u8>), Complete, NoStream, Saved, Cached }

fn word(e: &dyn std::fmt::Debug) -> String { format!("{e:?}").split(|c: char| !c.is_alphanumeric()).next().unwrap().to_string() }

/// The kind of upstream's error, as the port names it.
fn up_error(e: &tough::error::Error) -> String {
    use tough::error::Error as E;
    match e {
        // [port, T4] an error of a stream is its kind
        E::Transport { source, .. } => {
            let mut s: Option<&dyn std::error::Error> = std::error::Error::source(source);
            while let Some(x) = s {
                if let Some(E::MaxSizeExceeded { .. } | E::HashMismatch { .. }) = x.downcast_ref::<E>() { return word(x.downcast_ref::<E>().unwrap()); }
                s = x.source();
            }
            format!("Transport({:?})", source.kind())
        }
        e => word(e),
    }
}
fn port_error(e: port::error::Error) -> String {
    use port::error::{Error as E, TransportErrorKind as K};
    macro_rules! names { ($($n:ident)*) => { match e {
        E::Transport(K::UnsupportedUrlScheme) => "Transport(UnsupportedUrlScheme)", E::Transport(K::FileNotFound) => "Transport(FileNotFound)", E::Transport(K::Other) => "Transport(Other)",
        $(E::$n => stringify!($n),)*
    } } }
    names!(DuplicateKeyId SignatureThreshold MissingRole RoleNotFound UnsafeTargetNameDotDot UnsafeTargetNameEmpty UnsafeTargetNameSlash TargetNameRootMissing
        TargetNameComponentsEmpty ParseTrustedMetadata VerifyTrustedMetadata ParseMetadata VerifyMetadata MaxUpdatesExceeded OlderMetadata ExpiredMetadata TimestampMetaLength
        MissingSnapshotMeta OlderSnapshotInTimestamp MetaMissing VersionMismatch SnapshotTargetsMetaMissing SnapshotRoleMissing SnapshotRoleRollback DelegatedRolesNotConsistent
        InvalidPath TargetNotFound SystemTimeSteppedBackward ReservedRoleName HashMismatch MaxSizeExceeded SaveTargetNotFound SaveTargetUnsafePath SaveTargetNoParent
        SaveTargetOutdir CacheTargetMissing InvalidTargetName JoinUrl ParseUrl JsonSerialization DatastoreOpen DatastoreSerialize DatastoreCreate DatastoreRemove FileWrite
        CacheFileWrite CacheDirectoryCreate AbsolutePath DirCreate NamedTempFileCreate NamedTempFilePersist SaveTargetOutdirCanonicalize).to_string()
}

fn up_tree(t: &Signed<Targets>) -> Value {
    let below: Vec<Value> = t.signed.delegations.iter().flat_map(|d| &d.roles).map(|r| json!([r.name, r.targets.as_ref().map(up_tree)])).collect();
    json!({"file": serde_json::to_value(t).unwrap(), "below": below})
}

/// Every file below `dir`, with its octets.
fn files_in(dir: &Path) -> BTreeMap<String, Vec<u8>> {
    let mut out = BTreeMap::new();
    let mut todo = vec![dir.to_path_buf()];
    while let Some(d) = todo.pop() {
        for e in std::fs::read_dir(&d).into_iter().flatten().flatten() {
            let p = e.path();
            if p.is_dir() { todo.push(p); } else { out.insert(p.strip_prefix(dir).unwrap().to_str().unwrap().to_string(), std::fs::read(&p).unwrap()); }
        }
    }
    out
}
/// The datastore: the documents, however they are written, and that there is a time.
fn stored(dir: &Path) -> BTreeMap<String, Value> {
    files_in(dir).into_iter().map(|(n, b)| {
        let v = if n == "latest_known_time.json" { json!("a time") } else { serde_json::from_slice(&b).unwrap_or_else(|_| json!(hex::encode(&b))) };
        (n, v)
    }).collect()
}

/// One call.
#[derive(Clone, Debug)]
enum Call {
    Restart,
    Load { shipped: Vec<u8>, limits: [u64; 5], safe: bool, slash: bool },
    Read(String), Open(String), Next(usize), Save(String, String, bool), Cache(String, Option<Vec<String>>, bool), CacheMetadata(String, bool),
}

fn brief(c: &Call) -> String {
    match c {
        Call::Load { shipped, limits, safe, .. } => format!("Load(root {:?}, {limits:?}, {safe})", doc::<Root>(shipped).map(|r| r.signed.version)),
        c => format!("{c:?}"),
    }
}

// ---- upstream ----

type Reading = std::pin::Pin<Box<dyn futures::Stream<Item = Result<tough::Bytes, tough::error::Error>>>>;
struct Up { dir: PathBuf, server: Server, repo: Option<&'static Repository>, streams: Vec<Option<Reading>> }
impl Up {
    fn end(&mut self) {
        self.streams.clear();
        // SAFETY: `load` leaked it, and only the streams, which are gone, still borrowed it.
        if let Some(r) = self.repo.take() { drop(unsafe { Box::from_raw(std::ptr::from_ref(r).cast_mut()) }); }
    }
    async fn call(&mut self, c: &Call, instead: &Option<Vec<u8>>) -> Out {
        let failed = |e: tough::error::Error| Out::Failed(up_error(&e));
        let prefix = |d: bool| if d { Prefix::Digest } else { Prefix::None };
        match c {
            Call::Restart => { self.end(); return Out::Ready; }
            Call::Load { shipped, limits: l, safe, slash } => {
                self.end();
                let shipped = instead.as_ref().unwrap_or(shipped);
                let base = |u: &str| Url::parse(if *slash { u } else { u.trim_end_matches('/') }).unwrap();
                let loader = RepositoryLoader::new(shipped, base(METADATA), base(TARGETS)).transport(self.server.clone()).datastore(self.dir.join("store"))
                    .limits(Limits { max_root_size: l[0], max_targets_size: l[1], max_timestamp_size: l[2], max_snapshot_size: l[3], max_root_updates: l[4] })
                    .expiration_enforcement(if *safe { ExpirationEnforcement::Safe } else { ExpirationEnforcement::Unsafe });
                return match loader.load().await {
                    Ok(r) => {
                        let v = json!({"root": r.root(), "timestamp": r.timestamp(), "snapshot": r.snapshot(), "targets": up_tree(r.targets())});
                        self.repo = Some(Box::leak(Box::new(r)));
                        Out::Loaded(v)
                    }
                    Err(e) => failed(e),
                };
            }
            _ => (),
        }
        if let Call::Next(k) = c {
            let Some(slot) = self.streams.get_mut(*k) else { return Out::NoStream };
            let Some(s) = slot else { return Out::NoStream };
            return match s.next().await {
                Some(Ok(b)) => Out::Part(b.to_vec()),
                Some(Err(e)) => { *slot = None; failed(e) }
                None => { *slot = None; Out::Complete }
            };
        }
        let Some(repo) = self.repo else { return Out::NotLoaded };
        match c {
            Call::Read(n) => {
                let n = match TargetName::new(n) { Ok(n) => n, Err(e) => return failed(e) };
                match repo.read_target(&n).await {
                    Ok(Some(s)) => match s.into_vec().await { Ok(d) => Out::Data(d), Err(e) => failed(e) },
                    Ok(None) => Out::Absent,
                    Err(e) => failed(e),
                }
            }
            Call::Open(n) => {
                let n = match TargetName::new(n) { Ok(n) => n, Err(e) => return failed(e) };
                match repo.read_target(&n).await {
                    Ok(Some(s)) => { self.streams.push(Some(Box::pin(s))); Out::Opened }
                    Ok(None) => Out::Absent,
                    Err(e) => failed(e),
                }
            }
            Call::Save(n, dir, digest) => {
                let n = match TargetName::new(n) { Ok(n) => n, Err(e) => return failed(e) };
                match repo.save_target(&n, self.dir.join(dir), prefix(*digest)).await {
                    Ok(()) => Out::Saved,
                    Err(tough::error::Error::SaveTargetNotFound { .. }) => Out::Absent,
                    Err(e) => failed(e),
                }
            }
            Call::Cache(dir, subset, chain) => match repo.cache(self.dir.join(dir).join("m"), self.dir.join(dir).join("t"), subset.as_deref(), *chain).await { Ok(()) => Out::Cached, Err(e) => failed(e) },
            Call::CacheMetadata(dir, chain) => match repo.cache_metadata(self.dir.join(dir), *chain).await { Ok(()) => Out::Cached, Err(e) => failed(e) },
            _ => unreachable!(),
        }
    }
}

// ---- the port ----

fn port_call(s: &mut Session<Real>, dir: &Path, c: &Call) -> Out {
    let at = |d: &str| Place::base(dir.join(d));
    let digest = |d: bool| if d { port::given::Prefix::Digest } else { port::given::Prefix::None };
    let op: Op<Real> = match c {
        Call::Restart => Op::Restart,
        Call::Load { shipped, limits: l, safe, slash } => {
            let base = |u: &str| Url::parse(if *slash { u } else { u.trim_end_matches('/') }).unwrap();
            Op::Load(port::repository::RepositoryLoader {
                root: shipped.clone(), metadata_base_url: Address::base(base(METADATA)), targets_base_url: Address::base(base(TARGETS)),
                limits: port::load::Limits { max_root_size: l[0], max_targets_size: l[1], max_timestamp_size: l[2], max_snapshot_size: l[3], max_root_updates: l[4] },
                expiration_enforcement: if *safe { port::load::ExpirationEnforcement::Safe } else { port::load::ExpirationEnforcement::Unsafe },
            })
        }
        Call::Read(n) => Op::Read(n.clone()),
        Call::Open(n) => Op::Open(n.clone()),
        Call::Next(k) => Op::Next(*k),
        Call::Save(n, d, p) => Op::Save(n.clone(), at(d), digest(*p)),
        Call::Cache(d, l, chain) => Op::Cache(Place::base(dir.join(d).join("m")), Place::base(dir.join(d).join("t")), l.clone(), *chain),
        Call::CacheMetadata(d, chain) => Op::CacheMetadata(at(d), *chain),
    };
    match s.step(&op) {
        Done::Ready => Out::Ready,
        Done::Loaded => {
            let r = s.repo.as_ref().unwrap();
            Out::Loaded(json!({"root": as_json(&r.root.signed.rest, &r.root.signatures), "timestamp": as_json(&r.timestamp.signed.rest, &r.timestamp.signatures),
                "snapshot": as_json(&r.snapshot.signed.rest, &r.snapshot.signatures), "targets": port_tree(&r.targets)}))
        }
        Done::NotLoaded => Out::NotLoaded,
        Done::Failed(e) => Out::Failed(port_error(e)),
        Done::Absent => Out::Absent,
        Done::Data(d) => Out::Data(d),
        Done::Opened => Out::Opened,
        Done::Part(b) => Out::Part(b),
        Done::Complete => Out::Complete,
        Done::NoStream => Out::NoStream,
        Done::Saved => Out::Saved,
        Done::Cached => Out::Cached,
    }
}

// ---- random repositories and histories ----

fn some_paths(rng: &mut Rng) -> Paths {
    if rng.one_in(3) {
        Paths::Hashes((0..1 + rng.below(3)).map(|_| hex::encode(sha256(rng.pick(&NAMES).as_bytes()))[..rng.below(3)].to_string()).collect())
    } else {
        Paths::Globs((0..1 + rng.below(2)).map(|_| if rng.one_in(3) { "*".into() } else if rng.one_in(3) { rng.pick(&NAMES).to_string() } else { rng.pick(&GLOBS).to_string() }).collect())
    }
}
/// Whether these paths cover the name.
fn covered(p: &Paths, name: &str) -> bool {
    let Ok(n) = TargetName::new(name) else { return false };
    match p {
        Paths::Globs(g) => g.iter().any(|g| globset::GlobBuilder::new(g).literal_separator(true).build().unwrap().compile_matcher().is_match(n.resolved())),
        Paths::Hashes(h) => h.iter().any(|h| hex::encode(sha256(n.resolved().as_bytes())).starts_with(h)),
    }
}
/// Under consistent snapshots, the port finds no target at such a path (F10): with the digest before the file name, the address is not below the
/// repository's. Upstream refuses the address too when snapshots are not consistent.
fn leads_away(name: &str) -> bool { TargetName::new(name).is_ok_and(|n| n.resolved().starts_with('/') || n.resolved().starts_with("%2e%2e/")) }

fn some_role(rng: &mut Rng, name: &str, paths: Option<&Paths>, depth: usize, made: &mut usize) -> Role {
    let mut r = Role::new(name, &[]);
    for n in NAMES {
        // seldom a target outside the role's paths, which is refused
        if rng.one_in(if leads_away(n) { 20 } else { 3 }) && (paths.map_or(true, |p| covered(p, n)) || rng.one_in(60)) { r.targets.push((n.into(), format!("{n} of {name} {}", rng.below(9)).into_bytes())); }
    }
    r.delegates = depth > 0 || rng.one_in(2);
    r.days = *rng.pick(&[1, 5, 20, 20]);
    if depth > 0 {
        for _ in 0..rng.below(4) {
            *made += 1;
            let name = match rng.below(40) { 0 => "timestamp".into(), 1 => "role1".into(), 2..=5 => format!("odd/../name {made}"), _ => format!("role{made}") };
            let k = 10 + rng.below(6);
            let by = match rng.below(5) { 0 => Quorum::of(&[k, k + 1], 2), 1 => Quorum::of(&[k, k + 1, k + 2], 1 + rng.below(2) as u64), 2 => Quorum::of(&[k, k], 1), _ => Quorum::of(&[k], 1) };
            let paths = some_paths(rng);
            let role = some_role(rng, &name, Some(&paths), depth - 1, made);
            r.below.push(Edge { by, paths, terminating: rng.one_in(4), role });
        }
    }
    r
}

/// The fixes that a load of these files may reach, whenever it comes.
fn fixes_in(repo: &Repo, bad: Bad) -> BTreeSet<&'static str> {
    let mut out = BTreeSet::new();
    let all = repo.top.all();
    // F2: a delegated role that the snapshot does not list
    if matches!(bad, Some((Which::Role(_), How::NoEntry))) { out.insert("F2"); }
    // F5: two delegations to one role
    let names: BTreeSet<&str> = all.iter().map(|r| r.name.as_str()).collect();
    if names.len() < all.len() { out.insert("F5"); }
    // F6: a role with the file name of a top-level role or of the latest known time
    if all.iter().any(|r| ["root", "timestamp", "snapshot", "targets", "latest_known_time"].contains(&role_file(&r.name).as_str())) { out.insert("F6"); }
    out
}

#[derive(Default)]
struct Seen {
    calls: BTreeMap<String, usize>, reached: BTreeMap<&'static str, usize>, ended: BTreeMap<&'static str, usize>,
    /// Loads refused for a mistake in the key IDs: of which file, and which mistake.
    ids: BTreeMap<String, usize>,
    histories: usize,
}

/// Errors about two files that both went back: upstream walks a `HashMap`, so which one it names is chance.
fn same(a: &Out, b: &Out) -> bool {
    const OLDER: [&str; 2] = ["SnapshotRoleMissing", "SnapshotRoleRollback"];
    a == b || matches!((a, b), (Out::Failed(x), Out::Failed(y)) if OLDER.contains(&x.as_str()) && OLDER.contains(&y.as_str()))
}

fn history(rt: &tokio::runtime::Runtime, seed: u64, seen: &mut Seen) {
    let mut rng = Rng(seed);
    let rng = &mut rng;
    set_now(1_800_000_000);
    let tmp = tempfile::tempdir().unwrap();
    let dirs = [tmp.path().join("up"), tmp.path().join("port")];
    for d in &dirs { std::fs::create_dir_all(d.join("store")).unwrap(); std::fs::create_dir_all(d.join("out")).unwrap(); }

    let mut made = 0;
    let depth = rng.below(3);
    let mut repo = Repo::new(some_role(rng, "targets", None, depth, &mut made));
    repo.consistent = rng.one_in(2);
    repo.listed = !rng.one_in(3);
    repo.timestamp_days = *rng.pick(&[1, 8]);
    for q in [&mut repo.root, &mut repo.timestamp, &mut repo.snapshot, &mut repo.targets] {
        if rng.one_in(3) { q.keys.push(5 + rng.below(3)); q.need = 1 + rng.below(2) as u64; }
    }
    repo.roots.clear();
    repo.new_root(&repo.root.clone(), if rng.one_in(60) { Some(*rng.pick(&HOW)) } else { None });

    let servers = [Server::default(), Server::default()];
    let mut up = Up { dir: dirs[0].clone(), server: servers[0].clone(), repo: None, streams: vec![] };
    let mut session = Session::new(Real { store: dirs[1].join("store"), server: servers[1].clone(), glob_split: Cell::new(false) }, Ghost::assume_new(), Ghost::assume_new());
    // what the server gives, and the fixes that it may reach
    let mut past: Vec<(Files, BTreeSet<&'static str>)> = vec![];
    let mut state = (repo.files(None), fixes_in(&repo, None));
    // the fixes that the loaded repository may reach
    let mut fixes: BTreeSet<&'static str> = BTreeSet::new();
    let mut shipped = repo.roots[0].clone();
    let mut said = vec![];
    let (mut loaded, mut opened) = (false, 0);
    // when the roles of the loaded repository expire
    let mut role_dates = BTreeSet::new();

    for step in 0..6 + rng.below(20) {
        if rng.one_in(6) {
            let by = *rng.pick(&[3600, 3600, DAY / 2, DAY, DAY, 4 * DAY, 5 * DAY, -1]);
            set_now(now() + by);
            said.push(format!("clock: {by}"));
        }
        // the server moves on, goes back, or makes a mistake
        if rng.one_in(3) {
            past.push(state.clone());
            if rng.one_in(8) { state = rng.pick(&past).clone(); said.push("server: an old state".to_string()); } else {
                let bad: Bad = if rng.one_in(2) { None } else {
                    let n = repo.top.all().len().max(1);
                    let which = match rng.below(8) { 0 => Which::Root, 1 => Which::Timestamp, 2 | 3 => Which::Snapshot, 4 => Which::Targets, 5 => Which::File(rng.below(6)), _ => Which::Role(rng.below(n)) };
                    Some((which, *rng.pick(&HOW)))
                };
                let back = |rng: &mut Rng, v: u64| if rng.one_in(25) { v.saturating_sub(1).max(1) } else { v + rng.below(2) as u64 };
                repo.timestamp_version = back(rng, repo.timestamp_version);
                repo.snapshot_version = back(rng, repo.snapshot_version);
                repo.top.version = back(rng, repo.top.version);
                for r in repo.top.all_mut() { r.version = back(rng, r.version); if rng.one_in(6) { r.targets.pop(); } }
                if rng.one_in(25) { repo.top.below.pop(); }
                let root_bad = match bad { Some((Which::Root, h)) => Some(h), _ => None };
                if root_bad.is_some() || rng.one_in(3) {
                    let keep = (repo.root.clone(), repo.timestamp.clone(), repo.snapshot.clone(), repo.roots.clone());
                    for _ in 0..1 + rng.below(2) {
                        let before = repo.root.clone();
                        if rng.one_in(3) { repo.root = Quorum::of(&[rng.below(3) * 20, 5 + rng.below(3)], 1 + rng.below(2) as u64); }
                        if rng.one_in(3) { repo.timestamp = Quorum::of(&[1 + rng.below(3) * 20], 1); }
                        if rng.one_in(3) { repo.snapshot = Quorum::of(&[2 + rng.below(3) * 20], 1); }
                        if rng.one_in(8) { repo.consistent = !repo.consistent; }
                        repo.new_root(&before, None);
                    }
                    if root_bad.is_some() {
                        let v = repo.roots.len() - 1;
                        let before = keep.0.clone();
                        repo.roots.truncate(keep.3.len().min(v));
                        repo.new_root(&before, root_bad);
                        state = (repo.files(bad), fixes_in(&repo, bad));
                        (repo.root, repo.timestamp, repo.snapshot, repo.roots) = keep;
                    } else { state = (repo.files(bad), fixes_in(&repo, bad)); }
                } else { state = (repo.files(bad), fixes_in(&repo, bad)); }
                said.push(format!("server: {bad:?}, {} roots", repo.roots.len()));
            }
        }
        for s in &servers { s.serve(state.0.clone()); }

        // the machine: a file of the datastore is damaged or cannot be reached
        let mut blocked = None;
        if rng.one_in(25) {
            let name = *rng.pick(&["timestamp.json", "snapshot.json", "latest_known_time.json"]);
            match rng.below(2) {
                0 => for d in &dirs { std::fs::write(d.join("store").join(name), b"{").unwrap(); },
                _ => {
                    let was: Vec<Option<Vec<u8>>> = dirs.iter().map(|d| { let p = d.join("store").join(name); let b = std::fs::read(&p).ok(); let _ = std::fs::remove_file(&p); std::fs::create_dir(&p).unwrap(); b }).collect();
                    blocked = Some((name, was));
                }
            }
            said.push(format!("datastore: {name} damaged or blocked: {}", blocked.is_some()));
        }

        let name = |rng: &mut Rng| if rng.one_in(20) { rng.pick(&["", "..", "/", "none", "dir/", "a.txt/..", "."]).to_string() } else { rng.pick(&NAMES).to_string() };
        let call = if step == 0 || blocked.is_some() || (!loaded && !rng.one_in(5)) || rng.one_in(6) {
            if rng.one_in(3) { shipped = repo.roots[repo.roots.len() - 1].clone(); } else if rng.one_in(12) { shipped = rng.pick(&repo.roots).clone(); }
            let shipped = if rng.one_in(40) { b"[]".to_vec() } else { shipped.clone() };
            let mut limits = [1 << 20, 1 << 20, 1 << 20, 1 << 20, 1024];
            if rng.one_in(10) { limits[rng.below(4)] = 700 + rng.below(1500) as u64; }
            if rng.one_in(10) { limits[4] = rng.below(3) as u64; }
            Call::Load { shipped, limits, safe: !rng.one_in(6), slash: !rng.one_in(6) }
        } else {
            match if opened > 0 && !rng.one_in(4) { 6 } else { rng.below(15) } {
                0 => Call::Restart,
                1..=3 => Call::Read(name(rng)),
                4 | 5 => Call::Open(name(rng)),
                6 => Call::Next(if rng.one_in(9) { 9 } else { rng.below(opened.max(1)) }),
                7..=9 => Call::Read(name(rng)),
                10..=12 => Call::Save(name(rng), rng.pick(&["out", "out", "out", "nowhere", "store/root.json"]).to_string(), rng.one_in(2)),
                13 => Call::Cache(format!("cache{step}"), if rng.one_in(2) { None } else { Some((0..rng.below(3)).map(|_| name(rng)).collect()) }, rng.one_in(2)),
                _ => Call::CacheMetadata(format!("cache{step}"), rng.one_in(2)),
            }
        };

        // F4: a stored root that is newer than the shipped one. Upstream is given it as the shipped one, so that both begin with the same root
        let mut instead = None;
        if let Call::Load { shipped, .. } = &call {
            fixes = state.1.clone();
            // F3: a file that expires at this very moment
            if state.0.dates.contains(&now()) || state.0.role_dates.contains(&now()) { fixes.insert("F3"); }
            role_dates = state.0.role_dates.clone();
            session.io.host.glob_split.set(false);
            let kept = std::fs::read(dirs[1].join("store/root.json")).ok();
            if let (Some(a), Some(b)) = (doc::<Root>(shipped), kept.as_deref().and_then(doc::<Root>)) {
                if b.signed.version > a.signed.version { *seen.reached.entry("F4").or_default() += 1; instead = kept; } else if b.signed != a.signed { fixes.insert("F4"); }
            }
        }

        // F8: a delegated role has expired since the load
        if role_dates.first().is_some_and(|d| *d <= now()) { fixes.insert("F8"); }
        let a = rt.block_on(up.call(&call, &instead));
        let b = port_call(&mut session, &dirs[1], &call);
        let asked = servers.each_ref().map(Server::take_asked);
        if session.io.host.glob_split.get() { fixes.insert("F9"); }
        match (&call, &b) { (Call::Load { .. } | Call::Restart, b) => { loaded = matches!(b, Out::Loaded(_)); opened = 0; } (_, Out::Opened) => opened += 1, _ => () }
        if let Call::Load { .. } = &call { for f in &fixes { *seen.reached.entry(f).or_default() += 1; } }

        if let Some((name, was)) = blocked {
            for (d, b) in dirs.iter().zip(was) { let p = d.join("store").join(name); std::fs::remove_dir(&p).unwrap(); if let Some(b) = b { std::fs::write(&p, b).unwrap(); } }
        }

        if let (Call::Load { .. }, Some((w, h)), Out::Failed(e)) = (&call, state.0.bad, &b) {
            let of = match w { Which::Root => "a root", Which::Targets | Which::Role(_) => "delegations", _ => "" };
            if IDS.contains(&h) && !of.is_empty() && e == "ParseMetadata" { *seen.ids.entry(format!("{h:?} in {of}")).or_default() += 1; }
        }

        // F10: upstream asks for a target, and keeps it, under its digest and then the whole path
        let theirs = asked[0].clone();
        let asked = [asked[0].iter().map(|u| in_place(u)).collect(), asked[1].clone()];
        if asked[0] != theirs { *seen.reached.entry("F10").or_default() += 1; }
        let consistent = up.repo.is_some_and(|r| r.root().signed.consistent_snapshot);
        let refused = |e: &str| b == Out::Failed(e.to_string());
        let mut now_only = None;
        match &call {
            Call::Read(n) | Call::Open(n) | Call::Save(n, ..) if leads_away(n) && consistent && refused("InvalidTargetName") => now_only = Some("F10"),
            Call::Save(n, _, true) if n.starts_with('/') && refused("SaveTargetUnsafePath") => now_only = Some("F10"),
            Call::Cache(_, list, _) if consistent && (refused("InvalidTargetName") || refused("SaveTargetUnsafePath")) && list.as_ref().map_or(true, |l| l.iter().any(|n| leads_away(n))) => now_only = Some("F10"),
            _ => (),
        }

        // `cache` without a list walks a `HashMap`: when one target fails, what came before it is chance
        let any_order = matches!(&call, Call::Cache(_, None, _));
        let mut wrong = vec![];
        if !same(&a, &b) && !(any_order && matches!((&a, &b), (Out::Failed(_), Out::Failed(_)))) { wrong.push(format!("answers: upstream {a:?}\n         port     {b:?}")); }
        if any_order {
            let (mut x, mut y) = (asked[0].clone(), asked[1].clone());
            x.sort(); y.sort();
            if a == Out::Cached && x != y { wrong.push(format!("asked: {x:?} / {y:?}")); }
        } else if asked[0] != asked[1] { wrong.push(format!("asked: upstream {:?}\n       port     {:?}", asked[0], asked[1])); }
        let (x, y) = (stored(&dirs[0].join("store")), stored(&dirs[1].join("store")));
        if x != y { wrong.push(format!("datastore: upstream {x:?}\n           port     {y:?}")); }
        let mut outs = vec!["out".to_string()];
        if let Call::Cache(d, ..) | Call::CacheMetadata(d, _) = &call { if !(any_order && a != Out::Cached) { outs.push(d.clone()); } }
        for d in outs {
            let (x, y) = (files_in(&dirs[0].join(&d)).into_iter().map(|(n, b)| (in_place(&n), b)).collect::<BTreeMap<_, _>>(), files_in(&dirs[1].join(&d)));
            if x != y { wrong.push(format!("{d}: upstream {:?} / port {:?}", x.keys(), y.keys())); }
        }

        let how = match &b { Out::Loaded(_) => "ok".into(), Out::Failed(e) => e.clone(), o => word(o) };
        *seen.calls.entry(format!("{}: {how}", word(&call))).or_default() += 1;
        if !wrong.is_empty() {
            if let Some(f) = now_only.as_ref().or(fixes.iter().next()) { *seen.ended.entry(f).or_default() += 1; break; }
            panic!("seed {seed}, step {step}: {}\n{}\nbefore: {said:#?}", brief(&call), wrong.join("\n"));
        }
        said.push(format!("{}: {how}", brief(&call)));
    }
    up.end();
    seen.histories += 1;
}

/// `TargetName::new`, on every short name over the characters that matter.
fn target_names() -> usize {
    let host = Real { store: PathBuf::new(), server: Server::default(), glob_split: Cell::new(false) };
    let marks = ["", "/", ".", "..", "a", " ", "\u{e9}", "%2e", "\\", "\0"];
    let mut n = 0;
    for i in 0..marks.len().pow(5) {
        let (mut k, mut s) = (i, String::new());
        for _ in 0..5 { s.push_str(marks[k % marks.len()]); k /= marks.len(); }
        let a = TargetName::new(s.as_str());
        let b = port::schema::TargetName::new(&host, s.clone());
        match (&a, &b) {
            (Ok(a), Ok(b)) => { let a = target_name(a); assert!(a.raw() == b.raw() && a.resolved() == b.resolved(), "{s:?}"); }
            (Err(a), Err(b)) => assert_eq!(up_error(a), port_error(*b), "{s:?}"),
            _ => panic!("{s:?}: upstream {:?}", a),
        }
        n += 1;
    }
    n
}

fn main() {
    let total: u64 = std::env::var("HISTORIES").ok().and_then(|s| s.parse().ok()).unwrap_or(3000);
    let first: u64 = std::env::var("SEED").ok().and_then(|s| s.parse().ok()).unwrap_or(1);
    println!("target names: {} alike", target_names());
    let threads = 16;
    let parts: Vec<Seen> = std::thread::scope(|s| {
        let all: Vec<_> = (0..threads).map(|t| s.spawn(move || {
            let rt = tokio::runtime::Builder::new_current_thread().enable_all().build().unwrap();
            let mut seen = Seen::default();
            for i in (t..total).step_by(threads as usize) { history(&rt, first + i, &mut seen); }
            seen
        })).collect();
        all.into_iter().map(|h| h.join().expect("a difference")).collect()
    });
    let mut all = Seen::default();
    for p in parts {
        all.histories += p.histories;
        for (k, v) in p.calls { *all.calls.entry(k).or_default() += v; }
        for (k, v) in p.reached { *all.reached.entry(k).or_default() += v; }
        for (k, v) in p.ids { *all.ids.entry(k).or_default() += v; }
        for (k, v) in p.ended { *all.ended.entry(k).or_default() += v; }
    }
    println!("{} histories, {} calls alike or excused by a fix", all.histories, all.calls.values().sum::<usize>());
    for (k, v) in &all.calls { println!("  {v:7} {k}"); }
    println!("loads that reach a fix, and histories that end in its difference:");
    for (k, v) in &all.reached { println!("  {k}: {v}, {}", all.ended.get(k).unwrap_or(&0)); }
    println!("loads refused for a wrong key ID: {:?}", all.ids);
    // the runs say something only about what they reach
    let missing: Vec<&str> = REACHED.iter().copied().filter(|k| !all.calls.contains_key(*k)).collect();
    assert!(total < 3000 || missing.is_empty(), "never seen: {missing:?}");
    assert!(total < 3000 || all.ids.len() == 2 * IDS.len(), "a mistake in key IDs was not seen: {:?}", all.ids);
    assert!(total < 3000 || ["F2", "F3", "F4", "F5", "F6", "F8", "F9", "F10"].iter().all(|f| all.reached.contains_key(f)), "a fix was not reached");
}
