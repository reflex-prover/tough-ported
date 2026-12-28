// What unmodified tough does on each group of error, retry and restart paths (docs/ghost-log/tuf/recovery-paths.md).
mod repo;

use std::path::{Path, PathBuf};

use futures::StreamExt;
use repo::*;
use serde_json::Value;
use tough::{ExpirationEnforcement, IntoVec, Limits, Prefix, Repository, RepositoryLoader, TargetName};
use url::Url;

const START: i64 = 1_800_000_000;

/// A machine with a datastore, and a server.
struct Client { dir: tempfile::TempDir, server: Server, root: Vec<u8>, limits: Limits, safe: bool, rt: tokio::runtime::Runtime }
impl Client {
    fn new(repo: &Repo) -> Client {
        let dir = tempfile::tempdir().unwrap();
        for d in ["store", "out"] { std::fs::create_dir(dir.path().join(d)).unwrap(); }
        let rt = tokio::runtime::Builder::new_current_thread().enable_all().build().unwrap();
        Client { dir, server: Server::with(repo.files(None)), root: repo.roots[0].clone(), limits: Limits::default(), safe: true, rt }
    }
    fn path(&self, p: &str) -> PathBuf { self.dir.path().join(p) }
    fn load(&self) -> Result<Repository, String> {
        let l = RepositoryLoader::new(&self.root, Url::parse(METADATA).unwrap(), Url::parse(TARGETS).unwrap()).transport(self.server.clone()).datastore(self.path("store"))
            .limits(self.limits).expiration_enforcement(if self.safe { ExpirationEnforcement::Safe } else { ExpirationEnforcement::Unsafe });
        self.rt.block_on(l.load()).map_err(|e| word(&e))
    }
    /// The next load, of these files.
    fn next(&self, files: Files) -> Result<Repository, String> { self.server.serve(files); self.load() }
    fn refused(&self, files: Files, why: &str) { assert_eq!(self.next(files).map(|_| ()), Err(why.to_string())); }
    /// The version of a stored file.
    fn stored(&self, file: &str) -> Option<u64> {
        let v: Value = serde_json::from_slice(&std::fs::read(self.path("store").join(file)).ok()?).ok()?;
        v["signed"]["version"].as_u64()
    }
    fn read(&self, r: &Repository, name: &str) -> Result<Option<Vec<u8>>, String> {
        self.rt.block_on(async {
            match r.read_target(&TargetName::new(name).unwrap()).await {
                Ok(Some(s)) => s.into_vec().await.map(Some).map_err(|e| format!("{e}")),
                Ok(None) => Ok(None),
                Err(e) => Err(word(&e)),
            }
        })
    }
    fn save(&self, r: &Repository, name: &str, out: &str, prefix: Prefix) -> Result<(), String> {
        self.rt.block_on(r.save_target(&TargetName::new(name).unwrap(), self.path(out), prefix)).map_err(|e| word(&e))
    }
    fn cache(&self, r: &Repository, out: &str, list: Option<&[&str]>, chain: bool) -> Result<(), String> {
        self.rt.block_on(r.cache(self.path(out).join("m"), self.path(out).join("t"), list, chain)).map_err(|e| word(&e))
    }
}
fn word(e: &dyn std::fmt::Debug) -> String { format!("{e:?}").split(|c: char| !c.is_alphanumeric()).next().unwrap().to_string() }
fn count(dir: &Path) -> usize { std::fs::read_dir(dir).map_or(0, Iterator::count) }

fn simple() -> Repo { set_now(START); Repo::new(Role::new("targets", &[("a.txt", "the a file"), ("dir/b.txt", "the b file")])) }
/// targets.json delegates to `one` and `two`.
fn delegating() -> Repo {
    set_now(START);
    Repo::new(Role::new("targets", &[("a.txt", "the a file")]).with(edge("one", 10, &["one/*"], &[("one/x", "x of one")])).with(edge("two", 11, &["two/*"], &[("two/y", "y of two")])))
}
fn rotate(r: &mut Repo, how: Option<How>) { let before = r.root.clone(); r.root = Quorum::of(&[20 + r.roots.len()], 1); r.new_root(&before, how); }
fn newer(r: &mut Repo) { r.timestamp_version += 1; r.snapshot_version += 1; r.top.version += 1; for x in r.top.all_mut() { x.version += 1; } }

fn r1_no_newer_root() {
    let mut r = simple();
    let c = Client::new(&r);
    rotate(&mut r, None);
    rotate(&mut r, None);
    // refused at once, or while it is read
    for how in [How::Missing, How::Refused, How::CutMissing] {
        let mut f = r.files(None);
        f.put(METADATA, "3.root.json", r.roots[2].clone(), Some(how));
        if how == How::Missing { f.at.remove(&format!("{METADATA}3.root.json")); }
        assert_eq!(c.next(f).unwrap().root().signed.version.get(), 2, "{how:?}");
        assert_eq!(c.stored("root.json"), Some(2));
    }
    assert_eq!(c.next(r.files(None)).unwrap().root().signed.version.get(), 3);
}

fn r2_a_newer_root_refused() {
    for (how, why) in [(How::Garbage, "ParseMetadata"), (How::KeyId, "ParseMetadata"), (How::Alias, "ParseMetadata"), (How::Doubled, "ParseMetadata"), (How::OnlyNew, "VerifyMetadata"), (How::OnlyOld, "VerifyMetadata"), (How::WrongKeys, "VerifyMetadata"),
        (How::Twice, "VerifyMetadata"), (How::Version, "OlderMetadata")] {
        let mut r = simple();
        let c = Client::new(&r);
        rotate(&mut r, None);
        rotate(&mut r, Some(how));
        // the load ends, and the root before it is kept
        c.refused(r.files(None), why);
        assert_eq!((c.stored("root.json"), c.stored("timestamp.json")), (Some(2), None), "{how:?}");
    }
    let mut r = simple();
    let mut c = Client::new(&r);
    rotate(&mut r, None);
    c.refused(r.files(Some((Which::Root, How::Cut))), "Transport");
    c.limits.max_root_size = 100;
    c.refused(r.files(None), "Transport");
    assert_eq!(c.stored("root.json"), None);
}

fn r3_too_many_roots() {
    let mut r = simple();
    let mut c = Client::new(&r);
    for _ in 0..3 { rotate(&mut r, None); }
    c.limits.max_root_updates = 3;
    c.refused(r.files(None), "MaxUpdatesExceeded");
    assert_eq!(c.stored("root.json"), Some(4));
    c.limits.max_root_updates = 4;
    assert!(c.load().is_ok());
}

fn r4_expired() {
    let mut r = simple();
    let mut c = Client::new(&r);
    rotate(&mut r, Some(How::Expired));
    c.refused(r.files(None), "ExpiredMetadata");
    // an expired root on the way does not matter
    rotate(&mut r, None);
    for w in [Which::Timestamp, Which::Snapshot, Which::Targets] { c.refused(r.files(Some((w, How::Expired))), "ExpiredMetadata"); }
    c.safe = false;
    assert!(c.next(r.files(Some((Which::Targets, How::Expired)))).is_ok());
}

fn r5_rotated_keys() {
    let mut r = simple();
    r.timestamp_version = 1000;
    let c = Client::new(&r);
    assert!(c.load().is_ok());
    // without a rotation, no way back
    r.timestamp_version = 2;
    c.refused(r.files(None), "OlderMetadata");
    let before = r.root.clone();
    r.timestamp = Quorum::of(&[30], 1);
    r.new_root(&before, None);
    assert!(c.next(r.files(None)).is_ok());
    assert_eq!(c.stored("timestamp.json"), Some(2));
}

fn r6_the_shipped_root() {
    let r = simple();
    let mut c = Client::new(&r);
    c.root = b"{}".to_vec();
    c.refused(r.files(None), "ParseTrustedMetadata");
    let mut other = simple();
    other.roots.clear();
    other.new_root(&other.root.clone(), Some(How::WrongKeys));
    c.root = other.roots[0].clone();
    c.refused(r.files(None), "VerifyTrustedMetadata");
    assert!(c.server.take_asked().is_empty());
}

fn r7_the_timestamp() {
    let mut r = simple();
    r.timestamp_version = 5;
    r.snapshot_version = 5;
    let c = Client::new(&r);
    assert!(c.load().is_ok());
    for (how, why) in [(How::Missing, "Transport"), (How::Refused, "Transport"), (How::Cut, "Transport"), (How::Garbage, "ParseMetadata"), (How::WrongKeys, "VerifyMetadata"),
        (How::TooFew, "VerifyMetadata"), (How::Twice, "VerifyMetadata"), (How::NoEntry, "TimestampMetaLength"), (How::Hash, "MissingSnapshotMeta")] {
        c.refused(r.files(Some((Which::Timestamp, how))), why);
    }
    let mut old = r.clone();
    old.timestamp_version = 4;
    c.refused(old.files(None), "OlderMetadata");
    old.timestamp_version = 6;
    old.snapshot_version = 4;
    c.refused(old.files(None), "OlderSnapshotInTimestamp");
    assert_eq!(c.stored("timestamp.json"), Some(5));
}

fn r8_the_snapshot() {
    let mut r = delegating();
    for _ in 0..4 { newer(&mut r); }
    let c = Client::new(&r);
    assert!(c.load().is_ok());
    let asked = |how| { let mut r = r.clone(); r.timestamp_version += 1; r.snapshot_version += 1; r.files(Some((Which::Snapshot, how))) };
    for (how, why) in [(How::Missing, "Transport"), (How::Refused, "Transport"), (How::Cut, "Transport"), (How::Hash, "Transport"), (How::Length, "Transport"), (How::Garbage, "ParseMetadata"),
        (How::WrongKeys, "VerifyMetadata"), (How::Version, "VersionMismatch")] { c.refused(asked(how), why); }
    // the timestamp above was good, and stays
    let mut old = r.clone();
    old.timestamp_version += 1;
    old.snapshot_version += 1;
    c.refused(old.files(Some((Which::Targets, How::NoEntry))), "SnapshotTargetsMetaMissing");
    c.refused(old.files(Some((Which::Role(1), How::NoEntry))), "SnapshotRoleMissing");
    old.top.below[1].role.version = 4;
    c.refused(old.files(None), "SnapshotRoleRollback");
    assert_eq!(c.stored("snapshot.json"), Some(5));
}

fn r9_the_targets_files() {
    let r = delegating();
    let c = Client::new(&r);
    for w in [Which::Targets, Which::Role(0), Which::Role(1)] {
        for (how, why) in [(How::Missing, "Transport"), (How::Refused, "Transport"), (How::Cut, "Transport"), (How::Hash, "Transport"), (How::Length, "Transport"), (How::Garbage, "ParseMetadata"),
            (How::WrongKeys, "VerifyMetadata"), (How::Twice, "VerifyMetadata"), (How::Version, "VersionMismatch"), (How::Expired, "ExpiredMetadata")] { c.refused(r.files(Some((w, how))), why); }
    }
    // the key IDs of the keys that it delegates to
    for how in IDS { c.refused(r.files(Some((Which::Targets, how))), "ParseMetadata"); }
    // one bad role is enough: no repository, though the others are good
    assert!(c.next(r.files(None)).is_ok());
}

fn r10_a_target_outside_its_role() {
    let mut r = delegating();
    r.top.below[0].role.targets.push(("two/z".into(), b"not its own".to_vec()));
    let c = Client::new(&r);
    c.refused(r.files(None), "InvalidPath");
}

fn r11_the_datastore() {
    let mut r = simple();
    let c = Client::new(&r);
    assert!(c.load().is_ok());
    // it cannot be read
    for f in ["latest_known_time.json", "timestamp.json", "snapshot.json"] {
        let p = c.path("store").join(f);
        let was = std::fs::read(&p).unwrap();
        std::fs::remove_file(&p).unwrap();
        std::fs::create_dir(&p).unwrap();
        c.refused(r.files(None), "DatastoreOpen");
        std::fs::remove_dir(&p).unwrap();
        std::fs::write(&p, was).unwrap();
    }
    // it cannot be written
    std::fs::remove_dir_all(c.path("store")).unwrap();
    c.refused(r.files(None), "DatastoreCreate");
    std::fs::create_dir(c.path("store")).unwrap();
    // it cannot be cleared after a rotation
    let before = r.root.clone();
    r.timestamp = Quorum::of(&[30], 1);
    r.new_root(&before, None);
    std::fs::create_dir(c.path("store/timestamp.json")).unwrap();
    c.refused(r.files(None), "DatastoreRemove");
}

fn r12_the_clock() {
    let r = simple();
    let c = Client::new(&r);
    let repo = c.load().unwrap();
    set_now(START - 1);
    c.refused(r.files(None), "SystemTimeSteppedBackward");
    assert_eq!(c.read(&repo, "a.txt"), Err("SystemTimeSteppedBackward".into()));
    set_now(START);
    assert!(c.load().is_ok());
}

fn r13_reading_a_target() {
    let r = simple();
    let c = Client::new(&r);
    let repo = c.load().unwrap();
    assert_eq!(c.read(&repo, "a.txt"), Ok(Some(b"the a file".to_vec())));
    assert_eq!(c.read(&repo, "c.txt"), Ok(None));
    let name = TargetName::new("a.txt").unwrap();
    for (how, gives) in [(How::Hash, true), (How::Length, true), (How::Extra, true), (How::Cut, true), (How::Refused, false), (How::Missing, false)] {
        c.server.serve(r.files(Some((Which::File(0), how))));
        let opened = c.rt.block_on(repo.read_target(&name));
        assert_eq!(opened.is_ok(), gives, "{how:?}");
        let Ok(s) = opened else { continue };
        // the caller sees the parts as they come, and then an error, not the end
        let mut s = Box::pin(s.unwrap());
        let last = c.rt.block_on(async { loop { match s.next().await { Some(Ok(_)) => (), x => break x } } });
        assert!(matches!(last, Some(Err(_))), "{how:?}");
    }
    set_now(START + DAY);
    assert_eq!(c.read(&repo, "a.txt"), Err("ExpiredMetadata".into()));
}

fn r14_a_name_that_leaves_the_base() {
    let mut r = simple();
    r.consistent = false;
    r.roots.clear();
    r.new_root(&r.root.clone(), None);
    r.top.targets.push(("/abs.txt".into(), b"x".to_vec()));
    let c = Client::new(&r);
    let repo = c.load().unwrap();
    c.server.take_asked();
    assert_eq!(c.read(&repo, "/abs.txt"), Err("InvalidTargetName".into()));
    assert!(c.server.take_asked().is_empty());
}

fn r15_saving_a_target() {
    let mut r = simple();
    r.top.targets.push(("/abs.txt".into(), b"x".to_vec()));
    let c = Client::new(&r);
    let repo = c.load().unwrap();
    let out = c.path("out");
    assert_eq!(c.save(&repo, "a.txt", "nowhere", Prefix::None), Err("SaveTargetOutdirCanonicalize".into()));
    assert_eq!(c.save(&repo, "a.txt", "store/root.json", Prefix::None), Err("SaveTargetOutdir".into()));
    assert_eq!(c.save(&repo, "/abs.txt", "out", Prefix::None), Err("SaveTargetUnsafePath".into()));
    assert_eq!(c.save(&repo, "none", "out", Prefix::None), Err("SaveTargetNotFound".into()));
    assert_eq!(c.save(&repo, "none", "out", Prefix::Digest), Err("CacheTargetMissing".into()));
    for how in [How::Hash, How::Extra, How::Cut, How::Length] {
        c.server.serve(r.files(Some((Which::File(0), how))));
        assert_eq!(c.save(&repo, "a.txt", "out", Prefix::None), Err("Transport".into()));
        assert_eq!(count(&out), 0, "{how:?}: a part of the file is left");
    }
    c.server.serve(r.files(None));
    std::fs::write(out.join("dir"), "a file").unwrap();
    assert_eq!(c.save(&repo, "dir/b.txt", "out", Prefix::None), Err("DirCreate".into()));
    std::fs::create_dir(out.join("a.txt")).unwrap();
    assert_eq!(c.save(&repo, "a.txt", "out", Prefix::None), Err("NamedTempFilePersist".into()));
    assert_eq!(count(&out), 2);
    std::fs::remove_dir(out.join("a.txt")).unwrap();
    // an older file is replaced only by a whole one
    std::fs::write(out.join("a.txt"), "old").unwrap();
    c.server.serve(r.files(Some((Which::File(0), How::Hash))));
    assert!(c.save(&repo, "a.txt", "out", Prefix::None).is_err());
    assert_eq!(std::fs::read(out.join("a.txt")).unwrap(), b"old");
    c.server.serve(r.files(None));
    assert_eq!(c.save(&repo, "a.txt", "out", Prefix::None), Ok(()));
    assert_eq!(std::fs::read(out.join("a.txt")).unwrap(), b"the a file");
}

fn r16_caching() {
    let mut r = simple();
    for _ in 0..3 { rotate(&mut r, None); }
    let mut c = Client::new(&r);
    c.root = r.roots[2].clone();
    let repo = c.load().unwrap();
    assert_eq!(c.cache(&repo, "all", None, true), Ok(()));
    for v in 1..=4 { assert_eq!(std::fs::read(c.path(&format!("all/m/{v}.root.json"))).unwrap(), r.roots[v - 1]); }
    // what the load has verified is written as it was, whatever the server gives now; an older root is checked
    let mut f = r.files(None);
    for v in [3, 4] { f.put(METADATA, &format!("{v}.root.json"), b"another".to_vec(), None); }
    c.server.serve(f.clone());
    assert_eq!(c.cache(&repo, "again", None, true), Ok(()));
    assert_eq!(std::fs::read(c.path("again/m/4.root.json")).unwrap(), r.roots[3]);
    for (bytes, why) in [(b"another".to_vec(), "ParseMetadata"), (r.roots[0].clone(), "VersionMismatch"), ({ let mut x = simple(); x.root = Quorum::of(&[35], 1); x.new_root(&x.root.clone(), None); x.roots[1].clone() }, "VerifyMetadata")] {
        f.put(METADATA, "2.root.json", bytes, None);
        c.server.serve(f.clone());
        assert_eq!(c.cache(&repo, why, None, true), Err(why.into()));
        assert!(!c.path(&format!("{why}/m/3.root.json")).exists());
    }
    c.server.serve(r.files(None));
    std::fs::write(c.path("full"), "a file").unwrap();
    assert_eq!(c.cache(&repo, "full", None, true), Err("CacheDirectoryCreate".into()));
    assert_eq!(c.cache(&repo, "names", Some(&[".."]), true), Err("UnsafeTargetNameDotDot".into()));
    std::fs::create_dir_all(c.path("blocked/m/timestamp.json")).unwrap();
    assert_eq!(c.cache(&repo, "blocked", Some(&[]), true), Err("CacheFileWrite".into()));
}

fn r17_names() {
    for (n, why) in [("..", "UnsafeTargetNameDotDot"), ("", "UnsafeTargetNameEmpty"), (".", "UnsafeTargetNameEmpty"), ("a/..", "UnsafeTargetNameEmpty"), ("/", "UnsafeTargetNameSlash"), ("/..", "UnsafeTargetNameSlash")] {
        assert_eq!(TargetName::new(n).map(|_| ()).map_err(|e| word(&e)), Err(why.to_string()), "{n:?}");
    }
    assert_eq!(TargetName::new("../../x/./y").unwrap().resolved(), "x/y");
}

/// F1 (awslabs/tough#963, fixed in 0.24.1; `f1.sh` runs this on 0.24.0): a cache holds the root files that the load verified, not what the
/// server gives when the cache is made.
fn f1_cached_roots_are_verified() {
    let mut r = simple();
    rotate(&mut r, None);
    let c = Client::new(&r);
    let repo = c.load().unwrap();
    let mut f = r.files(None);
    f.put(METADATA, "2.root.json", b"never verified".to_vec(), None);
    c.server.serve(f);
    assert_eq!(c.cache(&repo, "out", None, true), Ok(()));
    assert!(std::fs::read(c.path("out/m/2.root.json")).unwrap() == r.roots[1], "the cache holds a root file that nobody verified");
}

/// F2 (awslabs/tough#960): a delegated role that the snapshot does not list hides the roles after it, and the search goes on.
fn f2_a_role_missing_from_the_snapshot() {
    let r = delegating();
    let c = Client::new(&r);
    let repo = c.next(r.files(Some((Which::Role(0), How::NoEntry)))).unwrap();
    // `two` is listed, signed and served, and its target is reported as not there
    assert_eq!(c.read(&repo, "two/y"), Ok(None));
    assert_eq!(c.read(&c.next(r.files(None)).unwrap(), "two/y"), Ok(Some(b"y of two".to_vec())));
}

/// F3 (awslabs/tough#287): metadata that expires at the very moment of the update is accepted.
fn f3_the_last_moment() {
    let r = simple();
    let c = Client::new(&r);
    let files = r.files(None);
    set_now(START + DAY);
    assert!(c.next(files.clone()).is_ok());
    // the same clock, a moment later, or the same repository when a target is read
    assert_eq!(c.read(&c.load().unwrap(), "a.txt"), Err("ExpiredMetadata".into()));
    set_now(START + DAY + 1);
    c.refused(files, "ExpiredMetadata");
}

fn versions(r: &Repository) -> (u64, u64, u64) { (r.root().signed.version.get(), r.timestamp().signed.version.get(), r.snapshot().signed.version.get()) }
impl Client {
    fn text(&self, r: &Repository, name: &str) -> Option<String> { self.read(r, name).unwrap().map(|b| String::from_utf8(b).unwrap()) }
    /// The version of the root that the client ends with, and what it gets for a.txt.
    fn get(&self, f: Files) -> Result<(u64, String), String> { self.next(f).map(|r| (r.root().signed.version.get(), self.text(&r, "a.txt").unwrap())) }
}

/// The timestamp key was changed once since the shipped root. From then on every load deletes the stored timestamp, and an old one that the present key signed is taken.
fn f4_an_old_timestamp_after_a_rotation() {
    let mut r = simple();
    let c = Client::new(&r);
    let before = r.root.clone();
    r.timestamp = Quorum::of(&[30], 1);
    r.new_root(&before, None);
    (r.timestamp_version, r.snapshot_version) = (5, 5);
    let old = r.files(None);
    (r.timestamp_version, r.snapshot_version) = (10, 10);
    assert_eq!(versions(&c.next(r.files(None)).unwrap()), (2, 10, 10));
    assert_eq!(versions(&c.load().unwrap()), (2, 10, 10));
    assert_eq!(versions(&c.next(old).unwrap()), (2, 5, 5));
}

/// Root 1 is shipped and names keys 1 (timestamp), 2 (snapshot) and 3 (targets).
fn first() -> Repo { set_now(START); Repo::new(Role::new("targets", &[("a.txt", "honest")])) }
/// Root 2 has these keys instead.
fn second(one: &Repo, timestamp: usize, snapshot: usize, targets: usize) -> Repo {
    let mut two = one.clone();
    (two.timestamp, two.snapshot, two.targets) = (Quorum::of(&[timestamp], 1), Quorum::of(&[snapshot], 1), Quorum::of(&[targets], 1));
    two.new_root(&one.root, None);
    (two.timestamp_version, two.snapshot_version, two.top.version) = (10, 10, 10);
    two
}
/// What the holder of the timestamp, snapshot and targets keys of `r` can publish without a root key.
fn forged(r: &Repo, version: u64) -> Repo {
    let mut x = r.clone();
    x.top = Role::new("targets", &[("a.txt", "forged")]);
    (x.timestamp_version, x.snapshot_version, x.top.version) = (version, version, version);
    x
}

/// Root 2 revokes the three keys, and the client has loaded it. Whoever holds the revoked keys and answers the client's requests hides root 2.
fn f4_revoked_keys() {
    let one = first();
    let two = second(&one, 30, 31, 32);
    let c = Client::new(&one);
    assert_eq!(c.get(two.files(None)), Ok((2, "honest".into())));
    let mut seen = forged(&one, 1).files(None);
    for (url, a) in two.files(None).at { if url.ends_with(".root.json") { seen.at.insert(url, a); } }
    assert_eq!(c.get(seen), Err("VerifyMetadata".into()));
    assert_eq!(c.get(two.files(None)), Ok((2, "honest".into())));
    assert_eq!(c.stored("root.json"), Some(2));
    assert_eq!(c.get(forged(&one, 1).files(None)), Ok((1, "forged".into())));
    // not after the date of the shipped root
    let c = Client::new(&one);
    assert!(c.get(two.files(None)).is_ok());
    set_now(START + 31 * DAY);
    assert_eq!(c.get(forged(&one, 1).files(None)), Err("ExpiredMetadata".into()));
}

/// Root 2 revokes the targets key only. It is of no use alone; with the timestamp and snapshot keys, which are in use still, it is.
fn f4_a_revoked_targets_key() {
    let one = first();
    let two = second(&one, 1, 2, 32);
    let c = Client::new(&one);
    assert_eq!(c.get(two.files(None)), Ok((2, "honest".into())));
    let mut alone = forged(&one, 11);
    (alone.timestamp, alone.snapshot) = (Quorum::of(&[40], 1), Quorum::of(&[41], 1));
    assert_eq!(c.get(alone.files(None)), Err("VerifyMetadata".into()));
    let mut all = forged(&two, 11);
    all.targets = Quorum::of(&[3], 1);
    let mut files = all.files(None);
    assert_eq!(c.get(files.clone()), Err("VerifyMetadata".into()));
    files.at.retain(|url, _| !url.ends_with("/2.root.json"));
    assert_eq!(c.get(files), Ok((1, "forged".into())));
}

/// No key was stolen: old files of the repository are given again, until their timestamp expires.
fn f4_old_files_without_a_key() {
    let one = first();
    let old = one.files(None);
    let mut two = second(&one, 30, 31, 3);
    two.top.targets = vec![("a.txt".into(), b"newer".to_vec())];
    let c = Client::new(&one);
    assert_eq!(c.get(two.files(None)), Ok((2, "newer".into())));
    assert_eq!(c.get(old.clone()), Ok((1, "honest".into())));
    set_now(START + 2 * DAY);
    assert_eq!(c.get(old), Err("ExpiredMetadata".into()));
}

/// `a` is trusted for a/* only and also delegates to `x`. The `x` of targets.json is then without targets, and `y`, which comes after it, answers.
fn f5_a_role_delegated_twice() {
    set_now(START);
    let x = edge("x", 12, &["*.txt"], &[("t.txt", "of x")]);
    let mut a = edge("a", 10, &["a/*"], &[]);
    let mut top = Role::new("targets", &[]).with(a.clone()).with(Edge { terminating: true, ..x.clone() }).with(edge("y", 13, &["*.txt"], &[("t.txt", "of y")]));
    let given = |top: &Role| { let c = Client::new(&Repo::new(top.clone())); let r = c.load().unwrap(); c.text(&r, "t.txt") };
    assert_eq!(given(&top), Some("of x".into()));
    a.role.below.push(x);
    top.below[0] = a;
    // `x` is terminating: the target is reported as absent
    assert_eq!(given(&top), None);
    top.below[1].terminating = false;
    assert_eq!(given(&top), Some("of y".into()));
}

/// Without consistent snapshots the file of a delegated role may have the name of a file that the client relies on: here the latest known time.
fn f6_a_reserved_name() {
    set_now(START);
    let mut r = Repo::new(Role::new("targets", &[]).with(edge("latest_known_time", 10, &["k/*"], &[])));
    r.consistent = false;
    r.roots.clear();
    r.new_root(&r.root.clone(), None);
    let c = Client::new(&r);
    assert!(c.load().is_ok());
    let v: Value = serde_json::from_slice(&std::fs::read(c.path("store/latest_known_time.json")).unwrap()).unwrap();
    assert_eq!(v["signed"]["_type"], "targets");
    set_now(START - 100 * DAY);
    assert!(c.load().is_ok());
}

/// A write that stops in the middle leaves a part of the file. The next load takes it for no file, and an older timestamp is accepted.
fn f7_a_torn_file() {
    let mut r = simple();
    let c = Client::new(&r);
    (r.timestamp_version, r.snapshot_version) = (9, 10);
    let old = r.files(None);
    r.timestamp_version = 10;
    assert!(c.next(r.files(None)).is_ok());
    c.refused(old.clone(), "OlderMetadata");
    // a disk that takes 200 octets of each file: root.json was deleted, and is written in part
    unsafe { libc::signal(libc::SIGXFSZ, libc::SIG_IGN); }
    let limit = |n| { let l = libc::rlimit { rlim_cur: n, rlim_max: libc::RLIM_INFINITY }; assert_eq!(unsafe { libc::setrlimit(libc::RLIMIT_FSIZE, &l) }, 0); };
    (r.timestamp_version, r.snapshot_version) = (11, 11);
    limit(200);
    let full = c.next(r.files(None)).map(|_| ());
    limit(libc::RLIM_INFINITY);
    assert_eq!((full, std::fs::metadata(c.path("store/root.json")).unwrap().len()), (Err("DatastoreCreate".into()), 200));
    // timestamp.json is written in the same way: half of it, as after a crash
    let b = std::fs::read(c.path("store/timestamp.json")).unwrap();
    std::fs::write(c.path("store/timestamp.json"), &b[..b.len() / 2]).unwrap();
    assert_eq!(versions(&c.next(old).unwrap()).1, 9);
}

/// The metadata of a delegated role expires after the load, and its target is still given.
fn f8_an_expired_role() {
    set_now(START);
    let mut top = Role::new("targets", &[("a.txt", "a")]).with(edge("one", 10, &["one/*"], &[("one/x", "x")]));
    top.below[0].role.days = 1;
    let mut r = Repo::new(top);
    r.timestamp_days = 5;
    let c = Client::new(&r);
    let repo = c.load().unwrap();
    set_now(START + 2 * DAY);
    assert_eq!(c.text(&repo, "one/x"), Some("x".into()));
    // the same files, loaded again
    assert_eq!(c.load().map(|_| ()), Err("ExpiredMetadata".into()));
}

/// A role that is trusted for `*.txt` gives `dir/a.txt`.
fn f9_a_wildcard_over_a_slash() {
    set_now(START);
    let c = Client::new(&Repo::new(Role::new("targets", &[]).with(edge("one", 10, &["*.txt"], &[("dir/a.txt", "of one")]))));
    assert_eq!(c.text(&c.load().unwrap(), "dir/a.txt"), Some("of one".into()));
}

/// F10 (awslabs/tough#969): with consistent snapshots, the digest stands before the whole target path instead of before the file name (TUF 5.7.3), so a
/// target in a directory is not found in a repository that is laid out as TUF says.
fn f10_a_target_in_a_directory() {
    let mut r = simple();
    r.both_places = false;
    let c = Client::new(&r);
    let repo = c.load().unwrap();
    c.server.take_asked();
    assert_eq!(c.read(&repo, "a.txt"), Ok(Some(b"the a file".to_vec())));
    assert_eq!(c.read(&repo, "dir/b.txt"), Err("Transport".into()));
    let hash = |b: &str| hex::encode(sha256(b.as_bytes()));
    assert_eq!(c.server.take_asked(), [format!("{TARGETS}{}.a.txt", hash("the a file")), format!("{TARGETS}{}.dir/b.txt", hash("the b file"))]);
    // and a target is saved under such a name
    r.both_places = true;
    c.server.serve(r.files(None));
    assert_eq!(c.save(&repo, "dir/b.txt", "out", Prefix::Digest), Ok(()));
    assert!(c.path(&format!("out/{}.dir/b.txt", hash("the b file"))).is_file());
}

/// Not a fix: upstream takes a timestamp of the version that it has already, where TUF discards it and ends the update (5.4.3.1). The port does the same.
fn k1_a_timestamp_of_the_same_version() {
    let mut r = simple();
    let c = Client::new(&r);
    assert!(c.load().is_ok());
    r.snapshot_version = 2;
    r.timestamp_days = 3;
    let repo = c.next(r.files(None)).unwrap();
    assert_eq!((c.stored("timestamp.json"), c.stored("snapshot.json")), (Some(1), Some(2)));
    assert_eq!(repo.timestamp().signed.expires.as_second(), START + 3 * DAY);
}

/// Not a fix: upstream accepts metadata of any specification version (TUF 4.3), and so does the port.
fn k2_any_specification_version() {
    let r = simple();
    let c = Client::new(&r);
    let mut f = r.files(None);
    let mut body: Value = serde_json::from_slice::<Value>(&f.at[&format!("{METADATA}timestamp.json")].bytes).unwrap()["signed"].take();
    body["spec_version"] = "9.0.0".into();
    f.put(METADATA, "timestamp.json", sign(&body, &r.timestamp.keys), None);
    assert_eq!(c.next(f).unwrap().timestamp().signed.spec_version, "9.0.0");
}

/// Not a fix: at the limit on root updates the load ends with an error, where TUF goes on with the last root (5.3.3). The port does the same.
fn k3_the_limit_on_root_updates() {
    let mut r = simple();
    let mut c = Client::new(&r);
    for _ in 0..2 { rotate(&mut r, None); }
    c.limits.max_root_updates = 2;
    // both new roots are taken and stored, and the second is the newest there is. Neither a third root nor the timestamp is asked for
    c.refused(r.files(None), "MaxUpdatesExceeded");
    assert_eq!((c.stored("root.json"), c.stored("timestamp.json")), (Some(3), None));
    assert_eq!(c.server.take_asked(), [format!("{METADATA}2.root.json"), format!("{METADATA}3.root.json")]);
    c.limits.max_root_updates = 3;
    assert_eq!(c.load().unwrap().root().signed.version.get(), 3);
}

/// Not a fix: one delegated role that cannot be had, is refused, or lists a target outside its paths ends the load. TUF ends the search that needs its file,
/// and reports that this one target cannot be found (5.6.7). The port does as upstream.
fn k4_one_bad_role() {
    let mut r = delegating();
    let c = Client::new(&r);
    for (how, why) in [(How::Missing, "Transport"), (How::WrongKeys, "VerifyMetadata")] { c.refused(r.files(Some((Which::Role(1), how))), why); }
    // targets.json itself lists a.txt: no delegated role is needed for it
    assert_eq!(c.read(&c.next(r.files(None)).unwrap(), "a.txt"), Ok(Some(b"the a file".to_vec())));
    r.top.below[0].role.targets.push(("two/z".into(), b"not its own".to_vec()));
    c.refused(r.files(None), "InvalidPath");
}

fn main() {
    let groups: [(&str, fn()); 34] = [
        ("R1 no newer root", r1_no_newer_root), ("R2 a newer root refused", r2_a_newer_root_refused), ("R3 too many roots", r3_too_many_roots), ("R4 expired metadata", r4_expired),
        ("R5 rotated keys", r5_rotated_keys), ("R6 the shipped root", r6_the_shipped_root), ("R7 the timestamp", r7_the_timestamp), ("R8 the snapshot", r8_the_snapshot),
        ("R9 the targets files", r9_the_targets_files), ("R10 a target outside its role", r10_a_target_outside_its_role), ("R11 the datastore", r11_the_datastore), ("R12 the clock", r12_the_clock),
        ("R13 reading a target", r13_reading_a_target), ("R14 a name that leaves the base", r14_a_name_that_leaves_the_base), ("R15 saving a target", r15_saving_a_target),
        ("R16 caching", r16_caching), ("R17 names", r17_names),
        ("F1 cached roots are verified", f1_cached_roots_are_verified), ("F2 a role missing from the snapshot", f2_a_role_missing_from_the_snapshot), ("F3 the last moment", f3_the_last_moment),
        ("F4 an old timestamp after a rotation", f4_an_old_timestamp_after_a_rotation), ("F4 revoked keys", f4_revoked_keys), ("F4 a revoked targets key", f4_a_revoked_targets_key),
        ("F4 old files without a key", f4_old_files_without_a_key), ("F5 a role delegated twice", f5_a_role_delegated_twice), ("F6 a reserved name", f6_a_reserved_name), ("F7 a torn file", f7_a_torn_file),
        ("F8 an expired role", f8_an_expired_role), ("F9 a wildcard over a slash", f9_a_wildcard_over_a_slash),
        ("F10 a target in a directory", f10_a_target_in_a_directory), ("K1 a timestamp of the same version", k1_a_timestamp_of_the_same_version),
        ("K2 any specification version", k2_any_specification_version), ("K3 the limit on root updates", k3_the_limit_on_root_updates), ("K4 one bad role", k4_one_bad_role),
    ];
    let only = std::env::args().nth(1).unwrap_or_default();
    let mut failed = 0;
    for (name, run) in groups {
        if !name.starts_with(&only) { continue; }
        let ok = std::panic::catch_unwind(run).is_ok();
        println!("{} {name}", if ok { "ok    " } else { "FAILED" });
        failed += usize::from(!ok);
    }
    assert_eq!(failed, 0, "groups that behave otherwise");
}
