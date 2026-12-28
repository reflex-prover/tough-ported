//! The contracts of the public functions and of the host, said a second time and written out. The claim runs the port in one
//! driver (`client.rs`); this file holds for any caller, and fails if a contract is weakened, a precondition is
//! strengthened, or the host is asked for more or less than here.
use vstd::prelude::*;
use crate::protocol::ghost_log_core::replay_from;
use crate::protocol::ghost_log_handle::GLog;
use crate::protocol::Tuf::*;
use crate::protocol::Tuf::client::*;
use crate::protocol::Tuf::dist::*;
use crate::protocol::Tuf::safety::*;
use crate::protocol::Tuf::search::{delegates_to, fresh_tree, lists, lookup, reached, reached_as, Accepted, Found};
use super::client::{answered, Done, Given, Op, Session};
use super::coupling::{acts_of, gave, went_acts, went_follows, Io};
use super::error::{Error, Result, TransportErrorKind};
use super::exec_bridge::{inputs_in, msgs, theorem_exec_tuf};
use super::given::*;
use super::schema::de::{deserialize_keys, root_from_slice, targets_from_slice};
use super::host::{Host, Way};
use super::load::ExpirationEnforcement;
use super::map::{Same, VecMap};
use super::repository::{Repository, RepositoryLoader, TargetStream};
use super::schema::{self, tree, Delegations, Key, PathHashPrefix, Root, RoleType, Signed, Snapshot, Target, TargetName, Targets, Timestamp, TimestampRole};

verus! {

// ---- the host ----

/// The datastore's files say `s`, but for the cycle under way.
pub open spec fn says(e: Env, d: Map<Name, Bytes>, s: Client) -> bool {
    &&& s.root == if d.contains_key("root.json"@) { root_of(e, d["root.json"@]) } else { None }
    &&& s.timestamp == if d.contains_key("timestamp.json"@) { (e.timestamp_in)(d["timestamp.json"@]) } else { None }
    &&& s.snapshot == if d.contains_key("snapshot.json"@) { (e.snapshot_in)(d["snapshot.json"@]) } else { None }
    &&& s.clock == if d.contains_key("latest_known_time.json"@) { (e.time_in)(d["latest_known_time.json"@]) } else { None }
}

pub open spec fn doc_of<T: View>(r: Option<Signed<T>>) -> Option<crate::protocol::Tuf::Signed<T::V>> {
    if r is Some { Some(crate::protocol::Tuf::Signed { signed: r->Some_0.signed@, sigs: r->Some_0.signatures@.map_values(|s: schema::Signature| s@) }) } else { None }
}

/// The document is the cycle's targets file, or the file of one of its delegated roles, and this is the name to keep it under.
pub open spec fn accepted(e: Env, s: Client, file: Name, d: Option<crate::protocol::Tuf::Signed<crate::protocol::Tuf::Targets>>) -> bool {
    let y = s.cycle->Some_0;
    s.cycle is Some && d is Some && {
        ||| file == "targets.json"@ && y.targets is Some && y.targets->Some_0.doc == d->Some_0
        ||| exists|a: Accepted| #[trigger] y.accepted.contains(a) && a.file.doc == d->Some_0 && {
                let r = a.by.roles[a.i].name;
                file == versioned(y, y.snapshot->Some_0.doc.signed.meta[r + ".json"@].version, (e.encode)(r) + ".json"@)
            }
    }
}

/// A failure of the transport in the words of the specification. Every kind is named: a new one has no word.
pub open spec fn word(k: TransportErrorKind) -> Trouble {
    match k {
        TransportErrorKind::FileNotFound => Trouble::NotFound,
        TransportErrorKind::UnsupportedUrlScheme => Trouble::Scheme,
        TransportErrorKind::Other => Trouble::Other,
    }
}

/// Each kind has a word of its own, so that an error with the right word is of the right kind.
pub proof fn word_tells(j: TransportErrorKind, k: TransportErrorKind)
    ensures word(j) == word(k) ==> j == k,
{
}

/// The cycle waits for the file.
pub open spec fn waits_for(y: Cycle, w: Want) -> bool { if w is Target { y.opened.contains((w->Target_0, w->Target_1)) } else { y.waiting == Some(w) } }

/// Action `n` asked for the file, and its answer is still to come: nothing was done since, or for a target, the cycle is the same.
pub open spec fn pending(a: Acts, n: int, w: Want) -> bool {
    &&& 0 <= n < a.len() && a[n].0 is Ask && a[n].0->Ask_0 == w
    &&& !(w is Target) ==> a.len() == n + 1
    &&& w is Target ==> forall|i: int| n < i < a.len() ==> !((#[trigger] a[i]).0 is Restart)
}

pub trait Platform: Sized {
    type Stream: View<V = Bytes>;
    type Digest: View<V = Bytes>;
    type Url: View<V = Place>;
    type Path: View<V = Seq<Name>>;
    type Temp: View<V = Bytes>;

    spec fn env(&self) -> Env;
    spec fn disk(&self) -> Map<Name, Bytes>;
    spec fn heard(&self) -> Seq<Msg>;
    spec fn requests(&self) -> Seq<Place>;
    spec fn written(&self) -> Seq<(Place, Option<Bytes>)>;
    spec fn request_of(stream: Self::Stream) -> int;
    spec fn under_way(stream: Self::Stream) -> bool;
    spec fn leads_to(path: Self::Path, end: Self::Path) -> bool;
    spec fn inside(path: Self::Path, base: Self::Path) -> bool;
    spec fn parent_of(path: Self::Path, dir: Self::Path) -> bool;
    spec fn joined(dir: Self::Path, name: Name, path: Self::Path) -> bool;
    spec fn named(path: Self::Path) -> bool;
    spec fn is_there(path: Self::Path) -> bool;
    spec fn no_dir(path: Self::Path) -> bool;
    spec fn lies_in(temp: Self::Temp, dir: Self::Path) -> bool;
    spec fn slashed(url: Self::Url) -> bool;
    spec fn as_joined(url: Self::Url) -> bool;

    // JSON (§4.2.1)
    fn root_from(&self, bytes: &Vec<u8>) -> (r: Option<Signed<Root>>)
        ensures doc_of(r) == (self.env().root_in)(bytes@);
    fn timestamp_from(&self, bytes: &Vec<u8>) -> (r: Option<Signed<TimestampRole>>)
        ensures doc_of(r) == (self.env().timestamp_in)(bytes@);
    fn snapshot_from(&self, bytes: &Vec<u8>) -> (r: Option<Signed<Snapshot>>)
        ensures doc_of(r) == (self.env().snapshot_in)(bytes@);
    fn targets_from(&self, bytes: &Vec<u8>) -> (r: Option<Signed<Targets>>)
        ensures doc_of(r) == (self.env().targets_in)(bytes@), r matches Some(t) ==> (t.signed.delegations matches Some(d) ==> forall|i: int| 0 <= i < d.roles@.len() ==> (#[trigger] d.roles@[i]).targets is None);
    fn time_from(&self, bytes: &Vec<u8>) -> (r: Option<Timestamp>)
        ensures match r { Some(t) => (self.env().time_in)(bytes@) == Some(t as int), None => (self.env().time_in)(bytes@) is None };
    fn root_to(&self, doc: &Signed<Root>) -> (r: Option<Vec<u8>>)
        ensures if r is Some { (self.env().root_in)(r->Some_0@) == Some(doc@) } else { self.env().fails.contains(Call::Serialize) };
    fn timestamp_to(&self, doc: &Signed<TimestampRole>) -> (r: Option<Vec<u8>>)
        ensures if r is Some { (self.env().timestamp_in)(r->Some_0@) == Some(doc@) } else { self.env().fails.contains(Call::Serialize) };
    fn snapshot_to(&self, doc: &Signed<Snapshot>) -> (r: Option<Vec<u8>>)
        ensures if r is Some { (self.env().snapshot_in)(r->Some_0@) == Some(doc@) } else { self.env().fails.contains(Call::Serialize) };
    fn targets_to(&self, doc: &Signed<Targets>) -> (r: Option<Vec<u8>>)
        ensures if r is Some { (self.env().targets_in)(r->Some_0@) == Some(doc@) } else { self.env().fails.contains(Call::Serialize) };
    fn time_to(&self, time: Timestamp) -> (r: Option<Vec<u8>>)
        ensures if r is Some { (self.env().time_in)(r->Some_0@) == Some(time as int) } else { self.env().fails.contains(Call::Serialize) };
    fn canonical_root(&self, doc: &Root) -> (r: Option<Vec<u8>>)
        ensures if r is Some { r->Some_0@ == (self.env().canonical)(Body::Root(doc@)) } else { self.env().fails.contains(Call::Canonical(Body::Root(doc@))) };
    fn canonical_timestamp(&self, doc: &TimestampRole) -> (r: Option<Vec<u8>>)
        ensures if r is Some { r->Some_0@ == (self.env().canonical)(Body::Timestamp(doc@)) } else { self.env().fails.contains(Call::Canonical(Body::Timestamp(doc@))) };
    fn canonical_snapshot(&self, doc: &Snapshot) -> (r: Option<Vec<u8>>)
        ensures if r is Some { r->Some_0@ == (self.env().canonical)(Body::Snapshot(doc@)) } else { self.env().fails.contains(Call::Canonical(Body::Snapshot(doc@))) };
    fn canonical_targets(&self, doc: &Targets) -> (r: Option<Vec<u8>>)
        ensures if r is Some { r->Some_0@ == (self.env().canonical)(Body::Targets(doc@)) } else { self.env().fails.contains(Call::Canonical(Body::Targets(doc@))) };

    // cryptography
    fn verify(&self, key: &Key, data: &Vec<u8>, sig: &Vec<u8>) -> (r: bool)
        ensures r == (self.env().verifies)(key@, data@, sig@);
    fn digest_new(&self) -> (r: Self::Digest)
        ensures r@ == Seq::<u8>::empty();
    fn digest_update(&self, d: &mut Self::Digest, bytes: &Vec<u8>)
        ensures d@ == old(d)@ + bytes@;
    fn digest_finish(&self, d: &Self::Digest) -> (r: Vec<u8>)
        ensures r@ == (self.env().sha256)(d@);
    fn hex(&self, bytes: &Vec<u8>) -> (r: String)
        ensures r@ == (self.env().hex)(bytes@);

    // names
    fn glob_match(&self, pattern: &str, literal_separator: bool, path: &str) -> (r: bool)
        ensures literal_separator ==> r == (self.env().glob)(pattern@, path@);
    fn path_digest(&self, path: &str) -> (r: String)
        ensures r@ == (self.env().path_digest)(path@);
    fn encode_filename(&self, name: &str) -> (r: String)
        ensures r@ == (self.env().encode)(name@);
    fn normalize(&self, name: &str) -> (r: String)
        ensures r@ == (self.env().normal)(name@);

    // the clock
    fn now(&mut self) -> (r: Timestamp)
        ensures self.env() == old(self).env(), self.disk() == old(self).disk(), self.requests() == old(self).requests(), self.written() == old(self).written(), self.heard() == old(self).heard().push(Msg::Now(r as int));

    // the datastore
    fn read(&mut self, file: &str) -> (r: core::result::Result<Option<Vec<u8>>, ()>)
        ensures
            self.env() == old(self).env(), self.disk() == old(self).disk(), self.heard() == old(self).heard(), self.requests() == old(self).requests(), self.written() == old(self).written(),
            r matches Ok(Some(b)) ==> self.disk().contains_key(file@) && self.disk()[file@] == b@,
            r matches Ok(None) ==> !self.disk().contains_key(file@),
            r is Err ==> self.env().fails.contains(Call::Read);
    fn replace(&mut self, file: &str, bytes: Vec<u8>, Tracked(log): Tracked<&GLog<P>>) -> (r: core::result::Result<(), ()>)
        requires
            says(old(self).env(), old(self).disk().insert(file@, bytes@), if log.perm() is Some { log.perm()->Some_0.post } else { replay_from::<P>(log.start(), log@) }),
            // Everything else that is kept is a targets file that was accepted in this cycle.
            file@ == "root.json"@ || file@ == "timestamp.json"@ || file@ == "snapshot.json"@ || file@ == "latest_known_time.json"@
                || accepted(old(self).env(), replay_from::<P>(log.start(), log@), file@, targets_of(old(self).env(), bytes@)),
        ensures
            self.env() == old(self).env(),
            self.heard() == old(self).heard(), self.requests() == old(self).requests(), self.written() == old(self).written(),
            if r is Ok { self.disk() == old(self).disk().insert(file@, bytes@) } else { self.env().fails.contains(Call::Write) },
            self.disk() == old(self).disk() || self.disk() == old(self).disk().insert(file@, bytes@);
    fn remove(&mut self, file: &str, Tracked(log): Tracked<&GLog<P>>) -> (r: core::result::Result<(), ()>)
        requires says(old(self).env(), old(self).disk().remove(file@), if log.perm() is Some { log.perm()->Some_0.post } else { replay_from::<P>(log.start(), log@) }),
        ensures
            self.env() == old(self).env(),
            self.heard() == old(self).heard(), self.requests() == old(self).requests(), self.written() == old(self).written(),
            if r is Ok { self.disk() == old(self).disk().remove(file@) } else { self.env().fails.contains(Call::Delete) },
            self.disk() == old(self).disk() || self.disk() == old(self).disk().remove(file@);

    // the transport
    fn url_join(&self, base: &Self::Url, path: &str) -> (r: Option<Self::Url>)
        requires Self::slashed(*base),
        ensures if r is Some { r->Some_0@ == base@.push(path@) && Self::as_joined(r->Some_0) } else { self.env().fails.contains(Call::Join(base@.push(path@))) };
    fn url_ends_with_slash(&self, url: &Self::Url) -> (r: bool)
        ensures r <==> Self::slashed(*url);
    fn url_push_slash(&self, url: &Self::Url) -> (r: Option<Self::Url>)
        requires !Self::slashed(*url),
        ensures if r is Some { r->Some_0@ == url@ && Self::slashed(r->Some_0) } else { self.env().fails.contains(Call::Slash(url@)) };
    fn url_starts_with(&self, url: &Self::Url, base: &Self::Url) -> (r: bool)
        ensures r <==> (self.env().below)(url@, base@);
    fn url_clone(&self, url: &Self::Url) -> (r: Self::Url)
        ensures r@ == url@, Self::slashed(r) <==> Self::slashed(*url), Self::as_joined(r) <==> Self::as_joined(*url);
    fn fetch(&mut self, url: &Self::Url, Tracked(log): Tracked<&GLog<P>>) -> (r: core::result::Result<Self::Stream, TransportErrorKind>)
        requires log.perm() is Some, log.perm()->Some_0.label is Ask, log.perm()->Some_0.label->Ask_1 == url@, Self::as_joined(*url),
        ensures
            self.env() == old(self).env(), self.disk() == old(self).disk(), self.requests() == old(self).requests().push(url@), self.written() == old(self).written(),
            r matches Ok(s) ==> s@ == Seq::<u8>::empty() && self.heard() == old(self).heard(),
            // It is the answer to the request that the log has open.
            r matches Ok(s) ==> Self::under_way(s) && Self::request_of(s) == acts_of(log.start(), log@).len(),
            r matches Err(k) ==> self.heard() == old(self).heard().push(Msg::Failed(false, word(k)));
    fn next(&mut self, stream: &mut Self::Stream, Ghost(want): Ghost<Want>, Tracked(log): Tracked<&GLog<P>>) -> (r: Option<core::result::Result<Vec<u8>, TransportErrorKind>>)
        requires
            log.perm() is None,
            replay_from::<P>(log.start(), log@).cycle matches Some(y) && old(stream)@.len() <= limit(y, want) && waits_for(y, want),
            Self::under_way(*old(stream)), pending(acts_of(log.start(), log@), Self::request_of(*old(stream)), want),
        ensures
            self.env() == old(self).env(), self.disk() == old(self).disk(), self.requests() == old(self).requests(), self.written() == old(self).written(),
            Self::request_of(*stream) == Self::request_of(*old(stream)), r is Some && r->Some_0 is Ok ==> Self::under_way(*stream),
            r matches Some(Ok(b)) ==> stream@ == old(stream)@ + b@ && b@.len() > 0 && self.heard() == old(self).heard(),
            r matches Some(Err(k)) ==> self.heard() == old(self).heard().push(Msg::Failed(true, word(k))),
            r is None ==> stream@ == old(stream)@ && self.heard() == old(self).heard().push(Msg::Data(old(stream)@));
    fn stop(&mut self, stream: &mut Self::Stream, Ghost(want): Ghost<Want>, Tracked(log): Tracked<&GLog<P>>)
        requires
            log.perm() is None, replay_from::<P>(log.start(), log@).cycle matches Some(y) && waits_for(y, want),
            Self::under_way(*old(stream)), pending(acts_of(log.start(), log@), Self::request_of(*old(stream)), want),
        ensures self.env() == old(self).env(), self.disk() == old(self).disk(), self.requests() == old(self).requests(), self.written() == old(self).written(), stream@ == old(stream)@, self.heard() == old(self).heard().push(Msg::Part(old(stream)@));

    // the caller's directories
    fn canonicalize(&mut self, path: &Self::Path) -> (r: core::result::Result<Self::Path, ()>)
        ensures
            self.env() == old(self).env(), self.disk() == old(self).disk(), self.heard() == old(self).heard(), self.requests() == old(self).requests(), self.written() == old(self).written(),
            r is Ok ==> r->Ok_0@ == path@ && Self::leads_to(*path, r->Ok_0), r is Ok && Self::is_there(*path) ==> Self::is_there(r->Ok_0), r is Ok && Self::named(*path) ==> Self::named(r->Ok_0),
            r is Err && Self::is_there(*path) ==> self.env().fails.contains(Call::Canonicalize), r is Err && !Self::is_there(*path) ==> self.env().fails.contains(Call::Outdir);
    fn is_dir(&mut self, path: &Self::Path) -> (r: bool)
        ensures self.env() == old(self).env(), self.disk() == old(self).disk(), self.heard() == old(self).heard(), self.requests() == old(self).requests(), self.written() == old(self).written(), if r { Self::is_there(*path) } else { Self::no_dir(*path) };
    fn create_dir_all(&mut self, path: &Self::Path, Ghost(base): Ghost<Self::Path>) -> (r: core::result::Result<(), ()>)
        requires Self::named(base) && (Self::inside(*path, base) || *path == base),
        ensures self.env() == old(self).env(), self.disk() == old(self).disk(), self.heard() == old(self).heard(), self.requests() == old(self).requests(), self.written() == old(self).written(), r is Ok ==> Self::is_there(*path), r is Ok || self.env().fails.contains(Call::CreateDir);
    fn path_join(&self, path: &Self::Path, name: &str) -> (r: Self::Path)
        ensures r@ == path@.push(name@) && Self::joined(*path, name@, r);
    fn path_parent(&self, path: &Self::Path) -> (r: Option<Self::Path>)
        ensures r is Some ==> Self::parent_of(*path, r->Some_0), r is None ==> forall|d: Self::Path| !#[trigger] Self::parent_of(*path, d);
    fn path_starts_with(&self, path: &Self::Path, base: &Self::Path) -> (r: bool)
        ensures r <==> Self::inside(*path, *base);
    fn temp_in(&mut self, dir: &Self::Path, Ghost(base): Ghost<Self::Path>) -> (r: core::result::Result<Self::Temp, ()>)
        requires Self::is_there(*dir) && Self::named(base) && Self::inside(*dir, base),
        ensures self.env() == old(self).env(), self.disk() == old(self).disk(), self.heard() == old(self).heard(), self.requests() == old(self).requests(), self.written() == old(self).written(),
            if r is Ok { r->Ok_0@ == Seq::<u8>::empty() && Self::lies_in(r->Ok_0, *dir) } else { self.env().fails.contains(Call::Temp) };
    fn temp_write(&mut self, temp: &mut Self::Temp, bytes: &Vec<u8>) -> (r: core::result::Result<(), ()>)
        ensures self.env() == old(self).env(), self.disk() == old(self).disk(), self.heard() == old(self).heard(), self.requests() == old(self).requests(), self.written() == old(self).written(),
            forall|d: Self::Path| Self::lies_in(*old(temp), d) ==> #[trigger] Self::lies_in(*temp, d),
            r is Ok ==> temp@ == old(temp)@ + bytes@, r is Err ==> self.env().fails.contains(Call::WriteTemp);
    fn persist(&mut self, temp: Self::Temp, path: &Self::Path, Ghost(way): Ghost<Way<Self::Path>>, Tracked(log): Tracked<&GLog<P>>)
        -> (r: core::result::Result<(), ()>)
        requires
            log.perm() matches Some(p) && p.sends.len() == 1 && p.sends[0] is Saved && path@ == way.out@.push(p.sends[0]->Saved_2)
                && p.sends[0]->Saved_1 == way.out@ && p.sends[0]->Saved_3 == temp@,
            Self::joined(way.out, path@.last(), *path), Self::parent_of(*path, way.parent), Self::leads_to(way.parent, way.real), Self::leads_to(way.out, way.real_out), Self::inside(way.real, way.real_out),
            Self::is_there(way.real_out), Self::named(way.out), Self::lies_in(temp, way.real),
        ensures self.env() == old(self).env(), self.disk() == old(self).disk(), self.heard() == old(self).heard(), self.requests() == old(self).requests(),
            // The file is there, or nothing has changed.
            r is Ok ==> self.written() == old(self).written().push((path@, Some(temp@))), r is Err ==> self.written() == old(self).written(), r is Ok || self.env().fails.contains(Call::Persist);
    fn write_file(&mut self, path: &Self::Path, bytes: &Vec<u8>, Ghost(dir): Ghost<Self::Path>, Tracked(log): Tracked<&GLog<P>>) -> (r: core::result::Result<(), ()>)
        requires
            Self::is_there(dir), Self::named(dir), path@ == dir@.push(path@.last()), Self::joined(dir, path@.last(), *path),
            log.perm() matches Some(p) && p.sends.len() == 1 && p.sends[0] is Copy && path@ == p.sends[0]->Copy_1.push(p.sends[0]->Copy_2)
                && p.sends[0]->Copy_3 == bytes@,
        ensures self.env() == old(self).env(), self.disk() == old(self).disk(), self.heard() == old(self).heard(), self.requests() == old(self).requests(),
            // The file is there, or a part of it may be.
            r is Ok ==> self.written() == old(self).written().push((path@, Some(bytes@))), r is Err ==> self.written() == old(self).written().push((path@, None)), r is Ok || self.env().fails.contains(Call::WriteFile);
}

/// Any host that keeps this will do: the port asks no more.
struct AsHost<Q>(Q);

impl<Q: Platform> Host for AsHost<Q> {
    type Stream = Q::Stream;
    type Digest = Q::Digest;
    type Url = Q::Url;
    type Path = Q::Path;
    type Temp = Q::Temp;

    closed spec fn env(&self) -> Env { self.0.env() }
    closed spec fn disk(&self) -> Map<Name, Bytes> { self.0.disk() }
    closed spec fn heard(&self) -> Seq<Msg> { self.0.heard() }
    closed spec fn requests(&self) -> Seq<Place> { self.0.requests() }
    closed spec fn written(&self) -> Seq<Put> { self.0.written() }
    closed spec fn request_of(stream: Self::Stream) -> int { Q::request_of(stream) }
    closed spec fn under_way(stream: Self::Stream) -> bool { Q::under_way(stream) }
    closed spec fn leads_to(path: Self::Path, end: Self::Path) -> bool { Q::leads_to(path, end) }
    closed spec fn inside(path: Self::Path, base: Self::Path) -> bool { Q::inside(path, base) }
    closed spec fn parent_of(path: Self::Path, dir: Self::Path) -> bool { Q::parent_of(path, dir) }
    closed spec fn named(path: Self::Path) -> bool { Q::named(path) }
    closed spec fn is_there(path: Self::Path) -> bool { Q::is_there(path) }
    closed spec fn no_dir(path: Self::Path) -> bool { Q::no_dir(path) }
    closed spec fn joined(dir: Self::Path, name: Name, path: Self::Path) -> bool { Q::joined(dir, name, path) }
    closed spec fn lies_in(temp: Self::Temp, dir: Self::Path) -> bool { Q::lies_in(temp, dir) }
    closed spec fn slashed(url: Self::Url) -> bool { Q::slashed(url) }
    closed spec fn as_joined(url: Self::Url) -> bool { Q::as_joined(url) }

    fn root_from(&self, bytes: &Vec<u8>) -> (r: Option<Signed<Root>>) { self.0.root_from(bytes) }
    fn timestamp_from(&self, bytes: &Vec<u8>) -> (r: Option<Signed<TimestampRole>>) { self.0.timestamp_from(bytes) }
    fn snapshot_from(&self, bytes: &Vec<u8>) -> (r: Option<Signed<Snapshot>>) { self.0.snapshot_from(bytes) }
    fn targets_from(&self, bytes: &Vec<u8>) -> (r: Option<Signed<Targets>>) { self.0.targets_from(bytes) }
    fn time_from(&self, bytes: &Vec<u8>) -> (r: Option<Timestamp>) { self.0.time_from(bytes) }
    fn root_to(&self, doc: &Signed<Root>) -> (r: Option<Vec<u8>>) { self.0.root_to(doc) }
    fn timestamp_to(&self, doc: &Signed<TimestampRole>) -> (r: Option<Vec<u8>>) { self.0.timestamp_to(doc) }
    fn snapshot_to(&self, doc: &Signed<Snapshot>) -> (r: Option<Vec<u8>>) { self.0.snapshot_to(doc) }
    fn targets_to(&self, doc: &Signed<Targets>) -> (r: Option<Vec<u8>>) { self.0.targets_to(doc) }
    fn time_to(&self, time: Timestamp) -> (r: Option<Vec<u8>>) { self.0.time_to(time) }
    fn canonical_root(&self, doc: &Root) -> (r: Option<Vec<u8>>) { self.0.canonical_root(doc) }
    fn canonical_timestamp(&self, doc: &TimestampRole) -> (r: Option<Vec<u8>>) { self.0.canonical_timestamp(doc) }
    fn canonical_snapshot(&self, doc: &Snapshot) -> (r: Option<Vec<u8>>) { self.0.canonical_snapshot(doc) }
    fn canonical_targets(&self, doc: &Targets) -> (r: Option<Vec<u8>>) { self.0.canonical_targets(doc) }
    fn verify(&self, key: &Key, data: &Vec<u8>, sig: &Vec<u8>) -> (r: bool) { self.0.verify(key, data, sig) }
    fn digest_new(&self) -> (r: Self::Digest) { self.0.digest_new() }
    fn digest_update(&self, d: &mut Self::Digest, bytes: &Vec<u8>) { self.0.digest_update(d, bytes) }
    fn digest_finish(&self, d: &Self::Digest) -> (r: Vec<u8>) { self.0.digest_finish(d) }
    fn hex(&self, bytes: &Vec<u8>) -> (r: String) { self.0.hex(bytes) }
    fn glob_match(&self, pattern: &str, literal_separator: bool, path: &str) -> (r: bool) { self.0.glob_match(pattern, literal_separator, path) }
    fn path_digest(&self, path: &str) -> (r: String) { self.0.path_digest(path) }
    fn encode_filename(&self, name: &str) -> (r: String) { self.0.encode_filename(name) }
    fn normalize(&self, name: &str) -> (r: String) { self.0.normalize(name) }
    fn now(&mut self) -> (r: Timestamp) { self.0.now() }
    fn read(&mut self, file: &str) -> (r: core::result::Result<Option<Vec<u8>>, ()>) { self.0.read(file) }
    fn replace(&mut self, file: &str, bytes: Vec<u8>, Tracked(log): Tracked<&GLog<P>>) -> (r: core::result::Result<(), ()>) { self.0.replace(file, bytes, Tracked(log)) }
    fn remove(&mut self, file: &str, Tracked(log): Tracked<&GLog<P>>) -> (r: core::result::Result<(), ()>) { self.0.remove(file, Tracked(log)) }
    fn url_join(&self, base: &Self::Url, path: &str) -> (r: Option<Self::Url>) { self.0.url_join(base, path) }
    fn url_ends_with_slash(&self, url: &Self::Url) -> (r: bool) { self.0.url_ends_with_slash(url) }
    fn url_push_slash(&self, url: &Self::Url) -> (r: Option<Self::Url>) { self.0.url_push_slash(url) }
    fn url_starts_with(&self, url: &Self::Url, base: &Self::Url) -> (r: bool) { self.0.url_starts_with(url, base) }
    fn url_clone(&self, url: &Self::Url) -> (r: Self::Url) { self.0.url_clone(url) }
    fn fetch(&mut self, url: &Self::Url, Tracked(log): Tracked<&GLog<P>>) -> (r: core::result::Result<Self::Stream, TransportErrorKind>) { self.0.fetch(url, Tracked(log)) }
    fn next(&mut self, stream: &mut Self::Stream, Ghost(want): Ghost<Want>, Tracked(log): Tracked<&GLog<P>>) -> (r: Option<core::result::Result<Vec<u8>, TransportErrorKind>>) { self.0.next(stream, Ghost(want), Tracked(log)) }
    fn stop(&mut self, stream: &mut Self::Stream, Ghost(want): Ghost<Want>, Tracked(log): Tracked<&GLog<P>>) { self.0.stop(stream, Ghost(want), Tracked(log)) }
    fn canonicalize(&mut self, path: &Self::Path) -> (r: core::result::Result<Self::Path, ()>) { self.0.canonicalize(path) }
    fn is_dir(&mut self, path: &Self::Path) -> (r: bool) { self.0.is_dir(path) }
    fn create_dir_all(&mut self, path: &Self::Path, Ghost(base): Ghost<Self::Path>) -> (r: core::result::Result<(), ()>) { self.0.create_dir_all(path, Ghost(base)) }
    fn path_join(&self, path: &Self::Path, name: &str) -> (r: Self::Path) { self.0.path_join(path, name) }
    fn path_parent(&self, path: &Self::Path) -> (r: Option<Self::Path>) { self.0.path_parent(path) }
    fn path_starts_with(&self, path: &Self::Path, base: &Self::Path) -> (r: bool) { self.0.path_starts_with(path, base) }
    fn temp_in(&mut self, dir: &Self::Path, Ghost(base): Ghost<Self::Path>) -> (r: core::result::Result<Self::Temp, ()>) { self.0.temp_in(dir, Ghost(base)) }
    fn temp_write(&mut self, temp: &mut Self::Temp, bytes: &Vec<u8>) -> (r: core::result::Result<(), ()>) { self.0.temp_write(temp, bytes) }
    fn persist(&mut self, temp: Self::Temp, path: &Self::Path, Ghost(way): Ghost<Way<Self::Path>>, Tracked(log): Tracked<&GLog<P>>) -> (r: core::result::Result<(), ()>) { self.0.persist(temp, path, Ghost(way), Tracked(log)) }
    fn write_file(&mut self, path: &Self::Path, bytes: &Vec<u8>, Ghost(dir): Ghost<Self::Path>, Tracked(log): Tracked<&GLog<P>>) -> (r: core::result::Result<(), ()>) { self.0.write_file(path, bytes, Ghost(dir), Tracked(log)) }
}

/// And it asks no less.
struct AsPlatform<H>(H);

impl<H: Host> Platform for AsPlatform<H> {
    type Stream = H::Stream;
    type Digest = H::Digest;
    type Url = H::Url;
    type Path = H::Path;
    type Temp = H::Temp;

    closed spec fn env(&self) -> Env { self.0.env() }
    closed spec fn disk(&self) -> Map<Name, Bytes> { self.0.disk() }
    closed spec fn heard(&self) -> Seq<Msg> { self.0.heard() }
    closed spec fn requests(&self) -> Seq<Place> { self.0.requests() }
    closed spec fn written(&self) -> Seq<Put> { self.0.written() }
    closed spec fn request_of(stream: Self::Stream) -> int { H::request_of(stream) }
    closed spec fn under_way(stream: Self::Stream) -> bool { H::under_way(stream) }
    closed spec fn leads_to(path: Self::Path, end: Self::Path) -> bool { H::leads_to(path, end) }
    closed spec fn inside(path: Self::Path, base: Self::Path) -> bool { H::inside(path, base) }
    closed spec fn parent_of(path: Self::Path, dir: Self::Path) -> bool { H::parent_of(path, dir) }
    closed spec fn named(path: Self::Path) -> bool { H::named(path) }
    closed spec fn is_there(path: Self::Path) -> bool { H::is_there(path) }
    closed spec fn no_dir(path: Self::Path) -> bool { H::no_dir(path) }
    closed spec fn joined(dir: Self::Path, name: Name, path: Self::Path) -> bool { H::joined(dir, name, path) }
    closed spec fn lies_in(temp: Self::Temp, dir: Self::Path) -> bool { H::lies_in(temp, dir) }
    closed spec fn slashed(url: Self::Url) -> bool { H::slashed(url) }
    closed spec fn as_joined(url: Self::Url) -> bool { H::as_joined(url) }

    fn root_from(&self, bytes: &Vec<u8>) -> (r: Option<Signed<Root>>) { self.0.root_from(bytes) }
    fn timestamp_from(&self, bytes: &Vec<u8>) -> (r: Option<Signed<TimestampRole>>) { self.0.timestamp_from(bytes) }
    fn snapshot_from(&self, bytes: &Vec<u8>) -> (r: Option<Signed<Snapshot>>) { self.0.snapshot_from(bytes) }
    fn targets_from(&self, bytes: &Vec<u8>) -> (r: Option<Signed<Targets>>) { self.0.targets_from(bytes) }
    fn time_from(&self, bytes: &Vec<u8>) -> (r: Option<Timestamp>) { self.0.time_from(bytes) }
    fn root_to(&self, doc: &Signed<Root>) -> (r: Option<Vec<u8>>) { self.0.root_to(doc) }
    fn timestamp_to(&self, doc: &Signed<TimestampRole>) -> (r: Option<Vec<u8>>) { self.0.timestamp_to(doc) }
    fn snapshot_to(&self, doc: &Signed<Snapshot>) -> (r: Option<Vec<u8>>) { self.0.snapshot_to(doc) }
    fn targets_to(&self, doc: &Signed<Targets>) -> (r: Option<Vec<u8>>) { self.0.targets_to(doc) }
    fn time_to(&self, time: Timestamp) -> (r: Option<Vec<u8>>) { self.0.time_to(time) }
    fn canonical_root(&self, doc: &Root) -> (r: Option<Vec<u8>>) { self.0.canonical_root(doc) }
    fn canonical_timestamp(&self, doc: &TimestampRole) -> (r: Option<Vec<u8>>) { self.0.canonical_timestamp(doc) }
    fn canonical_snapshot(&self, doc: &Snapshot) -> (r: Option<Vec<u8>>) { self.0.canonical_snapshot(doc) }
    fn canonical_targets(&self, doc: &Targets) -> (r: Option<Vec<u8>>) { self.0.canonical_targets(doc) }
    fn verify(&self, key: &Key, data: &Vec<u8>, sig: &Vec<u8>) -> (r: bool) { self.0.verify(key, data, sig) }
    fn digest_new(&self) -> (r: Self::Digest) { self.0.digest_new() }
    fn digest_update(&self, d: &mut Self::Digest, bytes: &Vec<u8>) { self.0.digest_update(d, bytes) }
    fn digest_finish(&self, d: &Self::Digest) -> (r: Vec<u8>) { self.0.digest_finish(d) }
    fn hex(&self, bytes: &Vec<u8>) -> (r: String) { self.0.hex(bytes) }
    fn glob_match(&self, pattern: &str, literal_separator: bool, path: &str) -> (r: bool) { self.0.glob_match(pattern, literal_separator, path) }
    fn path_digest(&self, path: &str) -> (r: String) { self.0.path_digest(path) }
    fn encode_filename(&self, name: &str) -> (r: String) { self.0.encode_filename(name) }
    fn normalize(&self, name: &str) -> (r: String) { self.0.normalize(name) }
    fn now(&mut self) -> (r: Timestamp) { self.0.now() }
    fn read(&mut self, file: &str) -> (r: core::result::Result<Option<Vec<u8>>, ()>) { self.0.read(file) }
    fn replace(&mut self, file: &str, bytes: Vec<u8>, Tracked(log): Tracked<&GLog<P>>) -> (r: core::result::Result<(), ()>) { self.0.replace(file, bytes, Tracked(log)) }
    fn remove(&mut self, file: &str, Tracked(log): Tracked<&GLog<P>>) -> (r: core::result::Result<(), ()>) { self.0.remove(file, Tracked(log)) }
    fn url_join(&self, base: &Self::Url, path: &str) -> (r: Option<Self::Url>) { self.0.url_join(base, path) }
    fn url_ends_with_slash(&self, url: &Self::Url) -> (r: bool) { self.0.url_ends_with_slash(url) }
    fn url_push_slash(&self, url: &Self::Url) -> (r: Option<Self::Url>) { self.0.url_push_slash(url) }
    fn url_starts_with(&self, url: &Self::Url, base: &Self::Url) -> (r: bool) { self.0.url_starts_with(url, base) }
    fn url_clone(&self, url: &Self::Url) -> (r: Self::Url) { self.0.url_clone(url) }
    fn fetch(&mut self, url: &Self::Url, Tracked(log): Tracked<&GLog<P>>) -> (r: core::result::Result<Self::Stream, TransportErrorKind>) { self.0.fetch(url, Tracked(log)) }
    fn next(&mut self, stream: &mut Self::Stream, Ghost(want): Ghost<Want>, Tracked(log): Tracked<&GLog<P>>) -> (r: Option<core::result::Result<Vec<u8>, TransportErrorKind>>) { self.0.next(stream, Ghost(want), Tracked(log)) }
    fn stop(&mut self, stream: &mut Self::Stream, Ghost(want): Ghost<Want>, Tracked(log): Tracked<&GLog<P>>) { self.0.stop(stream, Ghost(want), Tracked(log)) }
    fn canonicalize(&mut self, path: &Self::Path) -> (r: core::result::Result<Self::Path, ()>) { self.0.canonicalize(path) }
    fn is_dir(&mut self, path: &Self::Path) -> (r: bool) { self.0.is_dir(path) }
    fn create_dir_all(&mut self, path: &Self::Path, Ghost(base): Ghost<Self::Path>) -> (r: core::result::Result<(), ()>) { self.0.create_dir_all(path, Ghost(base)) }
    fn path_join(&self, path: &Self::Path, name: &str) -> (r: Self::Path) { self.0.path_join(path, name) }
    fn path_parent(&self, path: &Self::Path) -> (r: Option<Self::Path>) { self.0.path_parent(path) }
    fn path_starts_with(&self, path: &Self::Path, base: &Self::Path) -> (r: bool) { self.0.path_starts_with(path, base) }
    fn temp_in(&mut self, dir: &Self::Path, Ghost(base): Ghost<Self::Path>) -> (r: core::result::Result<Self::Temp, ()>) { self.0.temp_in(dir, Ghost(base)) }
    fn temp_write(&mut self, temp: &mut Self::Temp, bytes: &Vec<u8>) -> (r: core::result::Result<(), ()>) { self.0.temp_write(temp, bytes) }
    fn persist(&mut self, temp: Self::Temp, path: &Self::Path, Ghost(way): Ghost<Way<Self::Path>>, Tracked(log): Tracked<&GLog<P>>) -> (r: core::result::Result<(), ()>) { self.0.persist(temp, path, Ghost(way), Tracked(log)) }
    fn write_file(&mut self, path: &Self::Path, bytes: &Vec<u8>, Ghost(dir): Ghost<Self::Path>, Tracked(log): Tracked<&GLog<P>>) -> (r: core::result::Result<(), ()>) { self.0.write_file(path, bytes, Ghost(dir), Tracked(log)) }
}

/// The simplest host: the datastore, the clock and the caller's directories work, what it downloads is `served`, and it
/// reads no JSON and verifies nothing. It shows that the contract can be kept.
struct Small { disk: super::map::VecMap<String, Vec<u8>>, time: i128, heard: Ghost<Seq<Msg>>, asked: Ghost<Seq<Place>>, put: Ghost<Seq<Put>>, served: Vec<Vec<u8>>, at: usize }

struct Octets(Vec<u8>);

impl View for Octets { type V = Bytes; closed spec fn view(&self) -> Bytes { self.0@ } }

struct Names(Vec<String>);

impl View for Names { type V = Seq<Name>; closed spec fn view(&self) -> Seq<Name> { self.0@.map_values(|n: String| n@) } }

impl Names {
    fn again(&self) -> (r: Self)
        ensures r@ == self@,
    {
        let mut v: Vec<String> = Vec::new();
        let mut i = 0;
        while i < self.0.len()
            invariant 0 <= i <= self.0@.len(), v@.len() == i, forall|j: int| 0 <= j < i ==> (#[trigger] v@[j])@ == self.0@[j]@,
            decreases self.0@.len() - i,
        {
            v.push(super::load::to_owned(self.0[i].as_str()));
            i += 1;
        }
        let r = Names(v);
        proof { assert(r@ =~= self@); }
        r
    }

    fn with(&self, name: &str) -> (r: Self)
        ensures r@ == self@.push(name@),
    {
        let mut r = self.again();
        r.0.push(super::load::to_owned(name));
        proof { assert(r@ =~= self@.push(name@)); }
        r
    }

    fn starts_with(&self, base: &Self) -> (r: bool)
        ensures r == base@.is_prefix_of(self@),
    {
        if self.0.len() < base.0.len() { return false; }
        let mut i = 0;
        while i < base.0.len()
            invariant 0 <= i <= base.0@.len() <= self.0@.len(), forall|j: int| 0 <= j < i ==> #[trigger] base@[j] == self@[j],
            decreases base.0@.len() - i,
        {
            if self.0[i] != base.0[i] { proof { assert(base@[i as int] != self@.subrange(0, base@.len() as int)[i as int]); } return false; }
            i += 1;
        }
        proof { assert(base@ =~= self@.subrange(0, base@.len() as int)); }
        true
    }
}

fn octets(b: &Vec<u8>) -> (r: Vec<u8>)
    ensures r@ == b@,
{
    let mut v: Vec<u8> = Vec::new();
    super::io::append(&mut v, b);
    proof { assert(v@ =~= b@); }
    v
}

spec fn nothing_known() -> Env {
    Env {
        root_in: |b: Bytes| None, timestamp_in: |b: Bytes| None, snapshot_in: |b: Bytes| None, targets_in: |b: Bytes| None, time_in: |b: Bytes| None,
        canonical: |b: Body| seq![], verifies: |k: crate::protocol::Tuf::Key, d: Bytes, s: Bytes| false, sha256: |b: Bytes| seq![], hex: |b: Bytes| ""@,
        glob: |p: Name, n: Name| false, path_digest: |n: Name| ""@, encode: |n: Name| n, normal: |n: Name| n,
        below: |a: Place, b: Place| b.is_prefix_of(a), fails: set![Call::Serialize],
    }
}

fn nil() -> (r: String)
    ensures r@ == ""@,
{
    super::load::to_owned("")
}

/// A download: what came, what is still to come, the action that asked for it, and whether it has ended.
struct Flow { got: Vec<u8>, left: Vec<u8>, by: Ghost<int>, on: Ghost<bool> }

impl View for Flow { type V = Bytes; closed spec fn view(&self) -> Bytes { self.got@ } }

impl Platform for Small {
    type Stream = Flow;
    type Digest = Octets;
    type Url = Names;
    type Path = Names;
    type Temp = Octets;

    closed spec fn env(&self) -> Env { nothing_known() }
    closed spec fn disk(&self) -> Map<Name, Bytes> { self.disk@ }
    closed spec fn heard(&self) -> Seq<Msg> { self.heard@ }
    closed spec fn requests(&self) -> Seq<Place> { self.asked@ }
    closed spec fn written(&self) -> Seq<Put> { self.put@ }
    closed spec fn request_of(stream: Flow) -> int { stream.by@ }
    closed spec fn under_way(stream: Flow) -> bool { stream.on@ }
    closed spec fn leads_to(path: Names, end: Names) -> bool { path@ == end@ }
    closed spec fn inside(path: Names, base: Names) -> bool { base@.is_prefix_of(path@) }
    closed spec fn parent_of(path: Names, dir: Names) -> bool { path@.len() > 0 && dir@ == path@.drop_last() }
    closed spec fn named(path: Names) -> bool { true }
    closed spec fn is_there(path: Names) -> bool { true }
    closed spec fn no_dir(path: Names) -> bool { false }
    closed spec fn joined(dir: Names, name: Name, path: Names) -> bool { path@ == dir@.push(name) }
    closed spec fn lies_in(temp: Octets, dir: Names) -> bool { true }
    closed spec fn slashed(url: Names) -> bool { true }
    closed spec fn as_joined(url: Names) -> bool { true }

    fn root_from(&self, bytes: &Vec<u8>) -> (r: Option<Signed<Root>>) { None }
    fn timestamp_from(&self, bytes: &Vec<u8>) -> (r: Option<Signed<TimestampRole>>) { None }
    fn snapshot_from(&self, bytes: &Vec<u8>) -> (r: Option<Signed<Snapshot>>) { None }
    fn targets_from(&self, bytes: &Vec<u8>) -> (r: Option<Signed<Targets>>) { None }
    fn time_from(&self, bytes: &Vec<u8>) -> (r: Option<Timestamp>) { None }
    fn root_to(&self, doc: &Signed<Root>) -> (r: Option<Vec<u8>>) { None }
    fn timestamp_to(&self, doc: &Signed<TimestampRole>) -> (r: Option<Vec<u8>>) { None }
    fn snapshot_to(&self, doc: &Signed<Snapshot>) -> (r: Option<Vec<u8>>) { None }
    fn targets_to(&self, doc: &Signed<Targets>) -> (r: Option<Vec<u8>>) { None }
    fn time_to(&self, time: Timestamp) -> (r: Option<Vec<u8>>) { None }
    fn canonical_root(&self, doc: &Root) -> (r: Option<Vec<u8>>) { Some(Vec::new()) }
    fn canonical_timestamp(&self, doc: &TimestampRole) -> (r: Option<Vec<u8>>) { Some(Vec::new()) }
    fn canonical_snapshot(&self, doc: &Snapshot) -> (r: Option<Vec<u8>>) { Some(Vec::new()) }
    fn canonical_targets(&self, doc: &Targets) -> (r: Option<Vec<u8>>) { Some(Vec::new()) }
    fn verify(&self, key: &Key, data: &Vec<u8>, sig: &Vec<u8>) -> (r: bool) { false }
    fn digest_new(&self) -> (r: Self::Digest) { Octets(Vec::new()) }
    fn digest_update(&self, d: &mut Self::Digest, bytes: &Vec<u8>) { super::io::append(&mut d.0, bytes); }
    fn digest_finish(&self, d: &Self::Digest) -> (r: Vec<u8>) { Vec::new() }
    fn hex(&self, bytes: &Vec<u8>) -> (r: String) { nil() }
    fn glob_match(&self, pattern: &str, literal_separator: bool, path: &str) -> (r: bool) { false }
    fn path_digest(&self, path: &str) -> (r: String) { nil() }
    fn encode_filename(&self, name: &str) -> (r: String) { super::load::to_owned(name) }
    fn normalize(&self, name: &str) -> (r: String) { super::load::to_owned(name) }
    fn now(&mut self) -> (r: Timestamp) {
        self.heard = Ghost(self.heard@.push(Msg::Now(self.time as int)));
        self.time
    }
    fn read(&mut self, file: &str) -> (r: core::result::Result<Option<Vec<u8>>, ()>) { match self.disk.get(&super::load::to_owned(file)) { Some(b) => Ok(Some(octets(b))), None => Ok(None) } }
    fn replace(&mut self, file: &str, bytes: Vec<u8>, Tracked(log): Tracked<&GLog<P>>) -> (r: core::result::Result<(), ()>) { self.disk.insert(super::load::to_owned(file), bytes); Ok(()) }
    fn remove(&mut self, file: &str, Tracked(log): Tracked<&GLog<P>>) -> (r: core::result::Result<(), ()>) { self.disk.remove(&super::load::to_owned(file)); Ok(()) }
    fn url_join(&self, base: &Self::Url, path: &str) -> (r: Option<Self::Url>) { Some(base.with(path)) }
    fn url_ends_with_slash(&self, url: &Self::Url) -> (r: bool) { true }
    fn url_push_slash(&self, url: &Self::Url) -> (r: Option<Self::Url>) { Some(url.again()) }
    fn url_starts_with(&self, url: &Self::Url, base: &Self::Url) -> (r: bool) { url.starts_with(base) }
    fn url_clone(&self, url: &Self::Url) -> (r: Self::Url) { url.again() }
    fn fetch(&mut self, url: &Self::Url, Tracked(log): Tracked<&GLog<P>>) -> (r: core::result::Result<Self::Stream, TransportErrorKind>) {
        self.asked = Ghost(self.asked@.push(url@));
        if self.at < self.served.len() {
            let left = octets(&self.served[self.at]);
            self.at += 1;
            Ok(Flow { got: Vec::new(), left, by: Ghost(acts_of(log.start(), log@).len() as int), on: Ghost(true) })
        } else {
            self.heard = Ghost(self.heard@.push(Msg::Failed(false, Trouble::NotFound)));
            Err(TransportErrorKind::FileNotFound)
        }
    }
    fn next(&mut self, stream: &mut Self::Stream, Ghost(want): Ghost<Want>, Tracked(log): Tracked<&GLog<P>>) -> (r: Option<core::result::Result<Vec<u8>, TransportErrorKind>>) {
        if stream.left.len() == 0 {
            self.heard = Ghost(self.heard@.push(Msg::Data(stream@)));
            stream.on = Ghost(false);
            return None;
        }
        let mut part: Vec<u8> = Vec::new();
        core::mem::swap(&mut part, &mut stream.left);
        super::io::append(&mut stream.got, &part);
        Some(Ok(part))
    }
    fn stop(&mut self, stream: &mut Self::Stream, Ghost(want): Ghost<Want>, Tracked(log): Tracked<&GLog<P>>) {
        self.heard = Ghost(self.heard@.push(Msg::Part(stream@)));
        stream.on = Ghost(false);
    }
    fn canonicalize(&mut self, path: &Self::Path) -> (r: core::result::Result<Self::Path, ()>) { Ok(path.again()) }
    fn is_dir(&mut self, path: &Self::Path) -> (r: bool) { true }
    fn create_dir_all(&mut self, path: &Self::Path, Ghost(base): Ghost<Self::Path>) -> (r: core::result::Result<(), ()>) { Ok(()) }
    fn path_join(&self, path: &Self::Path, name: &str) -> (r: Self::Path) { path.with(name) }
    fn path_parent(&self, path: &Self::Path) -> (r: Option<Self::Path>) {
        let mut r = path.again();
        if r.0.len() == 0 { return None; }
        let ghost whole = r@;
        r.0.pop();
        proof { assert(r@ =~= whole.drop_last()); }
        Some(r)
    }
    fn path_starts_with(&self, path: &Self::Path, base: &Self::Path) -> (r: bool) { path.starts_with(base) }
    fn temp_in(&mut self, dir: &Self::Path, Ghost(base): Ghost<Self::Path>) -> (r: core::result::Result<Self::Temp, ()>) { Ok(Octets(Vec::new())) }
    fn temp_write(&mut self, temp: &mut Self::Temp, bytes: &Vec<u8>) -> (r: core::result::Result<(), ()>) { super::io::append(&mut temp.0, bytes); Ok(()) }
    fn persist(&mut self, temp: Self::Temp, path: &Self::Path, Ghost(way): Ghost<Way<Self::Path>>, Tracked(log): Tracked<&GLog<P>>) -> (r: core::result::Result<(), ()>) {
        self.put = Ghost(self.put@.push((path@, Some(temp@))));
        Ok(())
    }
    fn write_file(&mut self, path: &Self::Path, bytes: &Vec<u8>, Ghost(dir): Ghost<Self::Path>, Tracked(log): Tracked<&GLog<P>>) -> (r: core::result::Result<(), ()>) {
        self.put = Ghost(self.put@.push((path@, Some(bytes@))));
        Ok(())
    }
}

// ---- the public functions ----

/// The names of a program and of the caller: §5.7.1's TARGETPATH, `source: code` for what makes a name unsafe.
pub fn target_name<H: Host>(host: &H, raw: String) -> (r: Result<TargetName>)
    ensures
        r is Ok <==> resolve(host.env(), raw@) is Some,
        r matches Ok(n) ==> n@.raw == raw@ && Some(n@.resolved) == resolve(host.env(), raw@), r matches Err(e) ==> name_wrong(host.env(), raw@, e),
{
    TargetName::new(host, raw)
}

/// What is wrong with the name, by the error: it is `..`, it is empty, it is `/`, or the normal form is not a path.
pub open spec fn name_wrong(e: Env, raw: Name, err: Error) -> bool {
    let p = (e.normal)(raw);
    let rooted = raw.len() > 0 && raw[0] == '/';
    match err {
        Error::UnsafeTargetNameDotDot => raw == ".."@,
        Error::UnsafeTargetNameEmpty => raw.len() == 0 || p.len() == 0 || !rooted && p.len() == 1,
        Error::UnsafeTargetNameSlash => if rooted || raw.len() == 0 || p.len() == 0 { p == "/"@ } else { p.drop_first() == "/"@ },
        Error::TargetNameComponentsEmpty => p.len() == 0,
        Error::TargetNameRootMissing => p.len() > 0 && p[0] != '/',
        _ => false,
    }
}

/// Before and after a call: the log goes on, and no reading or file is left over.
pub open spec fn went_on<H: Host>(io: Io<H>, old: Io<H>) -> bool {
    io.at(None) && io.follows(old) && io.acts().len() >= old.acts().len() && io.acts().take(old.acts().len() as int) == old.acts()
}

proof fn gone_on<H: Host>(io: Io<H>, old: Io<H>)
    requires io.at(None), io.follows(old),
    ensures went_on(io, old),
{
    reveal(Io::follows);
    assert(io.acts().take(old.acts().len() as int) =~= old.acts());
}

/// §5: the client application's workflow up to 5.6. The client starts over, reads the clock and goes through one cycle, with the
/// root and the settings that the loader has. Success means that the repository is what this cycle verified; an error is true of
/// this cycle. Nothing is given out.
pub fn load<H: Host>(loader: &RepositoryLoader<H>, io: &mut Io<H>) -> (r: Result<Repository<H>>)
    requires
        old(io).at(None), old(io).c().shipped.contains(loader.root@), loader.expiration_enforcement is Unsafe ==> old(io).c().lax,
    ensures
        went_on(*io, *old(io)), gave(io.log()) == gave(old(io).log()),
        one_load(io.env(), old(io).acts(), io.acts(), Plan {
            enforce: loader.expiration_enforcement is Safe, metadata: loader.metadata_base_url@, targets: loader.targets_base_url@,
            max_root: loader.limits.max_root_size as nat, max_timestamp: loader.limits.max_timestamp_size as nat,
            max_snapshot: loader.limits.max_snapshot_size as nat, max_targets: loader.limits.max_targets_size as nat,
            max_updates: loader.limits.max_root_updates as nat }, loader.root@),
        r matches Ok(repo) ==> repo.inv(io.env(), io.s()) && io.acts().last().0 is Loaded,
        // Of the client's own machine it needs the datastore only.
        r matches Err(e) ==> (about_machine(e) ==> about_clock(e) || e is DatastoreRemove),
        r matches Err(e) ==> blames(io.env(), e, old(io).acts(), io.acts()) || e is ParseUrl
            && (io.env().fails.contains(Call::Slash(loader.metadata_base_url@)) || io.env().fails.contains(Call::Slash(loader.targets_base_url@))),
{
    let r = Repository::load(loader, io);
    proof { reveal(Io::blames); gone_on(*io, *old(io)); }
    r
}

/// §5.7: a target is opened only if the search finds it, and, with enforcement, only if the clock is read in this call and
/// everything the target relies on expires after what it says. It is asked for, and nothing else is.
pub fn read_target<H: Host>(repo: &Repository<H>, io: &mut Io<H>, name: &TargetName) -> (r: Result<Option<TargetStream<H>>>)
    requires old(io).at(None), repo.inv(old(io).env(), old(io).s()),
    ensures
        went_on(*io, *old(io)), repo.inv(io.env(), io.s()), kept(old(io).s(), io.s()),
        ({
            let (a, b, y) = (old(io).acts(), io.acts(), old(io).s().cycle->Some_0);
            match r {
                Ok(Some(st)) => {
                    &&& lookup(io.env(), tree(repo.targets), name@) == Found::Hit(st.info@) && st.name@ == name@
                    &&& st.of(io.s(), io.acts()) && st.stream.stream@.len() == 0 && gave(io.log()) == gave(old(io).log())
                    &&& opens(a, b, y, name@, st.info@) && b.len() == a.len() + if y.plan.enforce { 3int } else { 2 }
                },
                Ok(None) => misses(a, b, y, name@) && gave(io.log()) == gave(old(io).log()).push(Msg::Absent(name@)),
                Err(e) => went(a, b, Part::Target(name@)) && gave(io.log()) == gave(old(io).log()) && blames(io.env(), e, a, b) && in_turn(a, b, 0) && heard_out(a, b) && (e is JoinUrl ==> just_looked_up(a, b))
                    && (about_machine(e) ==> y.plan.enforce && about_clock(e)),
            }
        }),
{
    let r = repo.read_target(io, name);
    proof { reveal(Io::blames); went_follows(*old(io), *io, Part::Target(name@)); went_acts(*old(io), *io, Part::Target(name@)); gone_on(*io, *old(io)); }
    r
}

/// The parts of a target: the end comes only when the parts are the listed file, and an error before it gives the target up.
pub fn next_part<H: Host>(st: &mut TargetStream<H>, io: &mut Io<H>) -> (r: Option<Result<Vec<u8>>>)
    requires old(st).of(old(io).s(), old(io).acts()), old(io).at(None),
    ensures
        went_on(*io, *old(io)), io.s() == old(io).s(), st.name == old(st).name, st.info == old(st).info,
        match r {
            Some(Ok(b)) => st.of(io.s(), io.acts()) && b@.len() > 0 && st.stream.stream@ == old(st).stream.stream@ + b@
                && gave(io.log()) == gave(old(io).log()) && io.acts() == old(io).acts(),
            Some(Err(e)) => gave(io.log()) == gave(old(io).log()) && given_up(*io, *old(io), st.name@, st.info@, e),
            None => handed_out(*io, *old(io), st.name@, st.info@, old(st).stream.stream@),
        },
{
    let r = st.next(io);
    proof { reveal(Io::blames); gone_on(*io, *old(io)); }
    r
}

pub fn whole_target<H: Host>(st: TargetStream<H>, io: &mut Io<H>) -> (r: Result<Vec<u8>>)
    requires st.of(old(io).s(), old(io).acts()), st.stream.stream@.len() == 0, old(io).at(None),
    ensures
        went_on(*io, *old(io)), io.s() == old(io).s(),
        match r {
            Ok(v) => handed_out(*io, *old(io), st.name@, st.info@, v@),
            Err(e) => gave(io.log()) == gave(old(io).log()) && given_up(*io, *old(io), st.name@, st.info@, e),
        },
{
    proof { assert(st.stream.stream@ =~= Seq::<u8>::empty()); }
    let r = st.into_vec(io);
    proof { reveal(Io::blames); gone_on(*io, *old(io)); }
    r
}

/// The bytes are the listed ones, and handing them out is all that was done.
pub open spec fn handed_out<H: Host>(io: Io<H>, old: Io<H>, name: TName, i: Info, bytes: Bytes) -> bool {
    &&& (io.env().sha256)(bytes) == i.sha256 && bytes.len() <= i.length && gave(io.log()) == gave(old.log()).push(Msg::Target(name, bytes))
    &&& io.acts().len() == old.acts().len() + 1 && io.acts().last().0 == Label::Deliver(name, i, bytes)
}

/// Giving the target up, for the reason that the error says, is all that was done.
pub open spec fn given_up<H: Host>(io: Io<H>, old: Io<H>, name: TName, i: Info, err: Error) -> bool {
    &&& io.acts().len() == old.acts().len() + 1 && blames(io.env(), err, old.acts(), io.acts()) && !about_machine(err)
    &&& match io.acts().last().0 { Label::NoFile(w, _, _) | Label::Cut(w, _) | Label::Discard(w, _, _) => w == Want::Target(name, i), _ => false }
}

/// A saved target is the listed file, in the caller's directory and under the name asked for, and is the only thing given out.
pub fn save_target<H: Host>(repo: &Repository<H>, io: &mut Io<H>, name: &TargetName, outdir: &H::Path, prepend: Prefix) -> (r: Result<()>)
    requires old(io).at(None), H::named(*outdir), repo.inv(old(io).env(), old(io).s()),
    ensures
        went_on(*io, *old(io)), repo.inv(io.env(), io.s()), kept(old(io).s(), io.s()),
        ({
            let (a, b) = (gave(old(io).log()), gave(io.log()));
            let (p, q, y) = (old(io).acts(), io.acts(), old(io).s().cycle->Some_0);
            match r {
                Ok(()) => lookup(io.env(), tree(repo.targets), name@) matches Found::Hit(i) && b.len() == a.len() + 1 && b.last() is Saved && {
                    let file = if prepend is Digest { with_digest(io.env(), i.sha256, name@.resolved) } else { name@.resolved };
                    let bytes = b.last()->Saved_3;
                    &&& b == a.push(Msg::Saved(name@, outdir@, file, bytes)) && q.last().0 == Label::Save(name@, i, outdir@, file, bytes)
                    &&& opens(p, q, y, name@, i) && q.len() == p.len() + if y.plan.enforce { 4int } else { 3 }
                },
                // With the digest in its name a target that is not listed has no file name: that is another error.
                Err(e) => {
                    let file = match prepend { Prefix::Digest => with_digest(io.env(), lookup(io.env(), tree(repo.targets), name@)->Hit_0.sha256, name@.resolved), Prefix::None => name@.resolved };
                    (blames(io.env(), e, p, q) || no_place::<H>(e, *outdir, file)) && (e is JoinUrl ==> just_looked_up(p, q)) && (about_machine(e) ==> about_file(e) || y.plan.enforce && about_clock(e)) && in_turn(p, q, 0) && (heard_out(p, q) || let_go(e)) && (e is SaveTargetNotFound ==> prepend is None) && (e is CacheTargetMissing ==> prepend is Digest)
                    && timed(e, p, q) && (e is SaveTargetOutdirCanonicalize ==> q == p) && (e is AbsolutePath ==> p.len() < q.len() && q.last().0 is Ask)
                    && (e is SaveTargetOutdirCanonicalize && H::is_there(*outdir) ==> io.env().fails.contains(Call::Canonicalize)) && if e is SaveTargetNotFound { misses(p, q, y, name@) && b == a.push(Msg::Absent(name@)) }
                    else { went(p, q, Part::Target(name@)) && b == a }
                },
            }
        }),
{
    let r = repo.save_target(io, name, outdir, prepend);
    proof { if let Err(e) = r { places_same::<H>(io.env(), old(io).s().cycle->Some_0, e, *outdir, saved_as(io.env(), name@, lookup(io.env(), tree(repo.targets), name@)->Hit_0, prepend), false); } }
    proof { reveal(Io::blames); went_follows(*old(io), *io, Part::Target(name@)); went_acts(*old(io), *io, Part::Target(name@)); gone_on(*io, *old(io)); }
    r
}

/// Copies of verified files and saved targets are given out: all that was asked for if the call succeeds, and never anything else.
pub fn cache<H: Host>(repo: &Repository<H>, io: &mut Io<H>, metadata_outdir: &H::Path, targets_outdir: &H::Path, subset: Option<&Vec<String>>, roots: bool)
    -> (r: Result<()>)
    requires old(io).at(None), repo.inv(old(io).env(), old(io).s()), H::named(*metadata_outdir), H::named(*targets_outdir),
    ensures
        went_on(*io, *old(io)), repo.inv(io.env(), io.s()), kept(old(io).s(), io.s()),
        copy_done(*io, *old(io), r, Asked { env: io.env(), tree: Some(tree(repo.targets)), digests: repo.root@.signed.consistent, metadata: metadata_outdir@, targets: Some(targets_outdir@), roots,
            subset: if subset is Some { Some(super::cache::given_names(subset->Some_0@)) } else { None } }, *metadata_outdir, *targets_outdir),
{
    let r = repo.cache(io, metadata_outdir, targets_outdir, subset, roots);
    proof {
        let x = super::cache::asked_in(io.env(), old(io).s().cycle->Some_0, metadata_outdir@, targets_outdir@, subset, roots);
        reveal(Io::blames);
        went_follows(*old(io), *io, Part::Cache(x));
        went_acts(*old(io), *io, Part::Cache(x));
        gone_on(*io, *old(io));
        if let Err(e) = r { places_same::<H>(io.env(), old(io).s().cycle->Some_0, e, *metadata_outdir, ""@, roots); targets_same::<H>(io.env(), old(io).s().cycle->Some_0, e, *targets_outdir); }
        assert(super::cache::given_subset(subset) == if subset is Some { Some(super::cache::given_names(subset->Some_0@)) } else { None });
    }
    r
}

pub fn cache_metadata<H: Host>(repo: &Repository<H>, io: &mut Io<H>, metadata_outdir: &H::Path, roots: bool) -> (r: Result<()>)
    requires old(io).at(None), repo.inv(old(io).env(), old(io).s()), H::named(*metadata_outdir),
    ensures
        went_on(*io, *old(io)), repo.inv(io.env(), io.s()), kept(old(io).s(), io.s()),
        copy_done(*io, *old(io), r, Asked { env: io.env(), tree: Some(tree(repo.targets)), digests: repo.root@.signed.consistent, metadata: metadata_outdir@, targets: None, subset: None, roots }, *metadata_outdir, arbitrary()),
{
    let r = repo.cache_metadata(io, metadata_outdir, roots);
    proof { if let Err(e) = r { places_same::<H>(io.env(), old(io).s().cycle->Some_0, e, *metadata_outdir, ""@, roots); } }
    proof {
        let x = Asked { env: io.env(), tree: Some(tree(repo.targets)), digests: repo.root@.signed.consistent, metadata: metadata_outdir@, targets: None, subset: None, roots };
        reveal(Io::blames); went_follows(*old(io), *io, Part::Cache(x)); went_acts(*old(io), *io, Part::Cache(x)); gone_on(*io, *old(io));
    }
    r
}

pub proof fn targets_same<H: Host>(e: Env, y: Cycle, err: Error, dir: H::Path)
    ensures forall|name: TName| #[trigger] misplaced::<H>(err, dir, kept_as(e, y, name)) == no_place::<H>(err, dir, target_file(e, y, name, lookup(e, y.tree->Some_0, name)->Hit_0)),
{
    assert forall|name: TName| #[trigger] misplaced::<H>(err, dir, kept_as(e, y, name)) == no_place::<H>(err, dir, target_file(e, y, name, lookup(e, y.tree->Some_0, name)->Hit_0)) by {
        places_same::<H>(e, y, err, dir, kept_as(e, y, name), false);
    }
}

/// The client copied what was asked for, and did nothing else. The roots that it wrote are one chain, whether the call succeeds or not.
pub open spec fn copies<H: Host>(io: Io<H>, old: Io<H>, x: Asked) -> bool {
    went(old.acts(), io.acts(), Part::Cache(x)) && more_out(x, gave(old.log()), gave(io.log())) && one_chain(io.env(), gave(old.log()), gave(io.log()))
}

/// The answer to a call that copies: all is there, or the error is true, if only of one of the names given.
pub open spec fn copy_done<H: Host>(io: Io<H>, old: Io<H>, r: Result<()>, x: Asked, metadata: H::Path, targets: H::Path) -> bool {
    let (e, y) = (io.env(), old.s().cycle->Some_0);
    &&& copies(io, old, x)
    &&& r is Ok ==> copied_all(e, y, x, gave(old.log()), gave(io.log())) && done_in_turn(old.acts(), io.acts(), 0, 2)
    &&& r is Err ==> in_turn(old.acts(), io.acts(), 0) && (heard_out(old.acts(), io.acts()) || let_go(r->Err_0)) && {
            ||| blames(e, r->Err_0, old.acts(), io.acts())
            ||| one_unsafe(e, x.subset, r->Err_0)
            // A target that was asked for has no place in the directory for targets, or one of the metadata files none in the other.
            ||| x.targets is Some && exists|name: TName| #[trigger] target_asked(x, name)
                    && no_place::<H>(r->Err_0, targets, target_file(e, y, name, lookup(e, y.tree->Some_0, name)->Hit_0))
            ||| r->Err_0 is InvalidTargetName && exists|k: Kind, out: H::Path, path: H::Path| H::leads_to(metadata, out)
                    && #[trigger] H::joined(out, copy_name(e, y, k), path) && !(k is Role) && (k is Root ==> x.roots) && !#[trigger] H::inside(path, out)
        }
    // Copying metadata needs the directory only; copying targets what saving them does.
    &&& r is Err && about_machine(r->Err_0) ==> r->Err_0 is CacheDirectoryCreate || r->Err_0 is AbsolutePath
            || x.targets is Some && (about_file(r->Err_0) || y.plan.enforce && about_clock(r->Err_0))
    // It is the address of a target, unless the older roots were asked for.
    &&& r is Err && r->Err_0 is JoinUrl && !x.roots ==> just_looked_up(old.acts(), io.acts())
    // The machine does not say which directory or file it was: how far the client had come does. Links are followed for a target that was asked
    // for, or for the metadata, once every target is there.
    &&& r is Err ==> timed(r->Err_0, old.acts(), io.acts())
    &&& r is Err && r->Err_0 is AbsolutePath && x.targets is Some && !(old.acts().len() < io.acts().len() && io.acts().last().0 is Ask)
            ==> targets_kept(e, y, gave(old.log()), gave(io.log()), x.targets->Some_0, x.subset)
    // The directories are the client's own work.
    &&& r is Err && r->Err_0 is SaveTargetOutdirCanonicalize ==> io.env().fails.contains(Call::Canonicalize)
}

/// These errors are about the client's own machine: its datastore, ...
pub open spec fn about_clock(err: Error) -> bool { err is DatastoreOpen || err is DatastoreSerialize || err is DatastoreCreate }

/// ... the caller's directory and the temporary file of a target ...
pub open spec fn about_file(err: Error) -> bool {
    err is SaveTargetOutdirCanonicalize || err is DirCreate || err is AbsolutePath || err is NamedTempFileCreate || err is FileWrite || err is NamedTempFilePersist
}

/// ... and those that a copy goes to.
pub open spec fn about_machine(err: Error) -> bool { about_clock(err) || err is DatastoreRemove || about_file(err) || err is CacheDirectoryCreate }

/// Making the directory or the temporary file of a target fails when the target is on its way; making the directories that a copy goes to, before
/// anything is done; and finding the caller's directory, when no target is on its way and no metadata was copied yet.
pub open spec fn timed(err: Error, a: Acts, b: Acts) -> bool {
    let asked = a.len() < b.len() && b.last().0 is Ask;
    &&& err is DirCreate || err is NamedTempFileCreate || err is FileWrite ==> asked
    &&& err is CacheDirectoryCreate ==> b == a
    &&& err is SaveTargetOutdirCanonicalize ==> !asked && (a.len() < b.len() ==> stage(b.last().0) == 0)
}

/// The call looked a target up, and has done nothing since.
pub open spec fn just_looked_up(a: Acts, b: Acts) -> bool { a.len() < b.len() && b.last().0 is Open }

/// The download of a target is dropped because its file cannot be made or written.
pub open spec fn let_go(err: Error) -> bool {
    match err { Error::DirCreate | Error::AbsolutePath | Error::SaveTargetUnsafePath | Error::NamedTempFileCreate | Error::FileWrite => true, _ => false }
}

/// The file cannot go into the directory: that is none, or the path has no directory of its own, or it leads out of the caller's directory, by
/// its text or by a link.
pub open spec fn no_place<H: Host>(err: Error, dir: H::Path, file: Name) -> bool {
    ||| err is SaveTargetOutdir && exists|out: H::Path| #[trigger] H::leads_to(dir, out) && H::no_dir(out)
    ||| err is SaveTargetNoParent && exists|out: H::Path, path: H::Path| H::leads_to(dir, out) && #[trigger] H::joined(out, file, path)
            && forall|d: H::Path| !#[trigger] H::parent_of(path, d)
    ||| err is SaveTargetUnsafePath && exists|out: H::Path, path: H::Path, parent: H::Path| H::leads_to(dir, out) && #[trigger] H::joined(out, file, path)
            && #[trigger] H::parent_of(path, parent) && (H::inside(parent, out)
                ==> exists|p: H::Path, o: H::Path| #[trigger] H::leads_to(parent, p) && #[trigger] H::leads_to(out, o) && !H::inside(p, o))
}

/// `misplaced` and `copy_misplaced` say this.
pub proof fn places_same<H: Host>(e: Env, y: Cycle, err: Error, dir: H::Path, file: Name, roots: bool)
    ensures
        misplaced::<H>(err, dir, file) == no_place::<H>(err, dir, file),
        copy_misplaced::<H>(e, y, err, dir, roots) == (err is InvalidTargetName && exists|k: Kind, out: H::Path, path: H::Path| H::leads_to(dir, out)
            && #[trigger] H::joined(out, copy_name(e, y, k), path) && !(k is Role) && (k is Root ==> roots) && !#[trigger] H::inside(path, out)),
{
    if misplaced::<H>(err, dir, file) {
        match err {
            Error::SaveTargetNoParent => {
                let (out, path) = choose|out: H::Path, path: H::Path| #[trigger] put_at::<H>(dir, file, out, path) && forall|d: H::Path| !#[trigger] H::parent_of(path, d);
                assert(H::joined(out, file, path));
            }
            Error::SaveTargetUnsafePath => {
                let (out, path, parent) = choose|out: H::Path, path: H::Path, parent: H::Path| #[trigger] put_at::<H>(dir, file, out, path)
                    && #[trigger] H::parent_of(path, parent) && (!H::inside(parent, out) || leads_out::<H>(parent, out));
                assert(H::joined(out, file, path));
            }
            _ => {}
        }
    }
    if no_place::<H>(err, dir, file) {
        match err {
            Error::SaveTargetNoParent => {
                let (out, path) = choose|out: H::Path, path: H::Path| H::leads_to(dir, out) && #[trigger] H::joined(out, file, path) && forall|d: H::Path| !#[trigger] H::parent_of(path, d);
                assert(put_at::<H>(dir, file, out, path));
            }
            Error::SaveTargetUnsafePath => {
                let (out, path, parent) = choose|out: H::Path, path: H::Path, parent: H::Path| H::leads_to(dir, out) && #[trigger] H::joined(out, file, path)
                    && #[trigger] H::parent_of(path, parent) && (H::inside(parent, out)
                        ==> exists|p: H::Path, o: H::Path| #[trigger] H::leads_to(parent, p) && #[trigger] H::leads_to(out, o) && !H::inside(p, o));
                assert(put_at::<H>(dir, file, out, path));
            }
            _ => {}
        }
    }
    if copy_misplaced::<H>(e, y, err, dir, roots) {
        let (k, out, path) = choose|k: Kind, out: H::Path, path: H::Path| #[trigger] put_at::<H>(dir, copy_name(e, y, k), out, path) && !(k is Role) && (k is Root ==> roots) && !H::inside(path, out);
        assert(H::joined(out, copy_name(e, y, k), path));
    }
    if exists|k: Kind, out: H::Path, path: H::Path| H::leads_to(dir, out) && #[trigger] H::joined(out, copy_name(e, y, k), path) && !(k is Role) && (k is Root ==> roots) && !#[trigger] H::inside(path, out) {
        let (k, out, path) = choose|k: Kind, out: H::Path, path: H::Path| H::leads_to(dir, out) && #[trigger] H::joined(out, copy_name(e, y, k), path) && !(k is Role) && (k is Root ==> roots) && !#[trigger] H::inside(path, out);
        assert(put_at::<H>(dir, copy_name(e, y, k), out, path));
    }
}

/// One of these names is no name of a target, and the error says why.
pub open spec fn one_unsafe(e: Env, subset: Option<Seq<Name>>, err: Error) -> bool {
    subset is Some && exists|j: int| 0 <= j < subset->Some_0.len() && resolve(e, #[trigger] subset->Some_0[j]) is None && name_wrong(e, subset->Some_0[j], err)
}

/// Every file that was asked for went out.
pub open spec fn copied_all(e: Env, y: Cycle, x: Asked, a: Seq<Msg>, b: Seq<Msg>) -> bool {
    &&& metadata_kept(e, y, a, b, x.metadata) && (x.roots ==> roots_kept(e, y, a, b, x.metadata))
    &&& x.targets is Some ==> targets_kept(e, y, a, b, x.targets->Some_0, x.subset)
}

/// The cycle goes on, and what was opened in it stays open.
pub open spec fn kept(s: Client, t: Client) -> bool {
    s.cycle is Some && t.cycle is Some && t.cycle->Some_0 == (Cycle { opened: t.cycle->Some_0.opened, older: t.cycle->Some_0.older, ..s.cycle->Some_0 })
        && forall|o: (TName, Info)| #[trigger] s.cycle->Some_0.opened.contains(o) ==> t.cycle->Some_0.opened.contains(o)
}

// ---- the tables of a document ----

/// What a list of entries says of a key: the last entry with that key counts.
pub open spec fn listed_as<K: View, V: View>(l: Seq<(K, V)>, k: K::V) -> Option<V::V>
    decreases l.len(),
{
    if l.len() == 0 { None } else if l.last().0@ == k { Some(l.last().1@) } else { listed_as(l.drop_last(), k) }
}

/// The host's parser fills a table in this way, whatever the number of its entries, and every one of them is there.
pub fn table_of<K: Same, V: View>(entries: Vec<(K, V)>) -> (r: VecMap<K, V>)
    ensures forall|k: K::V| #![trigger listed_as(entries@, k)] match listed_as(entries@, k) { Some(v) => r@.contains_key(k) && r@[k] == v, None => !r@.contains_key(k) },
{
    let ghost all = entries@;
    let mut entries = entries;
    let mut r = VecMap::new();
    let ghost mut n: int = 0;
    proof { assert(all.take(0) =~= Seq::empty()); }
    while entries.len() > 0
        invariant
            0 <= n <= all.len(), entries@ == all.skip(n),
            forall|k: K::V| #![trigger listed_as(all.take(n), k)] match listed_as(all.take(n), k) { Some(v) => r@.contains_key(k) && r@[k] == v, None => !r@.contains_key(k) },
        decreases entries@.len(),
    {
        let ghost m = r@;
        let (k, v) = entries.remove(0);
        r.insert(k, v);
        proof {
            let (a, b) = (all.take(n), all.take(n + 1));
            assert(b.drop_last() =~= a && b.last() == all[n] && all[n] == (k, v));
            assert forall|x: K::V| #![trigger listed_as(b, x)] match listed_as(b, x) { Some(w) => r@.contains_key(x) && r@[x] == w, None => !r@.contains_key(x) } by {
                assert(match listed_as(a, x) { Some(w) => m.contains_key(x) && m[x] == w, None => !m.contains_key(x) });
            }
            n = n + 1;
            assert(entries@ =~= all.skip(n));
        }
    }
    proof { assert(all.take(n) =~= all); }
    r
}

/// The port reads it in these ways.
pub fn table_read<'a, K: Same, V: View>(t: &'a VecMap<K, V>, k: &K) -> (r: (Option<&'a V>, bool, usize))
    ensures
        r.0 is Some == t@.contains_key(k@), r.0 is Some ==> r.0->Some_0@ == t@[k@], r.1 == t@.contains_key(k@), r.2 == t@.dom().len(),
{
    (t.get(k), t.contains_key(k), t.len())
}

/// An entry is taken out in this way, and the others stay.
pub fn table_without<K: Same, V: View>(t: VecMap<K, V>, k: &K) -> (r: (VecMap<K, V>, Option<V>))
    ensures r.0@ == t@.remove(k@), r.1 is Some == t@.contains_key(k@), r.1 is Some ==> r.1->Some_0@ == t@[k@],
{
    let mut t = t;
    let v = t.remove(k);
    (t, v)
}

/// All entries, each once.
pub fn table_entries<'a, K: Same, V: View>(t: &'a VecMap<K, V>) -> (r: Vec<(&'a K, &'a V)>)
    ensures
        r@.len() == t@.dom().len(),
        forall|i: int| 0 <= i < r@.len() ==> t@.contains_key((#[trigger] r@[i]).0@) && t@[r@[i].0@] == r@[i].1@,
        forall|k: K::V| #[trigger] t@.contains_key(k) ==> exists|i: int| 0 <= i < r@.len() && (#[trigger] r@[i]).0@ == k,
{
    let mut r: Vec<(&'a K, &'a V)> = Vec::new();
    let mut i = 0;
    while i < t.len()
        invariant
            0 <= i <= t.size(), r@.len() == i,
            forall|j: int| 0 <= j < i ==> *(#[trigger] r@[j]).0 == t.at(j).0 && t@.contains_key(r@[j].0@) && t@[r@[j].0@] == r@[j].1@,
        decreases t.size() - i,
    {
        r.push(t.entry(i));
        i += 1;
    }
    proof {
        t.covered();
        assert forall|k: K::V| #[trigger] t@.contains_key(k) implies exists|i: int| 0 <= i < r@.len() && (#[trigger] r@[i]).0@ == k by {
            let j = choose|j: int| 0 <= j < t.size() && (#[trigger] t.at(j)).0@ == k;
            assert(r@[j].0@ == k);
        }
    }
    r
}

// ---- what an application reads from a repository's documents ----

/// A target's name as it was written, and cleaned: the first is what the repository lists, the second is what its file is called.
pub fn name_forms<'a>(n: &'a TargetName) -> (r: (&'a str, &'a str))
    ensures r.0@ == n@.raw, r.1@ == n@.resolved,
{
    (n.raw(), n.resolved())
}

/// §5.6.7: the search. `permissive`: any role that lists the target will do, if it is reached through delegations that are trusted for it.
pub fn find_target<'a, H: Host>(host: &H, t: &'a Signed<Targets>, name: &TargetName, permissive: bool) -> (r: Result<&'a Target>)
    ensures
        r is Err ==> r->Err_0 is TargetNotFound,
        !permissive ==> if r is Ok { lookup(host.env(), tree(*t), name@) == Found::Hit(r->Ok_0@) } else { !(lookup(host.env(), tree(*t), name@) is Hit) },
        permissive ==> if r is Ok { reached_as(host.env(), tree(*t), name@, r->Ok_0@, set![]) } else { !reached(host.env(), tree(*t), name@, set![]) },
{
    t.signed.find_target(host, name, permissive, Ghost(tree(*t)))
}

/// All targets that a loaded role lists, and all roles that one delegates to, and no others.
pub fn names_in<'a>(t: &'a Signed<Targets>) -> (r: (Vec<&'a TargetName>, Vec<&'a String>))
    ensures
        forall|name: TName| #[trigger] lists(tree(*t), name) ==> exists|i: int| 0 <= i < r.0@.len() && (#[trigger] r.0@[i])@ == name,
        forall|i: int| 0 <= i < r.0@.len() ==> lists(tree(*t), (#[trigger] r.0@[i])@),
        forall|name: Name| #[trigger] delegates_to(tree(*t), name) ==> exists|i: int| 0 <= i < r.1@.len() && (#[trigger] r.1@[i])@ == name,
        forall|i: int| 0 <= i < r.1@.len() ==> delegates_to(tree(*t), (#[trigger] r.1@[i])@),
{
    let mut targets: Vec<&TargetName> = Vec::new();
    let mut roles: Vec<&String> = Vec::new();
    t.signed.target_names(&mut targets, Ghost(tree(*t)));
    t.signed.role_names(&mut roles, Ghost(tree(*t)));
    let r = (targets, roles);
    proof {
        assert forall|name: TName| #[trigger] lists(tree(*t), name) implies exists|i: int| 0 <= i < r.0@.len() && (#[trigger] r.0@[i])@ == name by {
            assert(schema::has_target(targets@, 0, name));
            let i = choose|i: int| 0 <= i < targets@.len() && (#[trigger] targets@[i])@ == name;
            assert(r.0@[i]@ == name);
        }
        assert forall|name: Name| #[trigger] delegates_to(tree(*t), name) implies exists|i: int| 0 <= i < r.1@.len() && (#[trigger] r.1@[i])@ == name by {
            assert(schema::has_role(roles@, 0, name));
            let i = choose|i: int| 0 <= i < roles@.len() && (#[trigger] roles@[i])@ == name;
            assert(r.1@[i]@ == name);
        }
    }
    r
}

/// §4.5: every target is listed by a role that is trusted for it.
pub fn rightly_listed<H: Host>(host: &H, t: &Signed<Targets>) -> (r: Result<()>)
    ensures
        r is Ok <==> forall|name: TName| #[trigger] lists(tree(*t), name) ==> reached(host.env(), tree(*t), name, set![]), r is Err ==> r->Err_0 is TargetNotFound,
{
    t.signed.validate(host, Ghost(tree(*t)))
}

/// The first date at which one of the loaded targets files is no longer to be trusted.
pub fn first_date(t: &Signed<Targets>) -> (r: Timestamp)
    ensures forall|at: Time| at < r <==> #[trigger] fresh_tree(tree(*t), at),
{
    t.signed.earliest_expiration(Ghost(tree(*t)))
}

/// The keys of a role, in the order of its list, up to the first key ID without a key.
pub fn keys_for<'a>(root: &'a Root, role: RoleType) -> (r: Vec<&'a Key>)
    ensures r@.map_values(|k: &Key| k.form@) == online_keys(root@, role@),
{
    root.keys(role)
}

pub fn prefix_text<'a>(p: &'a PathHashPrefix) -> (r: &'a str)
    ensures r@ == p.0@,
{
    p.value()
}

pub fn holds_to_dates(x: ExpirationEnforcement) -> (r: bool)
    ensures r == (x is Safe),
{
    x.is_safe()
}

/// §4.3: every key stands under the SHA-256 of its canonical form.
pub open spec fn ids_right(e: Env, keys: Map<KeyId, crate::protocol::Tuf::Key>) -> bool { forall|id: KeyId| #[trigger] keys.contains_key(id) ==> (e.sha256)(keys[id].text) == id }

pub fn id_for<H: Host>(host: &H, key: &Key) -> (r: Vec<u8>)
    ensures r@ == (host.env().sha256)(key.text@),
{
    key.key_id(host)
}

pub fn ids_checked<H: Host>(host: &H, keys: &VecMap<Vec<u8>, Key>) -> (r: bool)
    ensures r == ids_right(host.env(), keys@),
{
    deserialize_keys(host, keys)
}

/// A file with a key under another ID is no root ...
pub fn read_root<H: Host>(host: &H, bytes: &Vec<u8>) -> (r: Option<Signed<Root>>)
    ensures
        r is Some ==> doc_of(r) == (host.env().root_in)(bytes@) && ids_right(host.env(), r->Some_0.signed@.keys),
        r is None ==> ((host.env().root_in)(bytes@) matches Some(d) ==> !ids_right(host.env(), d.signed.keys)),
{
    root_from_slice(host, bytes)
}

/// ... and no targets file.
pub fn read_targets<H: Host>(host: &H, bytes: &Vec<u8>) -> (r: Option<Signed<Targets>>)
    ensures
        r matches Some(t) ==> doc_of(r) == (host.env().targets_in)(bytes@) && (t.signed.delegations matches Some(d) ==> ids_right(host.env(), d@.keys)
            && forall|i: int| 0 <= i < d.roles@.len() ==> (#[trigger] d.roles@[i]).targets is None),
        r is None ==> ((host.env().targets_in)(bytes@) matches Some(d) ==> d.signed.delegations is Some && !ids_right(host.env(), d.signed.delegations->Some_0.keys)),
{
    targets_from_slice(host, bytes)
}

/// §5.3.4: a threshold of the role's keys has signed the document, or the error says why it does not count.
pub open spec fn judged(e: Env, r: Result<()>, keys: Map<KeyId, crate::protocol::Tuf::Key>, role: Option<RoleKeys>, body: Body, sigs: Seq<Sig>) -> bool {
    let twice = exists|i: int, j: int| 0 <= i < j < sigs.len() && (#[trigger] sigs[i]).keyid == (#[trigger] sigs[j]).keyid;
    match r {
        Ok(_) => role is Some && meets(e, keys, role->Some_0, body, sigs) && !twice,
        Err(Error::JsonSerialization) => e.fails.contains(Call::Canonical(body)),
        Err(Error::MissingRole) => role is None,
        Err(Error::DuplicateKeyId) => role is Some && twice,
        Err(Error::SignatureThreshold) => role is Some && !meets(e, keys, role->Some_0, body, sigs),
        Err(_) => false,
    }
}

pub open spec fn keys_in(r: Root, top: Top) -> Option<RoleKeys> { if r@.roles.contains_key(top) { Some(r@.roles[top]) } else { None } }

/// What a root says of the signatures on each kind of document.
pub fn signed_by_root<H: Host>(host: &H, by: &Root, r: &Signed<Root>, ts: &Signed<TimestampRole>, sn: &Signed<Snapshot>, t: &Signed<Targets>)
    -> (out: (Result<()>, Result<()>, Result<()>, Result<()>))
    ensures
        judged(host.env(), out.0, by@.keys, keys_in(*by, Top::Root), Body::Root(r.signed@), r@.sigs),
        judged(host.env(), out.1, by@.keys, keys_in(*by, Top::Timestamp), Body::Timestamp(ts.signed@), ts@.sigs),
        judged(host.env(), out.2, by@.keys, keys_in(*by, Top::Snapshot), Body::Snapshot(sn.signed@), sn@.sigs),
        judged(host.env(), out.3, by@.keys, keys_in(*by, Top::Targets), Body::Targets(t.signed@), t@.sigs),
{
    (by.verify_role(host, r), by.verify_role(host, ts), by.verify_role(host, sn), by.verify_role(host, t))
}

/// And what a delegation says: the first one with this name.
pub fn signed_by_delegation<H: Host>(host: &H, by: &Delegations, t: &Signed<Targets>, name: &String, Ghost(at): Ghost<int>) -> (r: Result<()>)
    requires 0 <= at < by@.roles.len(), by@.roles[at].name == name@, forall|i: int| 0 <= i < at ==> (#[trigger] by@.roles[i]).name != name@,
    ensures judged(host.env(), r, by@.keys, Some(by@.roles[at].keys), Body::Targets(t.signed@), t@.sigs),
{
    by.verify_role(host, t, name, Ghost(at))
}

// ---- the claim ----

/// What the claim asks of the caller: the datastore is empty, or what is in it was written by this client. (tough writes no
/// file that names a key ID twice, for it accepts none.)
pub open spec fn own_datastore(e: Env, d: Map<Name, Bytes>) -> bool {
    &&& d.contains_key("timestamp.json"@) ==> ((e.timestamp_in)(d["timestamp.json"@]) matches Some(t) ==>
            forall|i: int, j: int| 0 <= i < j < t.sigs.len() ==> (#[trigger] t.sigs[i]).keyid != (#[trigger] t.sigs[j]).keyid)
    &&& d.contains_key("snapshot.json"@) ==> ((e.snapshot_in)(d["snapshot.json"@]) matches Some(t) ==>
            forall|i: int, j: int| 0 <= i < j < t.sigs.len() ==> (#[trigger] t.sigs[i]).keyid != (#[trigger] t.sigs[j]).keyid)
}

proof fn on_disk_says(e: Env, d: Map<Name, Bytes>, s: Client)
    requires super::host::on_disk(e, d, s),
    ensures says(e, d, s),
{
}

/// "Signed" is by that many different keys, each of which has the ID that is calculated from it.
pub open spec fn counts_keys(e: Env) -> bool {
    &&& forall|r: crate::protocol::Tuf::Root, top: Top, body: Body, sigs: Seq<Sig>| #[trigger] signed_for(e, r, top, body, sigs) ==> by_keys(e, r.roles[top], body, sigs)
    &&& forall|by: crate::protocol::Tuf::Delegations, i: int, d: crate::protocol::Tuf::Signed<crate::protocol::Tuf::Targets>| #[trigger] signed_for_delegation(e, by, i, d)
            ==> by_keys(e, by.roles[i].keys, Body::Targets(d.signed), d.sigs)
}

proof fn keys_counted(e: Env)
    ensures counts_keys(e),
{
    hide(signed_for);
    hide(signed_for_delegation);
    hide(by_keys);
    assert forall|r: crate::protocol::Tuf::Root, top: Top, body: Body, sigs: Seq<Sig>| #[trigger] signed_for(e, r, top, body, sigs) implies by_keys(e, r.roles[top], body, sigs) by {
        root_counts_keys(e, r, top, body, sigs);
    }
    assert forall|by: crate::protocol::Tuf::Delegations, i: int, d: crate::protocol::Tuf::Signed<crate::protocol::Tuf::Targets>| #[trigger] signed_for_delegation(e, by, i, d)
        implies by_keys(e, by.roles[i].keys, Body::Targets(d.signed), d.sigs) by { delegation_counts_keys(e, by, i, d); }
}

/// The theorem's premise says this.
proof fn own_tidy(e: Env, d: Map<Name, Bytes>)
    requires own_datastore(e, d),
    ensures super::coupling::tidy(super::host::stored(e, d)),
{
}

/// What `result` says, written out.
proof fn opened<H: Host>(host: H, ops: Seq<Op<H>>, session: Session<H>, dones: Seq<Done>, trace: Seq<Given>, b: Seq<World>)
    requires super::exec_bridge::result(host, ops, session, dones, trace, b),
    ensures
        behavior(super::exec_bridge::cfg_of(host, ops), b), safe(super::exec_bridge::cfg_of(host, ops), b),
        super::host::on_disk(host.env(), session.io.host.disk(), b.last().client), session.io.host.env() == host.env(),
        inputs_in(b.last().acts) == session.io.journal.input@@, msgs(b.last().out) == session.io.journal.output@@,
        session.io.host.heard() == host.heard() + session.io.journal.input@@,
        session.io.host.requests() == host.requests() + asks_in(b.last().acts),
        session.io.host.written() == host.written() + puts_in(b.last().acts),
        answered(host.env(), ops, dones, trace), trace.last().out == session.io.journal.output@@, trace.last().acts == b.last().acts,
{
    hide(behavior);
    hide(safe);
    hide(super::host::on_disk);
    hide(answered);
}

proof fn is_safe(cfg: Cfg, b: Seq<World>)
    requires safe(cfg, b),
    ensures accounted(cfg, b), t1(cfg, b), t2(cfg, b), t3(cfg, b), t4(cfg, b), t5(cfg, b), t6(cfg, b),
{
}

proof fn begun(cfg: Cfg, b: Seq<World>)
    requires behavior(cfg, b),
    ensures b.len() > 0,
{
}

proof fn cfg_is<H: Host>(host: H, ops: Seq<Op<H>>)
    ensures
        super::exec_bridge::cfg_of(host, ops) == (Cfg {
            env: host.env(), shipped: super::client::shipped_in(ops), lax: super::client::lax_in(ops),
            stored: super::host::stored(host.env(), host.disk()),
        }),
        super::exec_bridge::cfg_of(host, ops).env == host.env(),
{
}

proof fn dirs_named<H: Host>(ops: Seq<Op<H>>)
    requires
        forall|k: int| 0 <= k < ops.len() ==> match #[trigger] ops[k] {
            Op::Save(_, d, _) | Op::CacheMetadata(d, _) => H::named(d), Op::Cache(m, t, _, _) => H::named(m) && H::named(t), _ => true },
    ensures forall|k: int| 0 <= k < ops.len() ==> super::client::names_dirs(#[trigger] ops[k]),
{
}

/// The theorem, with its premise about the datastore written out, and what it says of a target that a caller has read.
pub fn claim<H: Host>(host: H, ops: &Vec<Op<H>>) -> (r: (Session<H>, Vec<Done>, Ghost<Seq<Given>>, Ghost<Seq<World>>))
    requires
        own_datastore(host.env(), host.disk()),
        // The host lets the port write in the directories that the program names.
        forall|k: int| 0 <= k < ops@.len() ==> match #[trigger] ops@[k] {
            Op::Save(_, d, _) | Op::CacheMetadata(d, _) => H::named(d), Op::Cache(m, t, _, _) => H::named(m) && H::named(t), _ => true },
    ensures
        ({
            let (session, dones, trace, b) = (r.0, r.1@, r.2@, r.3@);
            let cfg = Cfg {
                env: host.env(), shipped: super::client::shipped_in(ops@), lax: super::client::lax_in(ops@),
                stored: super::host::stored(host.env(), host.disk()),
            };
            &&& behavior(cfg, b) && accounted(cfg, b) && t1(cfg, b) && t2(cfg, b) && t3(cfg, b) && t4(cfg, b) && t5(cfg, b) && t6(cfg, b)
            &&& counts_keys(host.env())
            &&& says(host.env(), session.io.host.disk(), b.last().client) && session.io.host.env() == host.env()
            &&& inputs_in(b.last().acts) == session.io.journal.input@@ && msgs(b.last().out) == session.io.journal.output@@
            &&& session.io.host.heard() == host.heard() + session.io.journal.input@@
            // Each request of the behavior was made of the host, once, and no other was.
            &&& session.io.host.requests() == host.requests() + asks_in(b.last().acts)
            // Each file that the behavior puts into the caller's directories was put there by the host, once, whole or with a failure, and no other was.
            &&& session.io.host.written() == host.written() + puts_in(b.last().acts)
            &&& answered(host.env(), ops@, dones, trace) && trace.last().out == session.io.journal.output@@ && trace.last().acts == b.last().acts
            &&& forall|k: int| 0 <= k < ops@.len() ==> read_right(host.env(), #[trigger] ops@[k], dones[k], b.last().out)
            &&& forall|k: int| 0 <= k < ops@.len() ==> ((#[trigger] dones[k]) is Cached ==> stays(trace[k].acts, trace[k + 1].acts))
        }),
{
    let ghost before = host;
    proof {
        own_tidy(host.env(), host.disk());
        dirs_named(ops@);
        cfg_is(host, ops@);
        keys_counted(host.env());
    }
    let r = theorem_exec_tuf(host, ops);
    proof {
        let cfg = super::exec_bridge::cfg_of(before, ops@);
        opened(before, ops@, r.0, r.1@, r.2@, r.3@);
        is_safe(cfg, r.3@);
        on_disk_says(before.env(), r.0.io.host.disk(), r.3@.last().client);
        told_right(cfg, ops@, r.1@, r.2@, r.3@);
        told_stays(cfg, ops@, r.1@, r.2@, r.3@);
    }
    r
}

// What a cache leaves behind.

/// This action writes a file into one of the caller's directories.
pub open spec fn writes(l: Label) -> bool { l is Save || l is Copied || l is Torn }

/// Both write at one place.
pub open spec fn one_place(l: Label, m: Label) -> bool {
    let place = |l: Label| match l {
        Label::Save(_, _, dir, file, _) => (dir, file), Label::Copied(_, dir, file, _) => (dir, file), Label::Torn(_, dir, file) => (dir, file), _ => arbitrary() };
    writes(l) && writes(m) && place(l) == place(m)
}

/// When a call says that everything is cached, everything is there still. No write failed, so whatever is at a place is whole. No target was
/// written after a metadata file, whatever its name and its directory. And what was written last at the place of a root, or of timestamp.json,
/// snapshot.json or targets.json, is that file. Two other files with one place are not kept apart: the later one is there.
pub open spec fn stays(a: Acts, b: Acts) -> bool {
    &&& forall|i: int| a.len() <= i < b.len() ==> !((#[trigger] b[i]).0 is Torn)
    &&& forall|i: int, j: int| a.len() <= i < j < b.len() && (#[trigger] b[i]).0 is Copied && writes((#[trigger] b[j]).0) ==> b[j].0 is Copied
            && (one_place(b[i].0, b[j].0) && !(b[i].0->Copied_0 is Role) ==> b[j].0->Copied_0 == b[i].0->Copied_0)
}

/// The end of a name.
proof fn ends(p: Name, base: Name)
    ensures (p + base).len() == p.len() + base.len(), forall|i: int| 0 <= i < base.len() ==> (p + base)[p.len() + i] == #[trigger] base[i],
{
}

/// Two of the letters before ".json" tell the names of the top-level files apart: "timestAmP", "snapsHoT", "targEtS" and ".rOoT".
spec fn letters(k: Kind) -> (char, char) { match k { Kind::Timestamp => ('a', 'p'), Kind::Snapshot => ('h', 't'), Kind::Targets => ('e', 's'), _ => ('o', 't') } }

proof fn letters_of(e: Env, y: Cycle, k: Kind)
    requires !(k is Role),
    ensures ({
        let (p, s) = parts_of(y, k);
        let f = copy_name(e, y, k);
        &&& f == p + s && s.len() >= 8 && f.len() == p.len() + s.len() && (f[f.len() - 8], f[f.len() - 6]) == letters(k)
        &&& k matches Kind::Root(n) ==> s.len() == 10 && p == decimal(n)
    }),
{
    reveal_strlit("timestamp.json"); reveal_strlit("snapshot.json"); reveal_strlit("targets.json"); reveal_strlit(".root.json"); reveal_strlit(".");
    let (p, s) = parts_of(y, k);
    let f = copy_name(e, y, k);
    match k {
        Kind::Timestamp => { assert(s.len() == 14 && s[6] == 'a' && s[8] == 'p'); }
        Kind::Snapshot => { assert(s.len() == 13 && s[5] == 'h' && s[7] == 't'); }
        Kind::Targets => { assert(s.len() == 12 && s[4] == 'e' && s[6] == 's'); }
        _ => { assert(s.len() == 10 && s[2] == 'o' && s[4] == 't'); }
    }
    assert(f =~= p + s);
    ends(p, s);
    assert(f[p.len() + (s.len() - 8)] == s[s.len() - 8] && f[p.len() + (s.len() - 6)] == s[s.len() - 6]);
}

/// The top-level files have names of their own.
proof fn tops_differ(e: Env, y: Cycle, k: Kind, l: Kind)
    requires copy_name(e, y, k) == copy_name(e, y, l), !(k is Role), !(l is Role),
    ensures k == l,
{
    hide(parts_of);
    hide(copy_name);
    letters_of(e, y, k);
    letters_of(e, y, l);
    if k is Root {
        assert(l is Root);
        let (f, p, q) = (copy_name(e, y, k), parts_of(y, k).0, parts_of(y, l).0);
        assert(p =~= f.take(p.len() as int) && q =~= f.take(q.len() as int));
        one_number(k->Root_0, l->Root_0);
    }
}

/// The name of a top-level file: what is in front, and the name itself.
spec fn parts_of(y: Cycle, k: Kind) -> (Name, Name) {
    let front = |n: nat| if y.root().consistent { decimal(n) + "."@ } else { Seq::<char>::empty() };
    match k {
        Kind::Timestamp => (Seq::<char>::empty(), "timestamp.json"@),
        Kind::Snapshot => (front(y.snapshot->Some_0.doc.signed.version), "snapshot.json"@),
        Kind::Targets => (front(y.targets->Some_0.doc.signed.version), "targets.json"@),
        Kind::Root(n) => (decimal(n), ".root.json"@),
        Kind::Role(_) => arbitrary(),
    }
}

/// Two numbers are not written in the same way.
proof fn one_number(n: nat, m: nat)
    requires decimal(n) == decimal(m),
    ensures n == m,
    decreases n,
{
    reveal_with_fuel(decimal, 2);
    let (a, b) = (decimal(n), decimal(m));
    assert(a.len() > 0 && a.last() == digit(n % 10) && b.last() == digit(m % 10));
    if n >= 10 && m >= 10 {
        assert(a.drop_last() =~= decimal(n / 10) && b.drop_last() =~= decimal(m / 10));
        one_number(n / 10, m / 10);
    } else if n >= 10 { assert(decimal(n / 10).len() > 0) by { reveal_with_fuel(decimal, 2); } } else if m >= 10 { assert(decimal(m / 10).len() > 0) by { reveal_with_fuel(decimal, 2); } }
}

/// What the names come from is the same.
spec fn same_names(s: Client, t: Client) -> bool {
    s.cycle matches Some(y) && t.cycle matches Some(z) && y.snapshot == z.snapshot && y.targets == z.targets && y.chain == z.chain
}

/// While a call copies, the names of the metadata files stay as they are.
proof fn names_stay(acts: Acts, from: int, i: int, j: int, q: Asked)
    requires
        in_line(acts), 0 <= from <= i <= j < acts.len(), acts[i].1.cycle is Some,
        forall|x: int| from <= x <= j ==> belongs(Part::Cache(q), (#[trigger] acts[x]).0),
    ensures same_names(acts[i].1, acts[j].1),
    decreases j - i,
{
    if i < j {
        names_stay(acts, from, i, j - 1, q);
        assert(acts[j - 1 + 1].1 == effect(acts[j - 1].1, acts[j - 1].0));
        assert(belongs(Part::Cache(q), acts[j - 1].0));
    }
}

/// What comes later in turn is of the same stage or a later one.
proof fn turns_grow(a: Acts, b: Acts, i: int, j: int)
    requires in_turn(a, b, 0), a.len() <= i <= j < b.len(),
    ensures stage(b[i].0) <= stage(b[j].0),
    decreases j - i,
{
    if i < j { turns_grow(a, b, i, j - 1); assert(stage(b[j - 1].0) <= stage(b[j - 1 + 1].0)); }
}

proof fn cache_stays(c: Consts, a: Acts, b: Acts, q: Asked)
    requires
        in_line(b), forall|x: int| 0 <= x < b.len() ==> guard(c, (#[trigger] b[x]).1, b[x].0), done_in_turn(a, b, 0, 2), went(a, b, Part::Cache(q)),
    ensures stays(a, b),
{
    hide(guard);
    hide(effect);
    assert forall|i: int| a.len() <= i < b.len() implies !((#[trigger] b[i]).0 is Torn) by {
        if i + 1 < b.len() { assert(stage(b[i].0) <= stage(b[i + 1].0)); }
    }
    assert forall|i: int, j: int| a.len() <= i < j < b.len() && (#[trigger] b[i]).0 is Copied && writes((#[trigger] b[j]).0) implies b[j].0 is Copied
        && (one_place(b[i].0, b[j].0) && !(b[i].0->Copied_0 is Role) ==> b[j].0->Copied_0 == b[i].0->Copied_0) by {
        turns_grow(a, b, i, j);
        if one_place(b[i].0, b[j].0) && !(b[i].0->Copied_0 is Role) { one_file_each(c, a, b, i, j, q); }
    }
}

/// Two copies with one place, the first of a top-level file, are of one file.
proof fn one_file_each(c: Consts, a: Acts, b: Acts, i: int, j: int, q: Asked)
    requires
        in_line(b), forall|x: int| 0 <= x < b.len() ==> guard(c, (#[trigger] b[x]).1, b[x].0), in_turn(a, b, 0), went(a, b, Part::Cache(q)), a.len() <= i < j < b.len(),
        b[i].0 is Copied, b[j].0 is Copied, one_place(b[i].0, b[j].0), !(b[i].0->Copied_0 is Role),
    ensures b[j].0->Copied_0 == b[i].0->Copied_0,
{
    hide(effect);
    let (k, l) = (b[i].0->Copied_0, b[j].0->Copied_0);
    turns_grow(a, b, i, j);
    assert(guard(c, b[i].1, b[i].0) && guard(c, b[j].1, b[j].0));
    assert(copy_ok(c.env, b[i].1, k, b[i].0->Copied_2, b[i].0->Copied_3) && copy_ok(c.env, b[j].1, l, b[j].0->Copied_2, b[j].0->Copied_3));
    names_stay(b, a.len() as int, i, j, q);
    let (y, z) = (b[i].1.cycle->Some_0, b[j].1.cycle->Some_0);
    assert(y.root() == z.root());
    assert(copy_name(c.env, y, k) == copy_name(c.env, z, k));
    // The roots come last, and no role has the name of another top-level file.
    assert(!(l is Role));
    tops_differ(c.env, z, k, l);
}

proof fn acts_grow<H: Host>(e: Env, ops: Seq<Op<H>>, dones: Seq<Done>, trace: Seq<Given>, i: int, j: int)
    requires answered(e, ops, dones, trace), 0 <= i <= j < trace.len(),
    ensures trace[i].acts.is_prefix_of(trace[j].acts),
    decreases j - i,
{
    if i < j {
        acts_grow(e, ops, dones, trace, i, j - 1);
        let (a, b) = (trace[j - 1].acts, trace[j - 1 + 1].acts);
        assert(super::client::told(e, ops[j - 1], dones[j - 1], trace[j - 1], trace[j - 1 + 1]));
        assert(a.is_prefix_of(b)) by { assert(a =~= a.subrange(0, a.len() as int)); }
        assert(trace[i].acts =~= b.subrange(0, trace[i].acts.len() as int)) by {
            assert forall|x: int| 0 <= x < trace[i].acts.len() implies trace[i].acts[x] == b[x] by { assert(a[x] == trace[i].acts[x]); }
        }
    } else {
        assert(trace[i].acts =~= trace[i].acts.subrange(0, trace[i].acts.len() as int));
    }
}

proof fn told_stays<H: Host>(cfg: Cfg, ops: Seq<Op<H>>, dones: Seq<Done>, trace: Seq<Given>, b: Seq<World>)
    requires answered(cfg.env, ops, dones, trace), b.last().acts == trace.last().acts, behavior(cfg, b), accounted(cfg, b),
    ensures forall|k: int| 0 <= k < ops.len() ==> ((#[trigger] dones[k]) is Cached ==> stays(trace[k].acts, trace[k + 1].acts)),
{
    hide(behavior);
    hide(accounted);
    hide(answered);
    hide(stays);
    begun(cfg, b);
    assert forall|k: int| 0 <= k < ops.len() && (#[trigger] dones[k]) is Cached implies stays(trace[k].acts, trace[k + 1].acts) by { one_stays(cfg, ops, dones, trace, b, k); }
}

proof fn one_stays<H: Host>(cfg: Cfg, ops: Seq<Op<H>>, dones: Seq<Done>, trace: Seq<Given>, b: Seq<World>, k: int)
    requires
        answered(cfg.env, ops, dones, trace), 0 <= k < ops.len(), b.len() > 0, b.last().acts == trace.last().acts, behavior(cfg, b), accounted(cfg, b),
        dones[k] is Cached,
    ensures stays(trace[k].acts, trace[k + 1].acts),
{
    hide(guard);
    hide(effect);
    let (c, acts) = (trace[k + 1].acts, b.last().acts);
    assert(super::client::told(cfg.env, ops[k], dones[k], trace[k], trace[k + 1]));
    acts_grow(cfg.env, ops, dones, trace, k + 1, trace.len() - 1);
    acts_in_line(cfg, b, b.len() - 1);
    assert forall|x: int| 0 <= x < c.len() implies guard(client_consts(cfg), (#[trigger] c[x]).1, c[x].0) by {
        assert(c[x] == b[b.len() - 1].acts[x]);
    }
    assert(in_line(c)) by {
        assert forall|x: int, y: int| 0 <= x && y == x + 1 && y < c.len() implies (#[trigger] c[y]).1 == effect((#[trigger] c[x]).1, c[x].0) by {
            assert(c[x] == acts[x] && c[y] == acts[y]);
        }
    }
    cache_stays(client_consts(cfg), trace[k].acts, c, super::client::asked_of(cfg.env, ops[k], trace[k]));
}

/// The bytes that a read returned are the target's: the first role in the search that lists it describes them, in a state in
/// which the client could say so.
pub open spec fn read_right<H: Host>(e: Env, op: Op<H>, d: Done, out: Seq<(Msg, Client)>) -> bool {
    (op matches Op::Read(raw) && d matches Done::Data(v)) ==> exists|x: int| 0 <= x < out.len()
        && #[trigger] out[x].0 == Msg::Target(TName { raw: op->Read_0@, resolved: resolve(e, op->Read_0@)->Some_0 }, d->Data_0@)
        && target_found(e, out[x].1, TName { raw: op->Read_0@, resolved: resolve(e, op->Read_0@)->Some_0 }, d->Data_0@, None)
}

proof fn out_grows<H: Host>(e: Env, ops: Seq<Op<H>>, dones: Seq<Done>, trace: Seq<Given>, i: int, j: int)
    requires answered(e, ops, dones, trace), 0 <= i <= j < trace.len(),
    ensures trace[i].out.is_prefix_of(trace[j].out),
    decreases j - i,
{
    if i < j {
        out_grows(e, ops, dones, trace, i, j - 1);
        let (a, b) = (trace[j - 1].out, trace[j - 1 + 1].out);
        assert(super::client::told(e, ops[j - 1], dones[j - 1], trace[j - 1], trace[j - 1 + 1]));
        assert(a.is_prefix_of(b)) by { assert(a =~= b.subrange(0, a.len() as int)); }
        assert(trace[i].out =~= b.subrange(0, trace[i].out.len() as int));
    } else {
        assert(trace[i].out =~= trace[i].out.subrange(0, trace[i].out.len() as int));
    }
}

proof fn told_right<H: Host>(cfg: Cfg, ops: Seq<Op<H>>, dones: Seq<Done>, trace: Seq<Given>, b: Seq<World>)
    requires answered(cfg.env, ops, dones, trace), msgs(b.last().out) == trace.last().out, behavior(cfg, b), t5(cfg, b),
    ensures forall|k: int| 0 <= k < ops.len() ==> read_right(cfg.env, #[trigger] ops[k], dones[k], b.last().out),
{
    hide(answered);
    hide(read_right);
    begun(cfg, b);
    assert forall|k: int| 0 <= k < ops.len() implies read_right(cfg.env, #[trigger] ops[k], dones[k], b.last().out) by { one_right(cfg.env, ops, dones, trace, b, k); }
}

proof fn one_right<H: Host>(e: Env, ops: Seq<Op<H>>, dones: Seq<Done>, trace: Seq<Given>, b: Seq<World>, k: int)
    requires
        answered(e, ops, dones, trace), 0 <= k < ops.len(), b.len() > 0, msgs(b.last().out) == trace.last().out,
        forall|j: int, x: int| 0 <= j < b.len() && 0 <= x < b[j].out.len() ==> target_true(e, (#[trigger] b[j].out[x]).0, b[j].out[x].1),
    ensures read_right(e, ops[k], dones[k], b.last().out),
{
    if ops[k] is Read && dones[k] is Data {
        assert(super::client::told(e, ops[k], dones[k], trace[k], trace[k + 1]));
        out_grows(e, ops, dones, trace, k + 1, trace.len() - 1);
        let out = b.last().out;
        let x = trace[k].out.len() as int;
        assert(trace.last().out[x] == trace[k + 1].out[x]);
        assert(msgs(out)[x] == out[x].0);
        assert(b[b.len() - 1].out[x] == out[x]);
    }
}

} // verus!
