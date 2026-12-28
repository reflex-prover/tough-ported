//! What the port asks of its host, and what it relies on: the transport, the datastore directory, the clock, the caller's
//! directories, JSON, SHA-256, signatures, URLs and paths. docs/ghost-log/tuf/host-contract.md has the obligations in words.
//!
//! Every call may fail, and may go on failing: a crash is a host whose calls all fail from some moment on. A call that
//! changes something outside takes the log, whose open segment must allow the change.
use vstd::prelude::*;
use crate::protocol::ghost_log_handle::GLog;
use crate::protocol::Tuf::*;
use crate::protocol::Tuf::client::{Client, Kind, Label, Msg, P, Trouble, Want, asked, copy_name, limit};
use crate::protocol::Tuf::search::Accepted;
use super::coupling::acts_of;
use super::error::TransportErrorKind;
use super::given::{Acts, Put};
use super::schema::{Key, Root, Signed, Snapshot, Targets, Timestamp, TimestampRole};

verus! {

/// What a file of the datastore says, if it is there and well formed.
pub open spec fn file_says<T>(disk: Map<Name, Bytes>, file: Name, parse: spec_fn(Bytes) -> Option<T>) -> Option<T> {
    if disk.contains_key(file) { parse(disk[file]) } else { None }
}

/// `root_of`, as a function of the file.
pub open spec fn roots(e: Env) -> spec_fn(Bytes) -> Option<crate::protocol::Tuf::Signed<crate::protocol::Tuf::Root>> { |b: Bytes| root_of(e, b) }

/// The trusted state a datastore holds.
pub open spec fn stored(e: Env, disk: Map<Name, Bytes>) -> Client {
    Client {
        root: file_says(disk, root_json(), roots(e)),
        timestamp: file_says(disk, timestamp_json(), e.timestamp_in),
        snapshot: file_says(disk, snapshot_json(), e.snapshot_in),
        clock: file_says(disk, time_json(), e.time_in),
        now: None,
        cycle: None,
    }
}

/// The datastore holds the durable part of `s`.
pub open spec fn on_disk(e: Env, disk: Map<Name, Bytes>, s: Client) -> bool { stored(e, disk) == (Client { now: None, cycle: None, ..s }) }

/// The datastore may become `disk`: it then holds what the open segment ends with, or, without one, what the log says.
pub open spec fn may_store(e: Env, disk: Map<Name, Bytes>, log: GLog<P>) -> bool {
    match log.perm() { Some(p) => on_disk(e, disk, p.post), None => on_disk(e, disk, super::coupling::state_of(log)) }
}

/// `file` is where the client keeps `d`, a targets file or the file of a delegated role that it has accepted in this cycle. It never
/// reads these files back.
pub open spec fn accepted_file(e: Env, s: Client, file: Name, d: crate::protocol::Tuf::Signed<crate::protocol::Tuf::Targets>) -> bool {
    s.cycle matches Some(y) && {
        ||| y.targets matches Some(t) && t.doc == d && file == targets_json()
        ||| exists|a: Accepted| #[trigger] y.accepted.contains(a) && a.file.doc == d && file == copy_name(e, y, Kind::Role(a.by.roles[a.i].name))
    }
}

/// The datastore may get these bytes under this name: one of the four files of the trusted state (`may_store`), or an accepted file.
pub open spec fn may_keep(e: Env, log: GLog<P>, file: Name, bytes: Bytes) -> bool {
    super::coupling::kept_file(file) || (targets_of(e, bytes) matches Some(d) && accepted_file(e, super::coupling::state_of(log), file, d))
}

/// The open segment asks for the file at this address. (`Io::at` holds the host to one request for each such segment.)
pub open spec fn may_ask(log: GLog<P>, at: Place) -> bool { log.perm() matches Some(p) && p.label is Ask && p.label->Ask_1 == at }

/// Action `n` is the request for `w` that waits for its answer. For a metadata file it is the last thing that the client did; for a target
/// it is one of this cycle, for several may be on their way.
pub open spec fn asked_at(a: Acts, n: int, w: Want) -> bool {
    &&& 0 <= n < a.len() && (a[n].0 matches Label::Ask(v, _) && v == w)
    &&& if w is Target { forall|i: int| n < i < a.len() ==> !((#[trigger] a[i]).0 is Restart) } else { n == a.len() - 1 }
}

/// The client waits for the file `w`, and asked for it with action `n` of the log. So what comes in answers the request that the log
/// has, and not one of an earlier load.
pub open spec fn awaits(log: GLog<P>, w: Want, n: int) -> bool {
    log.perm() is None && (super::coupling::state_of(log).cycle matches Some(y) && asked(y, w)) && asked_at(acts_of(log.start(), log@), n, w)
}

/// What has come of the file is not longer than the file may be. The client reads on only then: however much a server sends, one part
/// after the limit is the last (§5.3.3 "up to some ... number of bytes").
pub open spec fn may_take(log: GLog<P>, w: Want, n: int, got: Bytes) -> bool {
    awaits(log, w, n) && got.len() <= limit(super::coupling::state_of(log).cycle->Some_0, w)
}

/// The open segment puts a target with these bytes at `path`, which is a file of `dir`.
pub open spec fn may_save(log: GLog<P>, path: Place, dir: Place, bytes: Bytes) -> bool {
    log.perm() matches Some(p) && p.sends.len() == 1 && p.sends[0] is Saved && {
        let file = p.sends[0]->Saved_2;
        path == dir.push(file) && p.sends[0] == Msg::Saved(p.sends[0]->Saved_0, dir, file, bytes)
    }
}

/// The open segment puts a copy with these bytes at `path`.
pub open spec fn may_copy(log: GLog<P>, path: Place, bytes: Bytes) -> bool {
    log.perm() matches Some(p) && p.sends.len() == 1 && p.sends[0] is Copy && {
        let (dir, file) = (p.sends[0]->Copy_1, p.sends[0]->Copy_2);
        path == dir.push(file) && p.sends[0] == Msg::Copy(p.sends[0]->Copy_0, dir, file, bytes)
    }
}

/// The same failure, in the words of the specification.
pub open spec fn trouble(k: TransportErrorKind) -> Trouble {
    match k { TransportErrorKind::UnsupportedUrlScheme => Trouble::Scheme, TransportErrorKind::FileNotFound => Trouble::NotFound, TransportErrorKind::Other => Trouble::Other }
}

/// How the port knows where a file of the caller's goes: `parent` is its directory, `real` is `parent` with every link followed,
/// and `real_out` is the caller's directory `out` with every link followed.
pub struct Way<Path> { pub parent: Path, pub real: Path, pub out: Path, pub real_out: Path }

pub open spec fn as_doc<T: View>(r: Option<Signed<T>>) -> Option<crate::protocol::Tuf::Signed<T::V>> {
    match r { Some(d) => Some(d@), None => None }
}

/// No role below this one is loaded.
pub open spec fn bare(t: Targets) -> bool {
    t.delegations matches Some(d) ==> forall|i: int| 0 <= i < d.roles@.len() ==> (#[trigger] d.roles@[i]).targets is None
}

pub trait Host: Sized {
    /// A download: what it has given so far.
    type Stream: View<V = Bytes>;
    /// A SHA-256 computation: what went into it.
    type Digest: View<V = Bytes>;
    /// An address: the one the application gave, and the names joined to it.
    type Url: View<V = Place>;
    /// A path as the names that were joined to make it.
    type Path: View<V = Seq<Name>>;
    /// A temporary file: what is in it.
    type Temp: View<V = Bytes>;

    spec fn env(&self) -> Env;
    /// The files of the datastore directory. Nobody else writes there.
    spec fn disk(&self) -> Map<Name, Bytes>;
    /// Everything that has come in: each reading of the clock, each complete file, each failure of a download, and what the client
    /// has of a file when it stops the download.
    spec fn heard(&self) -> Seq<Msg>;
    /// The addresses of the files that the client asked for, in order.
    spec fn requests(&self) -> Seq<Place>;
    /// Every file that the client has put into the caller's directories, in order: its place, and what is in it. `None`: the writing
    /// failed, and a part of the file may be there.
    spec fn written(&self) -> Seq<Put>;
    /// The number of the action that asked for this download (`acts_of`).
    spec fn request_of(stream: Self::Stream) -> int;
    /// The download has not ended, broken off or been stopped.
    spec fn under_way(stream: Self::Stream) -> bool;
    /// `end` is `path` with every link followed.
    spec fn leads_to(path: Self::Path, end: Self::Path) -> bool;
    /// `path` is `base` or below it, by their texts.
    spec fn inside(path: Self::Path, base: Self::Path) -> bool;
    /// `dir` is the directory of `path`.
    spec fn parent_of(path: Self::Path, dir: Self::Path) -> bool;
    /// `path` is `dir` with this name joined to it.
    spec fn joined(dir: Self::Path, name: Name, path: Self::Path) -> bool;
    /// The caller named this directory. Only there and below it does the client make directories and files for the caller.
    spec fn named(path: Self::Path) -> bool;
    /// The client found, or made, a directory there.
    spec fn is_there(path: Self::Path) -> bool;
    /// The client looked, and there was no directory. (At another time there may have been one.)
    spec fn no_dir(path: Self::Path) -> bool;
    /// The temporary file is in the directory `dir`, so that putting it at a place there is one step.
    spec fn lies_in(temp: Self::Temp, dir: Self::Path) -> bool;
    /// The address ends with a slash. A name joined to one that does not would take the place of its last part.
    spec fn slashed(url: Self::Url) -> bool;
    /// The address is what came of joining a name to one, and nothing was put behind the name.
    spec fn as_joined(url: Self::Url) -> bool;

    // JSON (§4.2.1). Nothing is said of the key IDs in a file: the port checks them (schema/de.rs).
    fn root_from(&self, bytes: &Vec<u8>) -> (r: Option<Signed<Root>>)
        ensures as_doc(r) == (self.env().root_in)(bytes@);
    fn timestamp_from(&self, bytes: &Vec<u8>) -> (r: Option<Signed<TimestampRole>>)
        ensures as_doc(r) == (self.env().timestamp_in)(bytes@);
    fn snapshot_from(&self, bytes: &Vec<u8>) -> (r: Option<Signed<Snapshot>>)
        ensures as_doc(r) == (self.env().snapshot_in)(bytes@);
    fn targets_from(&self, bytes: &Vec<u8>) -> (r: Option<Signed<Targets>>)
        ensures as_doc(r) == (self.env().targets_in)(bytes@), r matches Some(t) ==> bare(t.signed);
    fn time_from(&self, bytes: &Vec<u8>) -> (r: Option<Timestamp>)
        ensures match r { Some(t) => (self.env().time_in)(bytes@) == Some(t as int), None => (self.env().time_in)(bytes@) is None };
    fn root_to(&self, doc: &Signed<Root>) -> (r: Option<Vec<u8>>)
        ensures r matches Some(b) ==> (self.env().root_in)(b@) == Some(doc@), r is None ==> self.env().fails.contains(Call::Serialize);
    fn timestamp_to(&self, doc: &Signed<TimestampRole>) -> (r: Option<Vec<u8>>)
        ensures r matches Some(b) ==> (self.env().timestamp_in)(b@) == Some(doc@), r is None ==> self.env().fails.contains(Call::Serialize);
    fn snapshot_to(&self, doc: &Signed<Snapshot>) -> (r: Option<Vec<u8>>)
        ensures r matches Some(b) ==> (self.env().snapshot_in)(b@) == Some(doc@), r is None ==> self.env().fails.contains(Call::Serialize);
    fn targets_to(&self, doc: &Signed<Targets>) -> (r: Option<Vec<u8>>)
        ensures r matches Some(b) ==> (self.env().targets_in)(b@) == Some(doc@), r is None ==> self.env().fails.contains(Call::Serialize);
    fn time_to(&self, time: Timestamp) -> (r: Option<Vec<u8>>)
        ensures r matches Some(b) ==> (self.env().time_in)(b@) == Some(time as int), r is None ==> self.env().fails.contains(Call::Serialize);
    fn canonical_root(&self, doc: &Root) -> (r: Option<Vec<u8>>)
        ensures r matches Some(b) ==> b@ == (self.env().canonical)(Body::Root(doc@)), r is None ==> self.env().fails.contains(Call::Canonical(Body::Root(doc@)));
    fn canonical_timestamp(&self, doc: &TimestampRole) -> (r: Option<Vec<u8>>)
        ensures r matches Some(b) ==> b@ == (self.env().canonical)(Body::Timestamp(doc@)), r is None ==> self.env().fails.contains(Call::Canonical(Body::Timestamp(doc@)));
    fn canonical_snapshot(&self, doc: &Snapshot) -> (r: Option<Vec<u8>>)
        ensures r matches Some(b) ==> b@ == (self.env().canonical)(Body::Snapshot(doc@)), r is None ==> self.env().fails.contains(Call::Canonical(Body::Snapshot(doc@)));
    fn canonical_targets(&self, doc: &Targets) -> (r: Option<Vec<u8>>)
        ensures r matches Some(b) ==> b@ == (self.env().canonical)(Body::Targets(doc@)), r is None ==> self.env().fails.contains(Call::Canonical(Body::Targets(doc@)));

    // cryptography
    fn verify(&self, key: &Key, data: &Vec<u8>, sig: &Vec<u8>) -> (r: bool)
        ensures r == (self.env().verifies)(key@, data@, sig@);
    fn digest_new(&self) -> (r: Self::Digest)
        ensures r@ == Seq::<u8>::empty();
    fn digest_update(&self, d: &mut Self::Digest, bytes: &Vec<u8>)
        ensures d@ == old(d)@ + bytes@;
    fn digest_finish(&self, d: &Self::Digest) -> (r: Vec<u8>)
        ensures r@ == (self.env().sha256)(d@);
    /// `hex::encode`
    fn hex(&self, bytes: &Vec<u8>) -> (r: String)
        ensures r@ == (self.env().hex)(bytes@);

    // names
    /// Whether the glob matches; with `literal_separator`, a wildcard does not match `/`.
    fn glob_match(&self, pattern: &str, literal_separator: bool, path: &str) -> (r: bool)
        ensures literal_separator ==> r == (self.env().glob)(pattern@, path@);
    /// The hex SHA-256 digest of a path.
    fn path_digest(&self, path: &str) -> (r: String)
        ensures r@ == (self.env().path_digest)(path@);
    /// `encode_filename`: percent-encoding of everything but letters, digits and `_.-~`.
    fn encode_filename(&self, name: &str) -> (r: String)
        ensures r@ == (self.env().encode)(name@);
    /// `UnixPath::new("/").join(name).normalize()`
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
    /// Replaces the file as a whole: after a failure it holds what it held, or `bytes`.
    fn replace(&mut self, file: &str, bytes: Vec<u8>, Tracked(log): Tracked<&GLog<P>>) -> (r: core::result::Result<(), ()>)
        requires may_store(old(self).env(), old(self).disk().insert(file@, bytes@), *log), may_keep(old(self).env(), *log, file@, bytes@),
        ensures
            self.env() == old(self).env(),
            self.heard() == old(self).heard(), self.requests() == old(self).requests(), self.written() == old(self).written(),
            r is Ok ==> self.disk() == old(self).disk().insert(file@, bytes@), r is Err ==> self.env().fails.contains(Call::Write),
            self.disk() == old(self).disk() || self.disk() == old(self).disk().insert(file@, bytes@);
    fn remove(&mut self, file: &str, Tracked(log): Tracked<&GLog<P>>) -> (r: core::result::Result<(), ()>)
        requires may_store(old(self).env(), old(self).disk().remove(file@), *log),
        ensures
            self.env() == old(self).env(),
            self.heard() == old(self).heard(), self.requests() == old(self).requests(), self.written() == old(self).written(),
            r is Ok ==> self.disk() == old(self).disk().remove(file@), r is Err ==> self.env().fails.contains(Call::Delete),
            self.disk() == old(self).disk() || self.disk() == old(self).disk().remove(file@);

    // the transport
    fn url_join(&self, base: &Self::Url, path: &str) -> (r: Option<Self::Url>)
        requires Self::slashed(*base),
        ensures match r { Some(u) => u@ == base@.push(path@) && Self::as_joined(u), None => self.env().fails.contains(Call::Join(base@.push(path@))) };
    fn url_ends_with_slash(&self, url: &Self::Url) -> (r: bool)
        ensures r == Self::slashed(*url);
    /// Only for an address that has none: a second slash makes another address. The view does not say whether there is one, and `as_joined` is not
    /// said of what comes back.
    fn url_push_slash(&self, url: &Self::Url) -> (r: Option<Self::Url>)
        requires !Self::slashed(*url),
        ensures match r { Some(u) => u@ == url@ && Self::slashed(u), None => self.env().fails.contains(Call::Slash(url@)) };
    fn url_starts_with(&self, url: &Self::Url, base: &Self::Url) -> (r: bool)
        ensures r == (self.env().below)(url@, base@);
    fn url_clone(&self, url: &Self::Url) -> (r: Self::Url)
        ensures r@ == url@, Self::slashed(r) == Self::slashed(*url), Self::as_joined(r) == Self::as_joined(*url);
    /// Asks for a file. Nothing is asked for that the log does not say.
    fn fetch(&mut self, url: &Self::Url, Tracked(log): Tracked<&GLog<P>>) -> (r: core::result::Result<Self::Stream, TransportErrorKind>)
        requires may_ask(*log, url@), Self::as_joined(*url),
        ensures
            self.env() == old(self).env(), self.disk() == old(self).disk(), self.requests() == old(self).requests().push(url@), self.written() == old(self).written(),
            match r {
                Ok(s) => s@ == Seq::<u8>::empty() && self.heard() == old(self).heard()
                    && Self::under_way(s) && Self::request_of(s) == acts_of(log.start(), log@).len(),
                Err(k) => self.heard() == old(self).heard().push(Msg::Failed(false, trouble(k))),
            };
    /// The next part of a download, `None` at its end. A part is not empty.
    fn next(&mut self, stream: &mut Self::Stream, Ghost(want): Ghost<Want>, Tracked(log): Tracked<&GLog<P>>) -> (r: Option<core::result::Result<Vec<u8>, TransportErrorKind>>)
        requires may_take(*log, want, Self::request_of(*old(stream)), old(stream)@), Self::under_way(*old(stream)),
        ensures
            self.env() == old(self).env(), self.disk() == old(self).disk(), self.requests() == old(self).requests(), self.written() == old(self).written(),
            Self::request_of(*stream) == Self::request_of(*old(stream)), r matches Some(Ok(_)) ==> Self::under_way(*stream),
            match r {
                Some(Ok(b)) => stream@ == old(stream)@ + b@ && b@.len() > 0 && self.heard() == old(self).heard(),
                Some(Err(k)) => self.heard() == old(self).heard().push(Msg::Failed(true, trouble(k))),
                None => stream@ == old(stream)@ && self.heard() == old(self).heard().push(Msg::Data(stream@)),
            };
    /// The client takes no more of a download.
    fn stop(&mut self, stream: &mut Self::Stream, Ghost(want): Ghost<Want>, Tracked(log): Tracked<&GLog<P>>)
        requires awaits(*log, want, Self::request_of(*old(stream))), Self::under_way(*old(stream)),
        ensures self.env() == old(self).env(), self.disk() == old(self).disk(), self.requests() == old(self).requests(), self.written() == old(self).written(), stream@ == old(stream)@, self.heard() == old(self).heard().push(Msg::Part(stream@));

    // the caller's directories
    /// The path with every link followed. It is another name of the same place.
    fn canonicalize(&mut self, path: &Self::Path) -> (r: core::result::Result<Self::Path, ()>)
        ensures
            self.env() == old(self).env(), self.disk() == old(self).disk(), self.heard() == old(self).heard(), self.requests() == old(self).requests(), self.written() == old(self).written(),
            match r { Ok(p) => p@ == path@ && Self::leads_to(*path, p) && (Self::is_there(*path) ==> Self::is_there(p)) && (Self::named(*path) ==> Self::named(p)), Err(_) => self.env().fails.contains(if Self::is_there(*path) { Call::Canonicalize } else { Call::Outdir }) };
    fn is_dir(&mut self, path: &Self::Path) -> (r: bool)
        ensures self.env() == old(self).env(), self.disk() == old(self).disk(), self.heard() == old(self).heard(), self.requests() == old(self).requests(), self.written() == old(self).written(),
            if r { Self::is_there(*path) } else { Self::no_dir(*path) };
    fn create_dir_all(&mut self, path: &Self::Path, Ghost(base): Ghost<Self::Path>) -> (r: core::result::Result<(), ()>)
        requires Self::named(base), *path == base || Self::inside(*path, base),
        ensures self.env() == old(self).env(), self.disk() == old(self).disk(), self.heard() == old(self).heard(), self.requests() == old(self).requests(), self.written() == old(self).written(),
            if r is Ok { Self::is_there(*path) } else { self.env().fails.contains(Call::CreateDir) };
    fn path_join(&self, path: &Self::Path, name: &str) -> (r: Self::Path)
        ensures r@ == path@.push(name@), Self::joined(*path, name@, r);
    fn path_parent(&self, path: &Self::Path) -> (r: Option<Self::Path>)
        ensures match r { Some(d) => Self::parent_of(*path, d), None => forall|d: Self::Path| !#[trigger] Self::parent_of(*path, d) };
    fn path_starts_with(&self, path: &Self::Path, base: &Self::Path) -> (r: bool)
        ensures r == Self::inside(*path, *base);
    fn temp_in(&mut self, dir: &Self::Path, Ghost(base): Ghost<Self::Path>) -> (r: core::result::Result<Self::Temp, ()>)
        requires Self::is_there(*dir), Self::named(base), Self::inside(*dir, base),
        ensures self.env() == old(self).env(), self.disk() == old(self).disk(), self.heard() == old(self).heard(), self.requests() == old(self).requests(), self.written() == old(self).written(),
            match r { Ok(t) => t@ == Seq::<u8>::empty() && Self::lies_in(t, *dir), Err(_) => self.env().fails.contains(Call::Temp) };
    fn temp_write(&mut self, temp: &mut Self::Temp, bytes: &Vec<u8>) -> (r: core::result::Result<(), ()>)
        ensures self.env() == old(self).env(), self.disk() == old(self).disk(), self.heard() == old(self).heard(), self.requests() == old(self).requests(), self.written() == old(self).written(),
            forall|d: Self::Path| Self::lies_in(*old(temp), d) ==> #[trigger] Self::lies_in(*temp, d),
            if r is Ok { temp@ == old(temp)@ + bytes@ } else { self.env().fails.contains(Call::WriteTemp) };
    /// Puts the temporary file in its place as a whole, or fails and leaves the place as it was. The place is in the caller's
    /// directory or below it, also when every link is followed. It is the file's name joined to that directory, and not where a link leads that is
    /// there already: the link is replaced, and not the file behind it.
    fn persist(&mut self, temp: Self::Temp, path: &Self::Path, Ghost(way): Ghost<Way<Self::Path>>, Tracked(log): Tracked<&GLog<P>>)
        -> (r: core::result::Result<(), ()>)
        requires
            may_save(*log, path@, way.out@, temp@), Self::joined(way.out, path@.last(), *path), Self::parent_of(*path, way.parent), Self::leads_to(way.parent, way.real),
            Self::leads_to(way.out, way.real_out), Self::inside(way.real, way.real_out), Self::is_there(way.real_out), Self::named(way.out), Self::lies_in(temp, way.real),
        ensures self.env() == old(self).env(), self.disk() == old(self).disk(), self.heard() == old(self).heard(), self.requests() == old(self).requests(),
            match r { Ok(_) => self.written() == old(self).written().push((path@, Some(temp@))), Err(_) => self.written() == old(self).written() && self.env().fails.contains(Call::Persist) };
    /// Creates the file with these bytes, in the directory `dir`. After a failure it may hold a part of them.
    fn write_file(&mut self, path: &Self::Path, bytes: &Vec<u8>, Ghost(dir): Ghost<Self::Path>, Tracked(log): Tracked<&GLog<P>>) -> (r: core::result::Result<(), ()>)
        requires may_copy(*log, path@, bytes@), path@ == dir@.push(path@.last()), Self::joined(dir, path@.last(), *path), Self::is_there(dir), Self::named(dir),
        ensures self.env() == old(self).env(), self.disk() == old(self).disk(), self.heard() == old(self).heard(), self.requests() == old(self).requests(),
            self.written() == old(self).written().push((path@, match r { Ok(_) => Some(bytes@), Err(_) => None })), r is Err ==> self.env().fails.contains(Call::WriteFile);
}

} // verus!
