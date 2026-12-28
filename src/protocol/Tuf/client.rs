//! The client as a machine over its trusted state, and the other side of the wire.
//!
//! Durable: what the client trusts between update cycles (§5: "MUST write the file to non-volatile storage"). Volatile:
//! the update cycle under way, lost in a crash. A document is accepted into the cycle first and becomes the trusted one
//! when it is written; nothing further is accepted before that. The client asks for one metadata file at a time, and what
//! it does with the answer either takes the cycle on or ends it.
use vstd::prelude::*;
use crate::protocol::ghost_log_core::{Entry, LogProtocol};
use crate::protocol::ghost_log_local::LocalInv;
use super::*;
use super::search::*;

verus! {

// ---------------------------------------------------------------
// State
// ---------------------------------------------------------------

/// What the application asks of a load.
pub struct Plan {
    /// Whether expired metadata is refused. TUF has no other mode; tough's API has (ExpirationEnforcement::Unsafe).
    pub enforce: bool,
    /// Where the repository keeps its metadata, and where its targets.
    pub metadata: Place,
    pub targets: Place,
    /// The most octets to take of a file whose length nothing says (§5.3.3, §5.4.1, §5.5.1, §5.6.1).
    pub max_root: nat,
    pub max_timestamp: nat,
    pub max_snapshot: nat,
    pub max_targets: nat,
    /// The most new roots to go through (§5.3.3).
    pub max_updates: nat,
}

/// One update cycle.
pub struct Cycle {
    pub plan: Plan,
    /// §5.1: the fixed update start time.
    pub start: Time,
    /// The root trusted when the cycle began.
    pub base: Root,
    /// The root the cycle begins with, then every root accepted after it.
    pub chain: Seq<File<Root>>,
    /// The metadata file that the client has asked for and has no answer about yet.
    pub waiting: Option<Want>,
    /// The client has asked for the root after the last one of `chain`, and it is not available.
    pub newest: bool,
    /// The root update is done (§5.3 complete).
    pub fixed: bool,
    pub timestamp: Option<File<Listing>>,
    pub snapshot: Option<File<Listing>>,
    pub targets: Option<File<Targets>>,
    pub accepted: Set<Accepted>,
    /// The delegated roles, once all are loaded.
    pub tree: Option<Node>,
    /// The targets the client has looked up and may ask for.
    pub opened: Set<(TName, Info)>,
    /// Roots older than the first of `chain`, fetched only to be copied.
    pub older: Seq<File<Root>>,
}

pub struct Client {
    pub root: Option<Signed<Root>>,
    pub timestamp: Option<Signed<Listing>>,
    pub snapshot: Option<Signed<Listing>>,
    /// The latest time the client has seen.
    pub clock: Option<Time>,
    /// The last reading of the clock, as long as nothing has relied on it.
    pub now: Option<Time>,
    pub cycle: Option<Cycle>,
}

impl Cycle {
    /// The current root.
    pub open spec fn root(self) -> Root { self.chain.last().doc.signed }
}

pub open spec fn blank() -> Client { Client { root: None, timestamp: None, snapshot: None, clock: None, now: None, cycle: None } }

// ---------------------------------------------------------------
// Messages and actions
// ---------------------------------------------------------------

/// Which metadata file a copy is of.
pub enum Kind { Timestamp, Snapshot, Targets, Role(Name), Root(nat) }

/// Why a download failed.
pub enum Trouble { Scheme, NotFound, Other }

pub enum Msg {
    /// A file from the repository or from whoever stands between: any bytes.
    Data(Bytes),
    /// The first part of a file of which the client takes no more.
    Part(Bytes),
    /// A download failed. `true`: after it had begun.
    Failed(bool, Trouble),
    /// A reading of the clock: any time.
    Now(Time),
    /// A target handed to the caller: complete, and no error reported.
    Target(TName, Bytes),
    /// A target written to a file: the directory the caller named, and the name in it.
    Saved(TName, Place, Name, Bytes),
    /// The caller is told that there is no such target.
    Absent(TName),
    /// A metadata file written to a directory for others to load.
    Copy(Kind, Place, Name, Bytes),
}

/// What comes in.
pub open spec fn incoming(m: Msg) -> bool { m is Data || m is Part || m is Failed || m is Now }

/// What the client asks for, and is then waiting for.
pub enum Want { Root, Timestamp, Snapshot, Targets, Role(Delegations, int), OlderRoot(Signed<Root>), Target(TName, Info) }

/// Why a file is refused.
pub enum Reason {
    /// It is not a document of the kind asked for.
    Malformed,
    /// It does not have the listed hash.
    Hash,
    /// It does not have the listed version.
    Version,
    /// Too few signatures, or a key ID twice.
    Signatures,
    /// Its version is lower than the trusted one. A root: it is not the next version.
    Older,
    /// It lists an older version of a file than the trusted one does.
    OlderEntry,
    /// It does not list a file that the trusted one lists.
    LostEntry,
    /// A timestamp that does not list exactly one file.
    Entries,
    /// The file it must list is not there.
    NoEntry,
    Expired,
    /// The client could not finish with it: this call to its own machine failed.
    Host(Call),
}

pub enum Label {
    // the other side
    Publish(Msg),
    // durable: one write each
    /// The clock is read, and the time stored.
    Clock(Time),
    KeepRoot, KeepTimestamp, KeepSnapshot, DropTimestamp, DropSnapshot,
    /// A reading of the clock is not used: it is earlier than the last one, or this call to the host failed.
    Unused(Time, Option<Call>),
    // asking for a file
    /// The client asks for the file at this address.
    Ask(Want, Place),
    /// There is no such file, or the download failed. `true`: after it had begun.
    NoFile(Want, bool, Trouble),
    /// The file is longer than it may be. The client has these octets and takes no more.
    Cut(Want, Bytes),
    /// The file is refused.
    Discard(Want, Bytes, Reason),
    // the cycle
    /// The client starts over: after a crash, or because its caller asks.
    Restart,
    /// The cycle begins with this root. `true`: it is the trusted one; else it came with the application.
    Begin(File<Root>, bool, Plan),
    /// There is no root to begin with: this file that came with the application is no good, or (`None`) the trusted root is not.
    NoRoot(Option<Bytes>, Reason),
    NewRoot(File<Root>), RootDone,
    /// The last root has expired.
    Frozen,
    /// There may be no more root to ask for: the client has gone through as many new ones as it may, or there is no version after the last one's. The
    /// load is over (`source: code`, `may_go_on`).
    Enough,
    NewTimestamp(File<Listing>), NewSnapshot(File<Listing>), NewTargets(File<Targets>),
    NewRole(Accepted),
    /// The file of a delegated role has the name of a top-level one.
    Reserved(Delegations, int),
    /// A role lists a target that is not delegated to it.
    Misplaced(TName),
    /// Everything is loaded: the tree of roles, and the root.
    Loaded(Node, Root),
    // what the caller gets
    /// The metadata has expired by now.
    Stale(Time),
    Open(TName, Info), NotFound(TName),
    /// The search does not find the target. The caller gets another error than `Absent`.
    Missing(TName),
    Deliver(TName, Info, Bytes), Save(TName, Info, Place, Name, Bytes),
    /// A root older than the first of the chain, and the next newer one, which signs for it.
    OlderRoot(Signed<Root>, File<Root>), Copied(Kind, Place, Name, Bytes),
    /// A copy could not be written; a part of it may be there.
    Torn(Kind, Place, Name),
}

pub struct Consts {
    pub env: Env,
    /// The repository, the network and everybody on it, and the clock.
    pub server: bool,
    /// The files the application ships as trusted roots.
    pub shipped: Set<Bytes>,
    /// The application asks for expired metadata to be accepted (`ExpirationEnforcement::Unsafe`), in some cycle.
    pub lax: bool,
}

// ---------------------------------------------------------------
// Asking for files
// ---------------------------------------------------------------

/// "If consistent snapshots are not used ..., then the filename ... is of the fixed form FILENAME.EXT ... Otherwise, the filename is
/// of the form VERSION_NUMBER.FILENAME.EXT" (§5.5.1, §5.6.1).
pub open spec fn versioned(y: Cycle, n: nat, file: Name) -> Name { if y.root().consistent { decimal(n) + "."@ + file } else { file } }

/// §5.3.3: "of the fixed form VERSION_NUMBER.FILENAME.EXT (e.g., 42.root.json)".
pub open spec fn root_file(n: nat) -> Name { decimal(n) + ".root.json"@ }

/// §5.7.3: "HASH.FILENAME.EXT" with consistent snapshots, in the directory of the target path.
pub open spec fn target_file(e: Env, y: Cycle, name: TName, i: Info) -> Name {
    if y.root().consistent { with_digest(e, i.sha256, name.resolved) } else { name.resolved }
}

/// What the file above says of the file asked for.
pub open spec fn listed_meta(y: Cycle, w: Want) -> Option<Meta> {
    match w {
        Want::Snapshot => Some(y.timestamp->Some_0.doc.signed.meta[snapshot_json()]),
        Want::Targets => Some(y.snapshot->Some_0.doc.signed.meta[targets_json()]),
        Want::Role(by, i) => Some(y.snapshot->Some_0.doc.signed.meta[role_json(by.roles[i].name)]),
        _ => None,
    }
}

/// Where the file is.
pub open spec fn address(e: Env, y: Cycle, w: Want) -> Place {
    match w {
        Want::Root => y.plan.metadata.push(root_file(y.root().version + 1)),
        Want::Timestamp => y.plan.metadata.push(timestamp_json()),
        Want::Snapshot => y.plan.metadata.push(versioned(y, listed_meta(y, w)->Some_0.version, snapshot_json())),
        Want::Targets => y.plan.metadata.push(versioned(y, listed_meta(y, w)->Some_0.version, targets_json())),
        Want::Role(by, i) => y.plan.metadata.push(versioned(y, listed_meta(y, w)->Some_0.version, (e.encode)(by.roles[i].name) + ".json"@)),
        Want::OlderRoot(next) => y.plan.metadata.push(root_file((next.signed.version - 1) as nat)),
        Want::Target(name, i) => y.plan.targets.push(target_file(e, y, name, i)),
    }
}

/// How long the file may be: "either the number of bytes specified in the ... metadata file, or some ... number of bytes".
pub open spec fn limit(y: Cycle, w: Want) -> nat {
    let or = |max: nat| match listed_meta(y, w) { Some(m) => match m.length { Some(n) => n, None => max }, None => max };
    match w {
        Want::Root | Want::OlderRoot(_) => y.plan.max_root,
        Want::Timestamp => y.plan.max_timestamp,
        Want::Snapshot => or(y.plan.max_snapshot),
        Want::Targets | Want::Role(..) => or(y.plan.max_targets),
        Want::Target(_, i) => i.length,
    }
}

/// The hash that the file must have, if one is listed.
pub open spec fn hash_wanted(y: Cycle, w: Want) -> Option<Hash> {
    match w {
        Want::Snapshot | Want::Targets | Want::Role(..) => listed_meta(y, w)->Some_0.sha256,
        Want::Target(_, i) => Some(i.sha256),
        _ => None,
    }
}

/// The last version number there is (tough counts in 64 bits, `source: code`).
pub open spec fn last_version() -> nat { 0xffff_ffff_ffff_ffff }

/// The client may ask for one more root. If it may not, the load ends with an error (`source: code`). TUF has it go on with the last root then, §5.3.3: "or we
/// have downloaded more than Y number of root metadata files (because the exact number is as yet unknown), then go to step 5.3.10".
pub open spec fn may_go_on(y: Cycle) -> bool { y.chain.len() - 1 < y.plan.max_updates && y.root().version < last_version() }

/// It is time to ask for the file.
pub open spec fn due(e: Env, s: Client, w: Want) -> bool {
    s.cycle matches Some(y) && match w {
        Want::Root => !y.fixed && !y.newest && (y.chain.len() == 1 || s.root == Some(y.chain.last().doc)) && may_go_on(y),
        Want::Timestamp => y.fixed && y.timestamp is None,
        Want::Snapshot => y.snapshot is None && (y.timestamp matches Some(ts) && s.timestamp == Some(ts.doc)),
        Want::Targets => y.targets is None && (y.snapshot matches Some(sn) && s.snapshot == Some(sn.doc)),
        Want::Role(by, i) => y.tree is None && y.targets is Some && delegates(y, by) && 0 <= i < by.roles.len()
            && (y.snapshot matches Some(sn) && sn.doc.signed.meta.contains_key(role_json(by.roles[i].name))) && !reserved((e.encode)(by.roles[i].name)),
        Want::OlderRoot(next) => y.tree is Some && known_newer(y, y.older.len() as int, next) && next.signed.version > 1,
        Want::Target(name, i) => y.opened.contains((name, i)),
    }
}

/// The client may ask for the file at this address. That of a target must stay below the one that the application gave.
pub open spec fn can_ask(e: Env, s: Client, w: Want, at: Place) -> bool {
    s.cycle matches Some(y) && y.waiting is None && due(e, s, w) && at == address(e, y, w) && (w is Target ==> (e.below)(at, y.plan.targets))
}

/// The client has asked for the file. Several targets may be on their way at once.
pub open spec fn asked(y: Cycle, w: Want) -> bool { match w { Want::Target(name, i) => y.opened.contains((name, i)), _ => y.waiting == Some(w) } }

/// "If this file is not available": the request itself got no file, or the answer is that it is not there. TUF does not say which
/// failures count (`source: code`); a download that breaks off does not.
pub open spec fn missing(begun: bool, why: Trouble) -> bool { !begun || why is NotFound }

/// These file names are not for delegated roles.
pub open spec fn reserved(file: Name) -> bool {
    file == "root"@ || file == "timestamp"@ || file == "snapshot"@ || file == "targets"@ || file == "latest_known_time"@
}

// ---------------------------------------------------------------
// Guards
// ---------------------------------------------------------------

/// "The expiration timestamp ... MUST be higher than the fixed update start time" (§5.3.10, §5.4.4, §5.5.6, §5.6.5).
pub open spec fn fresh(y: Cycle, expires: Time) -> bool { y.plan.enforce ==> y.start < expires }

/// The stored timestamp still counts: it is signed as the current root requires.
pub open spec fn trusted_timestamp(e: Env, r: Root, t: Option<Signed<Listing>>) -> Option<Listing> {
    match t {
        Some(o) => if signed_for(e, r, Top::Timestamp, Body::Timestamp(o.signed), o.sigs) { Some(o.signed) } else { None },
        None => None,
    }
}

pub open spec fn trusted_snapshot(e: Env, r: Root, t: Option<Signed<Listing>>) -> Option<Listing> {
    match t {
        Some(o) => if signed_for(e, r, Top::Snapshot, Body::Snapshot(o.signed), o.sigs) { Some(o.signed) } else { None },
        None => None,
    }
}

/// §5.2: a root that comes with the application. It must not be older than the trusted one. That it must be signed by its own threshold is tough's check
/// (`source: code`): TUF assumes "that a good, trusted copy of this file was shipped".
pub open spec fn shipped_ok(c: Consts, s: Client, f: File<Root>) -> bool {
    &&& c.shipped.contains(f.bytes) && root_of(c.env, f.bytes) == Some(f.doc)
    &&& signed_for(c.env, f.doc.signed, Top::Root, Body::Root(f.doc.signed), f.doc.sigs)
    &&& (s.root matches Some(r) ==> r.signed.version <= f.doc.signed.version)
}

/// §5.3.3 to §5.3.8: the successor of the current root, once that one is on disk.
pub open spec fn root_ok(e: Env, s: Client, f: File<Root>) -> bool {
    &&& s.cycle matches Some(y)
    &&& y.waiting == Some(Want::Root)
    &&& !y.fixed && (y.chain.len() == 1 || s.root == Some(y.chain.last().doc))
    &&& root_of(e, f.bytes) == Some(f.doc)
    &&& succeeds(e, y.root(), f.doc)
}

/// §5.4. A timestamp of the version that the client trusts already is taken like a newer one (`source: code`). §5.4.3.1 has the client discard it and end the
/// cycle without an error.
pub open spec fn timestamp_ok(e: Env, s: Client, f: File<Listing>) -> bool {
    &&& s.cycle matches Some(y)
    &&& y.waiting == Some(Want::Timestamp)
    &&& y.fixed && y.timestamp is None
    &&& {
        let t = f.doc.signed;
        &&& (e.timestamp_in)(f.bytes) == Some(f.doc)
        &&& signed_for(e, y.root(), Top::Timestamp, Body::Timestamp(t), f.doc.sigs)
        &&& only_snapshot(t)
        &&& (trusted_timestamp(e, y.root(), s.timestamp) matches Some(o) ==> only_snapshot(o) && o.version <= t.version
                && o.meta[snapshot_json()].version <= t.meta[snapshot_json()].version)
        &&& fresh(y, t.expires)
    }
}

/// §5.5. That the version of the snapshot itself does not go back is §4.3: "Clients MUST NOT replace a metadata file with a version number less than the one
/// currently trusted."
pub open spec fn snapshot_ok(e: Env, s: Client, f: File<Listing>) -> bool {
    &&& s.cycle matches Some(y)
    &&& y.waiting == Some(Want::Snapshot)
    &&& y.snapshot is None
    &&& y.timestamp matches Some(ts)
    &&& s.timestamp == Some(ts.doc)
    &&& {
        let n = f.doc.signed;
        &&& (e.snapshot_in)(f.bytes) == Some(f.doc)
        &&& as_listed(e, ts.doc.signed.meta[snapshot_json()], f.bytes, n.version)
        &&& signed_for(e, y.root(), Top::Snapshot, Body::Snapshot(n), f.doc.sigs)
        &&& n.meta.contains_key(targets_json())
        &&& (trusted_snapshot(e, y.root(), s.snapshot) matches Some(o) ==> o.meta.contains_key(targets_json())
                && o.version <= n.version && no_older(o, n))
        &&& fresh(y, n.expires)
    }
}

/// §5.6.1 to §5.6.5.
pub open spec fn targets_ok(e: Env, s: Client, f: File<Targets>) -> bool {
    &&& s.cycle matches Some(y)
    &&& y.waiting == Some(Want::Targets)
    &&& y.targets is None
    &&& y.snapshot matches Some(sn)
    &&& s.snapshot == Some(sn.doc)
    &&& {
        let t = f.doc.signed;
        &&& targets_of(e, f.bytes) == Some(f.doc)
        &&& as_listed(e, sn.doc.signed.meta[targets_json()], f.bytes, t.version)
        &&& signed_for(e, y.root(), Top::Targets, Body::Targets(t), f.doc.sigs)
        &&& fresh(y, t.expires)
    }
}

/// `by` are the delegations of the top-level targets role or of a role accepted before.
pub open spec fn delegates(y: Cycle, by: Delegations) -> bool {
    ||| y.targets matches Some(t) && t.doc.signed.delegations == Some(by)
    ||| exists|a: Accepted| #[trigger] y.accepted.contains(a) && a.file.doc.signed.delegations == Some(by)
}

/// §5.6.7: a delegated role's file is held to what targets.json is held to, with the delegating role's keys.
pub open spec fn role_ok(e: Env, s: Client, a: Accepted) -> bool {
    &&& s.cycle matches Some(y)
    &&& y.waiting == Some(Want::Role(a.by, a.i))
    &&& y.tree is None && y.targets is Some && delegates(y, a.by)
    &&& y.snapshot matches Some(sn)
    &&& {
        let t = a.file.doc.signed;
        let file = role_json(a.by.roles[a.i].name);
        &&& 0 <= a.i < a.by.roles.len()
        &&& targets_of(e, a.file.bytes) == Some(a.file.doc)
        &&& sn.doc.signed.meta.contains_key(file)
        &&& as_listed(e, sn.doc.signed.meta[file], a.file.bytes, t.version)
        &&& signed_for_delegation(e, a.by, a.i, a.file.doc)
        &&& fresh(y, t.expires)
    }
}

/// All delegated roles are there.
pub open spec fn grown_whole(s: Client, n: Node) -> bool {
    &&& s.cycle matches Some(y)
    &&& y.tree is None && y.waiting is None && grown(n, y.accepted)
    &&& y.targets matches Some(t)
    &&& n.doc == t.doc
    &&& y.snapshot matches Some(sn)
    &&& whole(n, n, sn.doc.signed.meta)
}

pub open spec fn loaded_ok(e: Env, s: Client, n: Node) -> bool {
    &&& grown_whole(s, n)
    // §4.5: "Clients MUST check that a target is in one of the trusted paths of all roles in a delegation chain". tough checks
    // every target that a role lists, and takes none of the repository if one fails (`source: code`).
    &&& forall|name: TName| #[trigger] lists(n, name) ==> reached(e, n, name, set![])
}

/// Everything the client relies on for a target is unexpired at `t`.
pub open spec fn all_fresh(y: Cycle, t: Time) -> bool {
    &&& t < y.root().expires
    &&& y.timestamp matches Some(f) && t < f.doc.signed.expires
    &&& y.snapshot matches Some(f) && t < f.doc.signed.expires
    &&& y.tree matches Some(n) && fresh_tree(n, t)
}

pub open spec fn open_ok(e: Env, s: Client, name: TName, i: Info) -> bool {
    &&& s.cycle matches Some(y)
    &&& y.tree matches Some(n)
    &&& lookup(e, n, name) == Found::Hit(i)
    // At a reading of the clock made for this target.
    &&& (y.plan.enforce ==> (s.now matches Some(t) && all_fresh(y, t)))
}

/// The search does not find the target.
pub open spec fn not_found(e: Env, s: Client, name: TName) -> bool { s.cycle matches Some(y) && y.tree matches Some(n) && !(lookup(e, n, name) is Hit) }

pub open spec fn target_ok(e: Env, i: Info, bytes: Bytes) -> bool { (e.sha256)(bytes) == i.sha256 && bytes.len() <= i.length }

/// The file name of a saved target: its path, with the digest before the last part of it if the caller asks for it (§6.2).
pub open spec fn saved_name(e: Env, name: TName, i: Info, file: Name) -> bool {
    file == name.resolved || file == with_digest(e, i.sha256, name.resolved)
}

/// The root the cycle began with, or one of the first `n` older ones.
pub open spec fn known_newer(y: Cycle, n: int, d: Signed<Root>) -> bool {
    d == y.chain[0].doc || exists|j: int| 0 <= j < n && (#[trigger] y.older[j]).doc == d
}

/// An older root: it is signed by its own threshold, and it signs the next newer version (`source: code`).
pub open spec fn older_ok(e: Env, s: Client, next: Signed<Root>, f: File<Root>) -> bool {
    &&& s.cycle matches Some(y) && y.waiting == Some(Want::OlderRoot(next)) && y.tree is Some && {
        &&& known_newer(y, y.older.len() as int, next)
        &&& root_of(e, f.bytes) == Some(f.doc)
        &&& succeeds(e, f.doc.signed, next)
        &&& signed_for(e, f.doc.signed, Top::Root, Body::Root(f.doc.signed), f.doc.sigs)
    }
}

/// The name of a metadata file: "VERSION_NUMBER.FILENAME.EXT" if consistent snapshots are used (§6.2).
pub open spec fn copy_name(e: Env, y: Cycle, k: Kind) -> Name {
    match k {
        Kind::Timestamp => timestamp_json(),
        Kind::Snapshot => versioned(y, y.snapshot->Some_0.doc.signed.version, snapshot_json()),
        Kind::Targets => versioned(y, y.targets->Some_0.doc.signed.version, targets_json()),
        Kind::Role(r) => versioned(y, y.snapshot->Some_0.doc.signed.meta[role_json(r)].version, (e.encode)(r) + ".json"@),
        Kind::Root(n) => root_file(n),
    }
}

/// The bytes are those the client verified for this file in this cycle.
pub open spec fn verified_bytes(y: Cycle, k: Kind, bytes: Bytes) -> bool {
    match k {
        Kind::Timestamp => y.timestamp matches Some(f) && f.bytes == bytes,
        Kind::Snapshot => y.snapshot matches Some(f) && f.bytes == bytes,
        Kind::Targets => y.targets matches Some(f) && f.bytes == bytes,
        // The one whose targets the client finds.
        Kind::Role(r) => y.tree matches Some(n) && hangs_as(n, y.accepted, r, bytes),
        Kind::Root(n) => {
            ||| exists|i: int| 0 <= i < y.chain.len() && (#[trigger] y.chain[i]).bytes == bytes && y.chain[i].doc.signed.version == n
            ||| exists|i: int| 0 <= i < y.older.len() && (#[trigger] y.older[i]).bytes == bytes && y.older[i].doc.signed.version == n
        },
    }
}

pub open spec fn copy_ok(e: Env, s: Client, k: Kind, file: Name, bytes: Bytes) -> bool {
    &&& s.cycle matches Some(y) && y.tree is Some && verified_bytes(y, k, bytes) && file == copy_name(e, y, k)
        // A delegated role's file never takes the place of a top-level one.
        && (k is Role ==> file != copy_name(e, y, Kind::Timestamp) && file != copy_name(e, y, Kind::Snapshot)
                && file != copy_name(e, y, Kind::Targets))
}

/// A signature list names a key ID twice. TUF counts it once; tough refuses the file.
pub open spec fn repeats(sigs: Seq<Sig>) -> bool {
    exists|i: int, j: int| 0 <= i < j < sigs.len() && (#[trigger] sigs[i]).keyid == (#[trigger] sigs[j]).keyid
}

/// The client would accept the file it was waiting for.
pub open spec fn acceptable(e: Env, s: Client, w: Want, bytes: Bytes) -> bool {
    match w {
        Want::Root => root_of(e, bytes) matches Some(d) && !repeats(d.sigs) && root_ok(e, s, File { bytes, doc: d }),
        Want::Timestamp => (e.timestamp_in)(bytes) matches Some(d) && !repeats(d.sigs) && timestamp_ok(e, s, File { bytes, doc: d }),
        Want::Snapshot => (e.snapshot_in)(bytes) matches Some(d) && !repeats(d.sigs) && snapshot_ok(e, s, File { bytes, doc: d }),
        Want::Targets => targets_of(e, bytes) matches Some(d) && !repeats(d.sigs) && targets_ok(e, s, File { bytes, doc: d }),
        Want::Role(by, i) => targets_of(e, bytes) matches Some(d) && !repeats(d.sigs)
            && role_ok(e, s, Accepted { by, i, file: File { bytes, doc: d } }),
        Want::OlderRoot(next) => root_of(e, bytes) matches Some(d) && !repeats(d.sigs) && older_ok(e, s, next, File { bytes, doc: d }),
        Want::Target(name, i) => target_ok(e, i, bytes),
    }
}

// -- the reasons, one by one --

/// The versions and dates of a file that was asked for, and what it lists, where it has them.
pub struct Head { pub version: nat, pub expires: Time, pub meta: Map<Name, Meta>, pub signed: bool }

/// What the file says, if it is a document of the kind asked for, and whether it is signed as it must be.
pub open spec fn head(e: Env, y: Cycle, w: Want, bytes: Bytes) -> Option<Head> {
    match w {
        Want::Root => match root_of(e, bytes) {
            Some(d) => Some(Head { version: d.signed.version, expires: d.signed.expires, meta: Map::empty(), signed: !repeats(d.sigs)
                && signed_for(e, y.root(), Top::Root, Body::Root(d.signed), d.sigs) && signed_for(e, d.signed, Top::Root, Body::Root(d.signed), d.sigs) }),
            None => None,
        },
        Want::OlderRoot(next) => match root_of(e, bytes) {
            Some(d) => Some(Head { version: d.signed.version, expires: d.signed.expires, meta: Map::empty(), signed: !repeats(d.sigs)
                && signed_for(e, d.signed, Top::Root, Body::Root(d.signed), d.sigs) && signed_for(e, d.signed, Top::Root, Body::Root(next.signed), next.sigs) }),
            None => None,
        },
        Want::Timestamp => match (e.timestamp_in)(bytes) {
            Some(d) => Some(Head { version: d.signed.version, expires: d.signed.expires, meta: d.signed.meta, signed: !repeats(d.sigs)
                && signed_for(e, y.root(), Top::Timestamp, Body::Timestamp(d.signed), d.sigs) }),
            None => None,
        },
        Want::Snapshot => match (e.snapshot_in)(bytes) {
            Some(d) => Some(Head { version: d.signed.version, expires: d.signed.expires, meta: d.signed.meta, signed: !repeats(d.sigs)
                && signed_for(e, y.root(), Top::Snapshot, Body::Snapshot(d.signed), d.sigs) }),
            None => None,
        },
        Want::Targets => match targets_of(e, bytes) {
            Some(d) => Some(Head { version: d.signed.version, expires: d.signed.expires, meta: Map::empty(), signed: !repeats(d.sigs)
                && signed_for(e, y.root(), Top::Targets, Body::Targets(d.signed), d.sigs) }),
            None => None,
        },
        Want::Role(by, i) => match targets_of(e, bytes) {
            Some(d) => Some(Head { version: d.signed.version, expires: d.signed.expires, meta: Map::empty(), signed: !repeats(d.sigs)
                && signed_for_delegation(e, by, i, d) }),
            None => None,
        },
        Want::Target(..) => None,
    }
}

/// What the client trusts of this kind and must not go back behind.
pub open spec fn trusted_before(e: Env, s: Client, w: Want) -> Option<Listing> {
    match w {
        Want::Timestamp => trusted_timestamp(e, s.cycle->Some_0.root(), s.timestamp),
        Want::Snapshot => trusted_snapshot(e, s.cycle->Some_0.root(), s.snapshot),
        _ => None,
    }
}

/// The version that the file must have.
pub open spec fn version_wanted(y: Cycle, w: Want) -> Option<int> {
    match w { Want::OlderRoot(next) => Some(next.signed.version - 1), _ => match listed_meta(y, w) { Some(m) => Some(m.version as int), None => None } }
}

/// The client needs the canonical form of `b` to judge the file: `b` is what the file says, or the document that it is held against.
pub open spec fn judges(e: Env, s: Client, w: Want, bytes: Bytes, b: Body) -> bool {
    match w {
        Want::Root => root_of(e, bytes) matches Some(d) && b == Body::Root(d.signed),
        Want::OlderRoot(next) => b == Body::Root(next.signed) || (root_of(e, bytes) matches Some(d) && b == Body::Root(d.signed)),
        Want::Timestamp => (s.timestamp matches Some(o) && b == Body::Timestamp(o.signed)) || ((e.timestamp_in)(bytes) matches Some(d) && b == Body::Timestamp(d.signed)),
        Want::Snapshot => (s.snapshot matches Some(o) && b == Body::Snapshot(o.signed)) || ((e.snapshot_in)(bytes) matches Some(d) && b == Body::Snapshot(d.signed)),
        Want::Targets | Want::Role(..) => targets_of(e, bytes) matches Some(d) && b == Body::Targets(d.signed),
        Want::Target(..) => false,
    }
}

/// The reason is true of the file. What the file says of its version, its date and its entries counts only if it is signed as it must
/// be: a forged file is refused as a forged one. Two versions are looked at before the signatures (`source: code`): that of
/// snapshot.json, which TUF checks after them (§5.5.3, §5.5.4), and that of an older root, on which TUF is silent.
pub open spec fn faulty(e: Env, s: Client, w: Want, bytes: Bytes, why: Reason) -> bool {
    let y = s.cycle->Some_0;
    let h = head(e, y, w, bytes);
    let old = trusted_before(e, s, w);
    match why {
        Reason::Host(call) => e.fails.contains(call) && (call matches Call::Canonical(b) ==> judges(e, s, w, bytes, b)),
        Reason::Malformed => !(w is Target) && h is None,
        Reason::Hash => hash_wanted(y, w) matches Some(x) && (e.sha256)(bytes) != x,
        Reason::Version => h matches Some(h) && version_wanted(y, w) matches Some(v) && h.version != v && (h.signed || w is Snapshot || w is OlderRoot),
        Reason::Signatures => h matches Some(h) && !h.signed,
        Reason::Older => h matches Some(h) && h.signed && (w is Root && h.version != y.root().version + 1 || (old matches Some(o) && h.version < o.version)),
        Reason::OlderEntry => h matches Some(h) && old matches Some(o) && h.signed
            && exists|k: Name| #[trigger] o.meta.contains_key(k) && h.meta.contains_key(k) && h.meta[k].version < o.meta[k].version
                && (w is Timestamp ==> k == snapshot_json()),
        Reason::LostEntry => h matches Some(h) && old matches Some(o) && h.signed && w is Snapshot
            && exists|k: Name| #[trigger] o.meta.contains_key(k) && !h.meta.contains_key(k),
        Reason::Entries => w is Timestamp && (h matches Some(h) && h.signed && (h.meta.dom().len() != 1 || (old matches Some(o) && o.meta.dom().len() != 1))),
        Reason::NoEntry => h matches Some(h) && h.signed && {
            let file = if w is Timestamp { snapshot_json() } else { targets_json() };
            (w is Timestamp || w is Snapshot) && (!h.meta.contains_key(file) || (old matches Some(o) && !o.meta.contains_key(file)))
        },
        Reason::Expired => !(w is Root || w is OlderRoot) && (h matches Some(h) && h.signed && !fresh(y, h.expires)),
    }
}

/// The root that the client would begin with is no good.
pub open spec fn no_root(c: Consts, s: Client, file: Option<Bytes>, why: Reason) -> bool {
    let d = match file { Some(b) => root_of(c.env, b), None => s.root };
    &&& s.cycle is None && (file matches Some(b) ==> c.shipped.contains(b))
    &&& match why {
        Reason::Host(call) => c.env.fails.contains(call) && (d matches Some(d) && call == Call::Canonical(Body::Root(d.signed))),
        Reason::Malformed => file is Some && d is None,
        Reason::Signatures => d matches Some(d) && (repeats(d.sigs) || !signed_for(c.env, d.signed, Top::Root, Body::Root(d.signed), d.sigs)),
        _ => false,
    }
}

// ---------------------------------------------------------------
// Steps
// ---------------------------------------------------------------

pub open spec fn with(s: Client, y: Cycle) -> Client { Client { cycle: Some(y), ..s } }

/// The clock went back: it says `t`, and had said a later time.
pub open spec fn set_back(s: Client, t: Time) -> bool { s.clock matches Some(o) && t < o }

/// Where a client action is allowed.
pub open spec fn guard(c: Consts, s: Client, l: Label) -> bool {
    let e = c.env;
    match l {
        Label::Publish(_) => false,
        Label::Clock(t) => s.clock matches Some(o) ==> o <= t,
        Label::Unused(t, call) => match call { None => set_back(s, t), Some(call) => e.fails.contains(call) },
        Label::KeepRoot => s.cycle matches Some(y) && !y.fixed,
        Label::KeepTimestamp => s.cycle matches Some(y) && y.timestamp is Some && y.snapshot is None,
        Label::KeepSnapshot => s.cycle matches Some(y) && y.snapshot is Some && y.targets is None,
        // §5.3.11, the only way a trusted version may go back.
        Label::DropTimestamp | Label::DropSnapshot => s.cycle matches Some(y) && !y.fixed && s.root == Some(y.chain.last().doc)
            && fresh(y, y.root().expires) && rotated(y.base, y.root()),
        Label::Ask(w, at) => can_ask(e, s, w, at),
        Label::NoFile(w, _, _) => s.cycle matches Some(y) && asked(y, w),
        Label::Cut(w, got) => s.cycle matches Some(y) && asked(y, w) && got.len() > limit(y, w),
        Label::Discard(w, bytes, why) => s.cycle matches Some(y) && asked(y, w) && faulty(e, s, w, bytes, why),
        Label::Restart => true,
        // At a reading of the clock made for this cycle. With the trusted root, or with a shipped one that is not older.
        Label::Begin(f, kept, plan) => s.cycle is None && s.now is Some && (plan.enforce || c.lax)
            && if kept { root_of(e, f.bytes) == Some(f.doc) && s.root == Some(f.doc) } else { shipped_ok(c, s, f) },
        Label::NoRoot(file, why) => no_root(c, s, file, why),
        Label::NewRoot(f) => root_ok(e, s, f),
        // §5.3.1: "until the latest available one is reached". §5.3.10, §5.3.11.
        Label::RootDone => s.cycle matches Some(y) && !y.fixed && y.newest && s.root == Some(y.chain.last().doc) && fresh(y, y.root().expires)
            && (rotated(y.base, y.root()) ==> s.timestamp is None && s.snapshot is None),
        Label::Frozen => s.cycle matches Some(y) && !y.fixed && y.newest && !fresh(y, y.root().expires),
        // `source: code`: TUF goes on with the last root (`may_go_on`).
        Label::Enough => s.cycle matches Some(y) && !y.fixed && y.waiting is None && !may_go_on(y),
        Label::NewTimestamp(f) => timestamp_ok(e, s, f),
        Label::NewSnapshot(f) => snapshot_ok(e, s, f),
        Label::NewTargets(f) => targets_ok(e, s, f),
        Label::NewRole(a) => role_ok(e, s, a),
        Label::Reserved(by, i) => s.cycle matches Some(y) && y.tree is None && delegates(y, by) && 0 <= i < by.roles.len()
            && (y.snapshot matches Some(sn) && sn.doc.signed.meta.contains_key(role_json(by.roles[i].name))) && reserved((e.encode)(by.roles[i].name)),
        Label::Misplaced(name) => exists|n: Node| #[trigger] grown_whole(s, n) && lists(n, name) && !reached(e, n, name, set![]),
        Label::Loaded(n, r) => loaded_ok(e, s, n) && r == s.cycle->Some_0.root(),
        Label::Stale(t) => s.cycle matches Some(y) && y.tree is Some && y.plan.enforce && s.now == Some(t) && !all_fresh(y, t),
        Label::Open(name, i) => open_ok(e, s, name, i),
        Label::NotFound(name) | Label::Missing(name) => not_found(e, s, name),
        Label::Deliver(name, i, bytes) => s.cycle matches Some(y) && y.opened.contains((name, i)) && target_ok(e, i, bytes),
        Label::Save(name, i, dir, file, bytes) => s.cycle matches Some(y) && y.opened.contains((name, i)) && target_ok(e, i, bytes)
            && saved_name(e, name, i, file),
        Label::OlderRoot(next, f) => older_ok(e, s, next, f),
        Label::Copied(k, dir, file, bytes) => copy_ok(e, s, k, file, bytes),
        // The writing of a file failed that may be copied under this name.
        Label::Torn(k, dir, file) => e.fails.contains(Call::WriteFile) && exists|bytes: Bytes| copy_ok(e, s, k, file, bytes),
    }
}

/// The client goes without the file. Without a metadata file that it needs, the cycle is over: "discard it, abort the update
/// cycle, and report the ... failure" (§5.3.4 to §5.6.5). The file of a delegated role is such a file here (`source: code`): tough takes in all of them before it
/// looks for a target. §5.6.7 has the client end the search for the one target that needs the file, and report that it cannot be found.
pub open spec fn without(s: Client, w: Want) -> Client {
    match w {
        Want::Target(..) => s,
        Want::OlderRoot(_) => with(s, Cycle { waiting: None, ..s.cycle->Some_0 }),
        _ => Client { cycle: None, ..s },
    }
}

/// The client waits for the file.
pub open spec fn asking(s: Client, w: Want) -> Client { if w is Target { s } else { with(s, Cycle { waiting: Some(w), ..s.cycle->Some_0 }) } }

/// There is no root after the last one.
pub open spec fn at_newest(s: Client) -> Client { with(s, Cycle { waiting: None, newest: true, ..s.cycle->Some_0 }) }

pub open spec fn effect(s: Client, l: Label) -> Client {
    let y = s.cycle->Some_0;
    match l {
        Label::Clock(t) => Client { clock: Some(t), now: Some(t), ..s },
        Label::KeepRoot => Client { root: Some(y.chain.last().doc), ..s },
        Label::KeepTimestamp => Client { timestamp: Some(y.timestamp->Some_0.doc), ..s },
        Label::KeepSnapshot => Client { snapshot: Some(y.snapshot->Some_0.doc), ..s },
        Label::DropTimestamp => Client { timestamp: None, ..s },
        Label::DropSnapshot => Client { snapshot: None, ..s },
        Label::Ask(w, _) => asking(s, w),
        // §5.3.3: "If this file is not available ... go to step 5.3.10".
        Label::NoFile(w, begun, why) => if w is Root && missing(begun, why) { at_newest(s) } else { without(s, w) },
        Label::Cut(w, _) | Label::Discard(w, _, _) => without(s, w),
        Label::Restart => Client { cycle: None, now: None, ..s },
        Label::Begin(f, _, plan) => Client { now: None, cycle: Some(Cycle {
            plan, start: s.now->Some_0, base: match s.root { Some(r) => r.signed, None => f.doc.signed }, chain: seq![f], waiting: None, newest: false,
            fixed: false, timestamp: None, snapshot: None, targets: None, accepted: set![], tree: None, opened: set![], older: seq![],
        }), ..s },
        Label::Frozen | Label::Enough => Client { cycle: None, ..s },
        Label::NewRoot(f) => with(s, Cycle { chain: y.chain.push(f), waiting: None, ..y }),
        Label::RootDone => with(s, Cycle { fixed: true, ..y }),
        Label::NewTimestamp(f) => with(s, Cycle { timestamp: Some(f), waiting: None, ..y }),
        Label::NewSnapshot(f) => with(s, Cycle { snapshot: Some(f), waiting: None, ..y }),
        Label::NewTargets(f) => with(s, Cycle { targets: Some(f), waiting: None, ..y }),
        Label::NewRole(a) => with(s, Cycle { accepted: y.accepted.insert(a), waiting: None, ..y }),
        Label::Reserved(..) | Label::Misplaced(_) => Client { cycle: None, ..s },
        Label::Loaded(n, _) => with(s, Cycle { tree: Some(n), ..y }),
        Label::Stale(_) => Client { now: None, ..s },
        Label::Open(name, i) => Client { now: None, cycle: Some(Cycle { opened: y.opened.insert((name, i)), ..y }), ..s },
        Label::OlderRoot(_, f) => with(s, Cycle { older: y.older.push(f), waiting: None, ..y }),
        _ => s,
    }
}

pub open spec fn outputs(c: Consts, l: Label) -> Seq<Msg> {
    match l {
        Label::Publish(m) => seq![m],
        Label::NotFound(name) => seq![Msg::Absent(name)],
        Label::Deliver(name, i, bytes) => seq![Msg::Target(name, bytes)],
        Label::Save(name, i, dir, file, bytes) => seq![Msg::Saved(name, dir, file, bytes)],
        Label::Copied(k, dir, file, bytes) => seq![Msg::Copy(k, dir, file, bytes)],
        _ => seq![],
    }
}

/// What an action consumes: a file, a part of one, a failure to get one, or a reading of the clock.
pub open spec fn input(l: Label) -> Option<Msg> {
    match l {
        Label::NewRoot(f) | Label::OlderRoot(_, f) => Some(Msg::Data(f.bytes)),
        Label::NewTimestamp(f) | Label::NewSnapshot(f) => Some(Msg::Data(f.bytes)),
        Label::NewTargets(f) => Some(Msg::Data(f.bytes)),
        Label::NewRole(a) => Some(Msg::Data(a.file.bytes)),
        Label::Deliver(_, _, bytes) | Label::Save(_, _, _, _, bytes) | Label::Discard(_, bytes, _) => Some(Msg::Data(bytes)),
        Label::Cut(_, got) => Some(Msg::Part(got)),
        Label::NoFile(_, begun, why) => Some(Msg::Failed(begun, why)),
        Label::Clock(t) | Label::Unused(t, _) => Some(Msg::Now(t)),
        _ => None,
    }
}

/// One step: the other side may say anything; the client takes an action its guard allows.
pub open spec fn step(c: Consts, s: Client, l: Label, s_: Client) -> bool {
    if c.server { l is Publish && s_ == s } else { guard(c, s, l) && s_ == effect(s, l) }
}

pub struct P;

pub type Log = Seq<Entry<P>>;

impl LogProtocol for P {
    type State = Client;
    type Field = ();
    type Value = Client;
    type Label = Label;
    type Msg = Msg;
    type Consts = Consts;
    type Mark = ();
    open spec fn mark_expose(m: ()) -> bool { true }
    open spec fn init() -> Client { blank() }
    open spec fn apply(s: Client, f: (), v: Client) -> Client { v }
    open spec fn enabled(s: Client, e: Entry<P>) -> bool { true }
    open spec fn action_holds(label: Label, s: Client, s_: Client, c: Consts, sent: Seq<Msg>) -> bool {
        step(c, s, label, s_) && sent == outputs(c, label)
    }
    open spec fn init_ok(s: Client, c: Consts) -> bool { s == blank() }
    open spec fn next(s: Client, s_: Client, c: Consts) -> bool { exists|l: Label| #[trigger] step(c, s, l, s_) }
    proof fn lemma_init_ok(c: Consts) {}
    proof fn lemma_action_next(label: Label, s: Client, s_: Client, c: Consts, sent: Seq<Msg>) {}
}

impl LocalInv for P {
    /// An action that consumes something opens with its receipt from the other side; the others are the client's own.
    open spec fn label_compatible(label: Label, trigger: Option<Entry<P>>) -> bool {
        match input(label) {
            Some(m) => trigger == Some(Entry::<P>::Recv(1, m)),
            None => trigger == Some(Entry::<P>::Tick),
        }
    }
    open spec fn dst_ok(label: Label, trigger: Option<Entry<P>>, dst: int) -> bool { dst == if label is Publish { 0int } else { 1int } }
}

} // verus!
