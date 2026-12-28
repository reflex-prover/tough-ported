//! A TUF client that faces an adversarial repository. Source: The Update Framework Specification 1.0.37 (2026-10-08);
//! section numbers below are its own. docs/ghost-log/tuf/spec.md says where each definition comes from and what is
//! left out. This file: the documents, when one is authentic, and what a listing says of a file.
//!
//! The specification trusts nothing: parsing, canonical form, signatures, SHA-256 and path patterns are functions of
//! the environment (`Env`), and every statement holds for all of them.
use vstd::prelude::*;

pub mod search;
pub mod client;
pub mod dist;
pub mod safety;

verus! {

pub type Bytes = Seq<u8>;
pub type Name = Seq<char>;
pub type KeyId = Seq<u8>;
pub type Hash = Seq<u8>;
/// Nanoseconds since the epoch.
pub type Time = int;
/// An address or a directory: the one that the application gave, and the names joined to it.
pub type Place = Seq<Name>;

// ---------------------------------------------------------------
// Documents (§4)
// ---------------------------------------------------------------

/// A public key as a file lists it. `text` is its canonical form (§4.2.1), from which its key ID is calculated. `form` is what the key is, however
/// its file spells it: hexadecimal digits in upper or lower case, line breaks in PEM.
pub struct Key { pub text: Bytes, pub form: Bytes }

pub struct Sig { pub keyid: KeyId, pub sig: Bytes }

/// §4.2.1: a signed object and its signatures.
pub struct Signed<T> { pub signed: T, pub sigs: Seq<Sig> }

/// The keys trusted for a role and how many of them must sign.
pub struct RoleKeys { pub keyids: Seq<KeyId>, pub threshold: nat }

/// The top-level roles, and a name for delegated ones that has no meaning in a root.
pub enum Top { Root, Snapshot, Targets, Timestamp, Delegated }

/// §4.3. `rest` stands for every other field of the document; it is part of what the signatures cover.
pub struct Root {
    pub version: nat,
    pub expires: Time,
    pub consistent: bool,
    pub keys: Map<KeyId, Key>,
    pub roles: Map<Top, RoleKeys>,
    pub rest: Bytes,
}

/// §4.4 METAFILES: what a listing says of one file. Length and hashes are optional.
pub struct Meta { pub version: nat, pub length: Option<nat>, pub sha256: Option<Hash>, pub rest: Bytes }

/// timestamp.json (§4.6) and snapshot.json (§4.4): a dated list of metadata files.
pub struct Listing { pub version: nat, pub expires: Time, pub meta: Map<Name, Meta>, pub rest: Bytes }

/// §4.5: length and hash of a target file.
pub struct Info { pub length: nat, pub sha256: Hash, pub rest: Bytes }

/// The name of a target as its metadata spells it, and the path it resolves to.
pub struct TName { pub raw: Name, pub resolved: Name }

/// §4.5 PATHPATTERNs, or prefixes of the hex SHA-256 digest of the path.
pub enum Paths { Patterns(Seq<Name>), HashPrefixes(Seq<Name>) }

/// §4.5: one delegation, in order of priority within its `Delegations`.
pub struct Delegated { pub name: Name, pub keys: RoleKeys, pub paths: Paths, pub terminating: bool }

pub struct Delegations { pub keys: Map<KeyId, Key>, pub roles: Seq<Delegated> }

/// targets.json and every delegated targets file.
pub struct Targets {
    pub version: nat,
    pub expires: Time,
    pub targets: Map<TName, Info>,
    pub delegations: Option<Delegations>,
    pub rest: Bytes,
}

/// A document together with the bytes it was read from.
pub struct File<T> { pub bytes: Bytes, pub doc: Signed<T> }

pub enum Doc { Root(Signed<Root>), Timestamp(Signed<Listing>), Snapshot(Signed<Listing>), Targets(Signed<Targets>) }

pub enum Body { Root(Root), Timestamp(Listing), Snapshot(Listing), Targets(Targets) }

// ---------------------------------------------------------------
// The environment
// ---------------------------------------------------------------

/// What the client computes with but does not define.
pub struct Env {
    /// The metadata document a file holds, if it is well formed. Whether its key IDs are right is another question (`root_of`, `targets_of`).
    pub root_in: spec_fn(Bytes) -> Option<Signed<Root>>,
    pub timestamp_in: spec_fn(Bytes) -> Option<Signed<Listing>>,
    pub snapshot_in: spec_fn(Bytes) -> Option<Signed<Listing>>,
    pub targets_in: spec_fn(Bytes) -> Option<Signed<Targets>>,
    /// The time latest_known_time.json holds.
    pub time_in: spec_fn(Bytes) -> Option<Time>,
    /// §4.2.1: the canonical form that signatures cover.
    pub canonical: spec_fn(Body) -> Bytes,
    pub verifies: spec_fn(Key, Bytes, Bytes) -> bool,
    pub sha256: spec_fn(Bytes) -> Hash,
    /// §4.5: `pattern` matches `path`, and a wildcard does not match a path separator.
    pub glob: spec_fn(Name, Name) -> bool,
    /// The hex SHA-256 digest of a path.
    pub path_digest: spec_fn(Name) -> Name,
    /// A role name made safe for a file name.
    pub encode: spec_fn(Name) -> Name,
    pub hex: spec_fn(Hash) -> Name,
    /// The path without `.` and `..` segments, rooted at `/`.
    pub normal: spec_fn(Name) -> Name,
    /// An address is still below its base after a name was joined to it. A name may be an address of its own.
    pub below: spec_fn(Place, Place) -> bool,
    /// The calls to the client's own machine that may fail.
    pub fails: Set<Call>,
}

/// What the client asks of its own machine, where the answer may be a failure. What is asked of a document or an address may fail
/// for one and not for another.
pub enum Call {
    /// The canonical form of this document.
    Canonical(Body),
    /// A document as the bytes of a file.
    Serialize,
    // the datastore
    Read, Write, Delete,
    /// Joining a name to an address, to make this one.
    Join(Place),
    /// Putting a slash at the end of this address.
    Slash(Place),
    /// Finding a directory that the caller names and the client did not make.
    Outdir,
    // the caller's directories
    Canonicalize, CreateDir, Temp, WriteTemp, Persist, WriteFile,
}

pub open spec fn digit(d: nat) -> char {
    if d == 0 { '0' } else if d == 1 { '1' } else if d == 2 { '2' } else if d == 3 { '3' } else if d == 4 { '4' }
    else if d == 5 { '5' } else if d == 6 { '6' } else if d == 7 { '7' } else if d == 8 { '8' } else { '9' }
}

/// A version number in decimal.
pub open spec fn decimal(n: nat) -> Name
    decreases n,
{
    if n < 10 { seq![digit(n)] } else { decimal(n / 10).push(digit(n % 10)) }
}

/// The path a target name stands for, if it is a usable name: `source: code` (target_name.rs). TUF asks only for a path
/// relative to the base URL.
pub open spec fn resolve(e: Env, raw: Name) -> Option<Name> {
    if raw == ".."@ || raw.len() == 0 { None } else {
        let p = (e.normal)(raw);
        let q = if raw[0] == '/' || p.len() == 0 { p } else { p.drop_first() };
        if q.len() == 0 || q == "/"@ || p.len() == 0 || p[0] != '/' { None } else { Some(q) }
    }
}

// ---------------------------------------------------------------
// Key IDs (§4.2.1, §4.3)
// ---------------------------------------------------------------

/// §4.2.1: "a hexdigest of the SHA-256 hash of the canonical form of the key".
pub open spec fn key_id(e: Env, k: Key) -> KeyId { (e.sha256)(k.text) }

/// §4.3: a KEYID "MUST be correct for the specified KEY. Clients MUST calculate each KEYID to verify this is correct for the associated key." So one key,
/// as it is written, has one key ID, and different key IDs are of different keys.
pub open spec fn own_ids(e: Env, keys: Map<KeyId, Key>) -> bool {
    forall|id: KeyId| #[trigger] keys.contains_key(id) ==> id == key_id(e, keys[id])
}

/// The root that a file holds: well formed, and with the right ID for every key.
pub open spec fn root_of(e: Env, bytes: Bytes) -> Option<Signed<Root>> {
    match (e.root_in)(bytes) { Some(d) => if own_ids(e, d.signed.keys) { Some(d) } else { None }, None => None }
}

/// The same of a targets file and the keys that it delegates to.
pub open spec fn targets_of(e: Env, bytes: Bytes) -> Option<Signed<Targets>> {
    match (e.targets_in)(bytes) { Some(d) => if delegated_ids(e, d.signed) { Some(d) } else { None }, None => None }
}

pub open spec fn delegated_ids(e: Env, t: Targets) -> bool { t.delegations matches Some(by) ==> own_ids(e, by.keys) }

// ---------------------------------------------------------------
// File names (§5.7.3)
// ---------------------------------------------------------------

/// Where the file name begins in a path: after the last `/`.
pub open spec fn name_start(path: Name) -> int
    decreases path.len(),
{
    if path.len() == 0 || path.last() == '/' { path.len() as int } else { name_start(path.drop_last()) }
}

/// §5.7.3: "HASH.FILENAME.EXT". The digest stands before the file name and not before the directories that lead to it.
pub open spec fn with_digest(e: Env, h: Hash, path: Name) -> Name {
    path.take(name_start(path)) + (e.hex)(h) + "."@ + path.skip(name_start(path))
}

// ---------------------------------------------------------------
// Authentic: signed by a threshold (§5.3.4, §5.4.2, §5.5.3, §5.6.3)
// ---------------------------------------------------------------

/// `s` is a signature over `body` that verifies under a key the role trusts.
pub open spec fn vouches(e: Env, keys: Map<KeyId, Key>, role: RoleKeys, body: Body, s: Sig) -> bool {
    &&& role.keyids.contains(s.keyid)
    &&& keys.contains_key(s.keyid)
    &&& (e.verifies)(keys[s.keyid], (e.canonical)(body), s.sig)
}

/// The key IDs that vouch for `body`, each counted once: "each SIGNATURE which is counted towards the THRESHOLD MUST
/// have a unique KEYID" (§5.3.4).
pub open spec fn vouchers(e: Env, keys: Map<KeyId, Key>, role: RoleKeys, body: Body, sigs: Seq<Sig>) -> Seq<KeyId>
    decreases sigs.len(),
{
    if sigs.len() == 0 { seq![] } else {
        let before = vouchers(e, keys, role, body, sigs.drop_last());
        let s = sigs.last();
        if vouches(e, keys, role, body, s) && !before.contains(s.keyid) { before.push(s.keyid) } else { before }
    }
}

pub open spec fn meets(e: Env, keys: Map<KeyId, Key>, role: RoleKeys, body: Body, sigs: Seq<Sig>) -> bool {
    role.threshold > 0 && vouchers(e, keys, role, body, sigs).len() >= role.threshold
}

/// Signed as `root` requires of the top-level role `top`. Every key ID in `root` is that of its key, so the key IDs that are counted are of as many
/// different keys (`by_keys`).
pub open spec fn signed_for(e: Env, root: Root, top: Top, body: Body, sigs: Seq<Sig>) -> bool {
    root.roles.contains_key(top) && own_ids(e, root.keys) && meets(e, root.keys, root.roles[top], body, sigs)
}

/// §5.3.4: "signed by: (1) a THRESHOLD of keys specified in the trusted root metadata file (version N), and (2) a
/// THRESHOLD of keys specified in the new root metadata file being validated (version N+1)", and §5.3.5: "exactly the
/// version in the trusted root metadata (version N) incremented by one".
pub open spec fn succeeds(e: Env, old: Root, new: Signed<Root>) -> bool {
    &&& signed_for(e, old, Top::Root, Body::Root(new.signed), new.sigs)
    &&& signed_for(e, new.signed, Top::Root, Body::Root(new.signed), new.sigs)
    &&& new.signed.version == old.version + 1
}

/// Signed as the delegating role requires of its delegation `i`.
pub open spec fn signed_for_delegation(e: Env, by: Delegations, i: int, t: Signed<Targets>) -> bool {
    &&& 0 <= i < by.roles.len()
    &&& own_ids(e, by.keys)
    &&& meets(e, by.keys, by.roles[i].keys, Body::Targets(t.signed), t.sigs)
}

// ---------------------------------------------------------------
// Listed: what timestamp.json says of snapshot.json, and snapshot.json of every targets file
// ---------------------------------------------------------------

/// The file is the listed one: same version (§5.5.4, §5.6.4), same hash if one is listed (§5.5.2, §5.6.2), and no longer
/// than the listed length if there is one (§5.5.1, §5.6.1: "up to ... the number of bytes specified").
pub open spec fn as_listed(e: Env, m: Meta, bytes: Bytes, version: nat) -> bool {
    &&& version == m.version
    &&& (m.sha256 matches Some(h) ==> (e.sha256)(bytes) == h)
    &&& (m.length matches Some(n) ==> bytes.len() <= n)
}

pub open spec fn snapshot_json() -> Name { "snapshot.json"@ }
pub open spec fn targets_json() -> Name { "targets.json"@ }
pub open spec fn timestamp_json() -> Name { "timestamp.json"@ }
pub open spec fn root_json() -> Name { "root.json"@ }
pub open spec fn time_json() -> Name { "latest_known_time.json"@ }

/// Where a listing names a delegated role.
pub open spec fn role_json(role: Name) -> Name { role + ".json"@ }

/// §4.6: "this MUST only include a description of the snapshot.json file".
pub open spec fn only_snapshot(t: Listing) -> bool {
    forall|k: Name| #[trigger] t.meta.contains_key(k) <==> k == snapshot_json()
}

/// §5.5.5: no version goes back, and no file that was listed is missing.
pub open spec fn no_older(old: Listing, new: Listing) -> bool {
    forall|k: Name| #[trigger] old.meta.contains_key(k) ==> new.meta.contains_key(k) && old.meta[k].version <= new.meta[k].version
}

/// The keys (and how many of them) that sign for the timestamp and the snapshot, whatever their spelling.
pub open spec fn online_keys(r: Root, top: Top) -> Seq<Bytes> {
    if r.roles.contains_key(top) { keys_of(r.keys, r.roles[top].keyids) } else { seq![] }
}

/// The keys the listed key IDs name, up to the first that names none.
pub open spec fn keys_of(keys: Map<KeyId, Key>, ids: Seq<KeyId>) -> Seq<Bytes>
    decreases ids.len(),
{
    if ids.len() == 0 || !keys.contains_key(ids[0]) { seq![] } else { seq![keys[ids[0]].form] + keys_of(keys, ids.drop_first()) }
}

/// §5.3.11: "the timestamp and / or snapshot keys have been rotated".
pub open spec fn rotated(a: Root, b: Root) -> bool {
    online_keys(a, Top::Timestamp) != online_keys(b, Top::Timestamp) || online_keys(a, Top::Snapshot) != online_keys(b, Top::Snapshot)
}

// ---------------------------------------------------------------
// Facts
// ---------------------------------------------------------------

/// What the count means: that many different key IDs, each trusted for the role, each with a signature that verifies.
pub proof fn vouchers_distinct(e: Env, keys: Map<KeyId, Key>, role: RoleKeys, body: Body, sigs: Seq<Sig>)
    ensures
        vouchers(e, keys, role, body, sigs).no_duplicates(),
        forall|x: int| 0 <= x < vouchers(e, keys, role, body, sigs).len() ==>
            exists|i: int| 0 <= i < sigs.len() && vouches(e, keys, role, body, #[trigger] sigs[i])
                && sigs[i].keyid == #[trigger] vouchers(e, keys, role, body, sigs)[x],
    decreases sigs.len(),
{
    if sigs.len() > 0 {
        let before = vouchers(e, keys, role, body, sigs.drop_last());
        let all = vouchers(e, keys, role, body, sigs);
        vouchers_distinct(e, keys, role, body, sigs.drop_last());
        assert forall|x: int| 0 <= x < all.len() implies
            exists|i: int| 0 <= i < sigs.len() && vouches(e, keys, role, body, #[trigger] sigs[i]) && sigs[i].keyid == #[trigger] all[x] by {
            if x < before.len() {
                assert(all[x] == before[x]);
                let i = choose|i: int| 0 <= i < sigs.drop_last().len() && vouches(e, keys, role, body, #[trigger] sigs.drop_last()[i])
                    && sigs.drop_last()[i].keyid == before[x];
                assert(sigs[i] == sigs.drop_last()[i]);
            } else {
                assert(sigs[sigs.len() - 1] == sigs.last());
            }
        }
    }
}

/// §5.3.4: "a THRESHOLD of keys", said without counting key IDs: there are so many different keys, each trusted for the role under the ID that is
/// calculated from it, and each has signed.
pub open spec fn by_keys(e: Env, role: RoleKeys, body: Body, sigs: Seq<Sig>) -> bool {
    exists|ks: Seq<Key>| #[trigger] ks.no_duplicates() && role.threshold > 0 && ks.len() >= role.threshold
        && forall|x: int| 0 <= x < ks.len() ==> role.keyids.contains(key_id(e, #[trigger] ks[x])) && signed_with(e, ks[x], body, sigs)
}

pub open spec fn signed_with(e: Env, k: Key, body: Body, sigs: Seq<Sig>) -> bool {
    exists|i: int| 0 <= i < sigs.len() && (#[trigger] sigs[i]).keyid == key_id(e, k) && (e.verifies)(k, (e.canonical)(body), sigs[i].sig)
}

/// Where the key IDs are right, counting them counts keys. Two keys are different if TUF says so: one public key that a file lists twice, in two spellings or
/// once with a field more, is two keys with two key IDs.
proof fn ids_count_keys(e: Env, keys: Map<KeyId, Key>, role: RoleKeys, body: Body, sigs: Seq<Sig>)
    requires own_ids(e, keys), meets(e, keys, role, body, sigs),
    ensures by_keys(e, role, body, sigs),
{
    let ids = vouchers(e, keys, role, body, sigs);
    let ks = ids.map_values(|id: KeyId| keys[id]);
    vouchers_distinct(e, keys, role, body, sigs);
    assert forall|x: int| 0 <= x < ks.len() implies ids[x] == key_id(e, ks[x]) && role.keyids.contains(key_id(e, #[trigger] ks[x])) && signed_with(e, ks[x], body, sigs) by {
        let i = choose|i: int| 0 <= i < sigs.len() && vouches(e, keys, role, body, #[trigger] sigs[i]) && sigs[i].keyid == ids[x];
        assert(keys.contains_key(ids[x]));
        assert(sigs[i].keyid == key_id(e, ks[x]));
    }
    assert(ks.no_duplicates()) by {
        assert forall|x: int, y: int| 0 <= x < ks.len() && 0 <= y < ks.len() && x != y implies ks[x] != ks[y] by { assert(ids[x] != ids[y]); assert(ids[x] == key_id(e, ks[x])); assert(ids[y] == key_id(e, ks[y])); }
    }
}

/// What is signed as a root requires is signed by that many keys.
pub proof fn root_counts_keys(e: Env, root: Root, top: Top, body: Body, sigs: Seq<Sig>)
    requires signed_for(e, root, top, body, sigs),
    ensures by_keys(e, root.roles[top], body, sigs),
{
    ids_count_keys(e, root.keys, root.roles[top], body, sigs);
}

/// The same of a delegation.
pub proof fn delegation_counts_keys(e: Env, by: Delegations, i: int, doc: Signed<Targets>)
    requires signed_for_delegation(e, by, i, doc),
    ensures by_keys(e, by.roles[i].keys, Body::Targets(doc.signed), doc.sigs),
{
    ids_count_keys(e, by.keys, by.roles[i].keys, Body::Targets(doc.signed), doc.sigs);
}

} // verus!
