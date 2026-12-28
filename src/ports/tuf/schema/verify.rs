//! Port of tough/src/schema/verify.rs.
use vstd::prelude::*;
use crate::protocol::Tuf as spec;
use crate::protocol::Tuf::{Body, Call, Env, KeyId, Sig, Top, meets, signed_for, vouchers, vouches};
use crate::protocol::Tuf::client::{Reason, repeats};
use super::{Delegations, Key, Root, RoleType, Signature, Signed, Snapshot, Targets, Timestamp, TimestampRole, ids};
use super::super::error::{Error, Result};
use super::super::host::Host;
use super::super::map::{VecMap, same_bytes};

verus! {

/// Common trait implemented by all roles.
pub trait Role: View {
    spec fn top() -> Top;
    spec fn body(v: Self::V) -> Body;
    spec fn expires_at(v: Self::V) -> int;

    /// `Self::TYPE`
    // [port, T2]
    fn role_type() -> (r: RoleType)
        ensures r@ == Self::top();
    // [port, T2]
    fn expires(&self) -> (r: Timestamp)
        ensures r as int == Self::expires_at(self@);
    /// A deterministic JSON serialization used when calculating the digest of a metadata object.
    // [port, T2]
    fn canonical_form<H: Host>(&self, host: &H) -> (r: Option<Vec<u8>>)
        ensures r matches Some(b) ==> b@ == (host.env().canonical)(Self::body(self@)), r is None ==> host.env().fails.contains(Call::Canonical(Self::body(self@)));
}

impl Role for Root {
    open spec fn top() -> Top { Top::Root }
    open spec fn body(v: spec::Root) -> Body { Body::Root(v) }
    open spec fn expires_at(v: spec::Root) -> int { v.expires }
    // [port, T2]
    fn role_type() -> (r: RoleType) { RoleType::Root }
    fn expires(&self) -> (r: Timestamp) { self.expires }
    // [port, T2]
    fn canonical_form<H: Host>(&self, host: &H) -> (r: Option<Vec<u8>>) { host.canonical_root(self) }
}

impl Role for TimestampRole {
    open spec fn top() -> Top { Top::Timestamp }
    open spec fn body(v: spec::Listing) -> Body { Body::Timestamp(v) }
    open spec fn expires_at(v: spec::Listing) -> int { v.expires }
    // [port, T2]
    fn role_type() -> (r: RoleType) { RoleType::Timestamp }
    fn expires(&self) -> (r: Timestamp) { self.expires }
    // [port, T2]
    fn canonical_form<H: Host>(&self, host: &H) -> (r: Option<Vec<u8>>) { host.canonical_timestamp(self) }
}

impl Role for Snapshot {
    open spec fn top() -> Top { Top::Snapshot }
    open spec fn body(v: spec::Listing) -> Body { Body::Snapshot(v) }
    open spec fn expires_at(v: spec::Listing) -> int { v.expires }
    // [port, T2]
    fn role_type() -> (r: RoleType) { RoleType::Snapshot }
    fn expires(&self) -> (r: Timestamp) { self.expires }
    // [port, T2]
    fn canonical_form<H: Host>(&self, host: &H) -> (r: Option<Vec<u8>>) { host.canonical_snapshot(self) }
}

impl Role for Targets {
    open spec fn top() -> Top { Top::Targets }
    open spec fn body(v: spec::Targets) -> Body { Body::Targets(v) }
    open spec fn expires_at(v: spec::Targets) -> int { v.expires }
    // [port, T2]
    fn role_type() -> (r: RoleType) { RoleType::Targets }
    fn expires(&self) -> (r: Timestamp) { self.expires }
    // [port, T2]
    fn canonical_form<H: Host>(&self, host: &H) -> (r: Option<Vec<u8>>) { host.canonical_targets(self) }
}

/// Why the file is refused when `verify_role` gives this error for a document that says `b`.
pub open spec fn unverified(err: Error, b: Body) -> Reason { if err is JsonSerialization { Reason::Host(Call::Canonical(b)) } else { Reason::Signatures } }

pub open spec fn sigs(v: Seq<Signature>) -> Seq<Sig> { v.map_values(|s: Signature| s@) }

/// `ids.contains(id)`
// [port, T1]
fn contains_id(list: &Vec<Vec<u8>>, id: &Vec<u8>) -> (r: bool)
    ensures r == ids(list@).contains(id@),
{
    let ghost l = ids(list@);
    let mut i = 0;
    while i < list.len()
        invariant 0 <= i <= list@.len(), l == ids(list@), forall|j: int| 0 <= j < i ==> #[trigger] l[j] != id@,
        decreases list@.len() - i,
    {
        proof { assert(l[i as int] == list@[i as int]@); }
        if same_bytes(&list[i], id) { return true; }
        i += 1;
    }
    proof { if l.contains(id@) { let j = choose|j: int| 0 <= j < l.len() && l[j] == id@; assert(l[j] != id@); } }
    false
}

/// Every voucher has signed.
proof fn vouchers_signed(e: Env, keys: Map<KeyId, spec::Key>, role: spec::RoleKeys, body: Body, s: Seq<Sig>, id: KeyId)
    requires vouchers(e, keys, role, body, s).contains(id),
    ensures exists|j: int| 0 <= j < s.len() && (#[trigger] s[j]).keyid == id,
{
    spec::vouchers_distinct(e, keys, role, body, s);
    let v = vouchers(e, keys, role, body, s);
    let x = choose|x: int| 0 <= x < v.len() && v[x] == id;
    let j = choose|j: int| 0 <= j < s.len() && vouches(e, keys, role, body, #[trigger] s[j]) && s[j].keyid == v[x];
    assert(s[j].keyid == id);
}

/// The error says what is wrong with the signatures: a key ID comes twice, or too few of the role's keys have signed.
pub open spec fn unmet(e: Env, err: Error, keys: Map<KeyId, spec::Key>, role: spec::RoleKeys, body: Body, s: Seq<Sig>) -> bool {
    match err { Error::DuplicateKeyId => repeats(s), Error::SignatureThreshold => !meets(e, keys, role, body, s), _ => false }
}

/// [port, T3] the loop of upstream's two `verify_role` functions, once: `threshold` different keys of `keyids` have signed.
// [port, T1] [port, T2] [port, T4] [port, T7]
fn check_threshold<H: Host>(host: &H, keys: &VecMap<Vec<u8>, Key>, keyids: &Vec<Vec<u8>>, threshold: u64, data: &Vec<u8>,
    signatures: &Vec<Signature>, Ghost(body): Ghost<Body>) -> (r: Result<()>)
    requires data@ == (host.env().canonical)(body), threshold > 0,
    ensures
        r is Ok ==> meets(host.env(), keys@, spec::RoleKeys { keyids: ids(keyids@), threshold: threshold as nat }, body, sigs(signatures@))
            && !repeats(sigs(signatures@)),
        r matches Err(err) ==> !(err is JsonSerialization) && (repeats(sigs(signatures@))
            || !meets(host.env(), keys@, spec::RoleKeys { keyids: ids(keyids@), threshold: threshold as nat }, body, sigs(signatures@))),
        r matches Err(err) ==> unmet(host.env(), err, keys@, spec::RoleKeys { keyids: ids(keyids@), threshold: threshold as nat }, body, sigs(signatures@)),
{
    let ghost e = host.env();
    let ghost role = spec::RoleKeys { keyids: ids(keyids@), threshold: threshold as nat };
    let ghost all = sigs(signatures@);
    let mut valid: u64 = 0;
    let mut contained_keyids: Vec<Vec<u8>> = Vec::new();
    let mut i = 0;
    proof { assert(all.take(0) =~= seq![]); assert(ids(contained_keyids@) =~= seq![]); }
    while i < signatures.len()
        invariant
            0 <= i <= signatures@.len(), all == sigs(signatures@), e == host.env(), role.keyids == ids(keyids@),
            data@ == (e.canonical)(body),
            valid == vouchers(e, keys@, role, body, all.take(i as int)).len(), valid <= i,
            contained_keyids@.len() == i,
            forall|j: int| 0 <= j < i ==> #[trigger] ids(contained_keyids@)[j] == all[j].keyid,
            forall|x: int, y: int| 0 <= x < y < i ==> (#[trigger] all[x]).keyid != (#[trigger] all[y]).keyid,
        decreases signatures@.len() - i,
    {
        let signature = &signatures[i];
        let ghost s = all[i as int];
        let ghost seen = ids(contained_keyids@);
        proof {
            assert(s == signature@);
            assert(all.take(i as int + 1).drop_last() =~= all.take(i as int));
            assert(all.take(i as int + 1).last() == s);
        }
        if contains_id(&contained_keyids, &signature.keyid) {
            proof {
                let j = choose|j: int| 0 <= j < seen.len() && seen[j] == signature.keyid@;
                assert(all[j].keyid == all[i as int].keyid);
            }
            return Err(Error::DuplicateKeyId);
        }
        proof {
            assert forall|j: int| 0 <= j < i implies (#[trigger] all[j]).keyid != s.keyid by { assert(seen[j] == all[j].keyid); assert(seen.contains(seen[j])); }
            if vouchers(e, keys@, role, body, all.take(i as int)).contains(s.keyid) {
                vouchers_signed(e, keys@, role, body, all.take(i as int), s.keyid);
                let j = choose|j: int| 0 <= j < all.take(i as int).len() && (#[trigger] all.take(i as int)[j]).keyid == s.keyid;
                assert(all[j].keyid == s.keyid);
            }
        }
        contained_keyids.push(signature.keyid.clone());
        proof {
            let now = ids(contained_keyids@);
            assert forall|j: int| 0 <= j < i + 1 implies #[trigger] now[j] == all[j].keyid by {
                if j < i { assert(now[j] == seen[j]); } else { assert(contained_keyids@[j]@ == signature.keyid@); }
            }
        }
        if contains_id(keyids, &signature.keyid) {
            if let Some(key) = keys.get(&signature.keyid) {
                if host.verify(key, data, &signature.sig) {
                    // we have ensured that this keyid is not already present
                    valid += 1;
                }
            }
        }
        i += 1;
    }
    proof {
        assert(all.take(all.len() as int) =~= all);
    }
    if valid >= threshold { Ok(()) } else { Err(Error::SignatureThreshold) }
}

impl Root {
    /// Checks that the given metadata role is valid based on a threshold of key signatures.
    // [port, T2] [port, T3] [port, T4]
    pub fn verify_role<H: Host, T: Role>(&self, host: &H, role: &Signed<T>) -> (r: Result<()>)
        ensures
            // The key IDs of this root are not looked at here: they were when it was read (`own_ids`, de.rs).
            r is Ok ==> self@.roles.contains_key(T::top()) && meets(host.env(), self@.keys, self@.roles[T::top()], T::body(role.signed@), role@.sigs) && !repeats(role@.sigs),
            r matches Err(err) ==> if err is JsonSerialization { host.env().fails.contains(Call::Canonical(T::body(role.signed@))) } else {
                repeats(role@.sigs) || !signed_for(host.env(), self@, T::top(), T::body(role.signed@), role@.sigs)
            },
            // Which error it is.
            r matches Err(err) ==> err is JsonSerialization || err is MissingRole && !self@.roles.contains_key(T::top())
                || self@.roles.contains_key(T::top()) && unmet(host.env(), err, self@.keys, self@.roles[T::top()], T::body(role.signed@), role@.sigs),
    {
        let role_keys = match self.roles.get(&T::role_type()) { Some(k) => k, None => return Err(Error::MissingRole) };
        let data = match role.signed.canonical_form(host) { Some(d) => d, None => return Err(Error::JsonSerialization) };
        check_threshold(host, &self.keys, &role_keys.keyids, role_keys.threshold.get(), &data, &role.signatures, Ghost(T::body(role.signed@)))
    }
}

/// The first delegation with this name.
pub open spec fn first_named(d: spec::Delegations, name: Seq<char>, i: int) -> bool {
    0 <= i < d.roles.len() && d.roles[i].name == name && forall|j: int| 0 <= j < i ==> (#[trigger] d.roles[j]).name != name
}

impl Delegations {
    /// Verifies that roles matches contain valid keys
    // [port, T2] [port, T3] [port, T4] [port, T7]
    pub fn verify_role<H: Host>(&self, host: &H, role: &Signed<Targets>, name: &String, Ghost(at): Ghost<int>) -> (r: Result<()>)
        requires first_named(self@, name@, at),
        ensures
            r is Ok ==> meets(host.env(), self@.keys, self@.roles[at].keys, Body::Targets(role.signed@), role@.sigs) && !repeats(role@.sigs),
            r matches Err(err) ==> if err is JsonSerialization { host.env().fails.contains(Call::Canonical(Body::Targets(role.signed@))) } else {
                repeats(role@.sigs) || !spec::signed_for_delegation(host.env(), self@, at, role@)
            },
            r matches Err(err) ==> err is JsonSerialization || unmet(host.env(), err, self@.keys, self@.roles[at].keys, Body::Targets(role.signed@), role@.sigs),
    {
        let mut i = 0;
        while i < self.roles.len()
            invariant 0 <= i <= self.roles@.len(), first_named(self@, name@, at), forall|j: int| 0 <= j < i ==> (#[trigger] self@.roles[j]).name != name@,
            decreases self.roles@.len() - i,
        {
            let role_keys = &self.roles[i];
            proof { assert(self@.roles[i as int] == role_keys@); }
            if role_keys.name == *name {
                proof { assert(self@.roles[at].name == name@); assert(i == at); }
                let data = match role.signed.canonical_form(host) { Some(d) => d, None => return Err(Error::JsonSerialization) };
                return check_threshold(host, &self.keys, &role_keys.keyids, role_keys.threshold.get(), &data, &role.signatures,
                    Ghost(Body::Targets(role.signed@)));
            }
            i += 1;
        }
        proof { assert(self@.roles[at].name == name@); }
        Err(Error::RoleNotFound)
    }
}

} // verus!
