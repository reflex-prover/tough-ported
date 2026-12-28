//! Port of tough/src/schema/mod.rs: the schema objects as defined by the TUF spec, and the search for a target.
//!
//! [port, T2] JSON is the host's: a document is a value of these types plus `rest`, everything else its file says.
//! [port, T1] `HashMap` is `VecMap`, `BTreeSet` is `VecSet`. [port, T2] `Decoded<Hex>` is its bytes, `jiff::Timestamp`
//! is nanoseconds since the epoch, `Key` is its canonical form and what is compared of it.
use vstd::prelude::*;
use core::num::NonZeroU64;
use crate::protocol::Tuf as spec;
use crate::protocol::Tuf::{Name, TName};
use crate::protocol::Tuf::Env;
use crate::protocol::Tuf::search::{Found, Node, covers, delegates_to, hangs, lists, reached, reached_as, search, fresh_tree, search_from, some_pattern, some_prefix};
use super::error::{Error, Result};
use super::host::Host;
use super::map::{Same, VecMap, VecSet, same_bytes};
use super::text::{same_str, starts_with};

pub mod de;
pub mod verify;

verus! {

pub type Timestamp = i128;

#[derive(Clone, Copy)]
pub enum RoleType { Root, Snapshot, Targets, Timestamp, DelegatedTargets }

impl View for RoleType {
    type V = spec::Top;
    open spec fn view(&self) -> spec::Top {
        match self {
            RoleType::Root => spec::Top::Root,
            RoleType::Snapshot => spec::Top::Snapshot,
            RoleType::Targets => spec::Top::Targets,
            RoleType::Timestamp => spec::Top::Timestamp,
            RoleType::DelegatedTargets => spec::Top::Delegated,
        }
    }
}

impl Same for RoleType {
    // [port, T1]
    fn same(&self, other: &Self) -> (r: bool) {
        match (self, other) {
            (RoleType::Root, RoleType::Root) | (RoleType::Snapshot, RoleType::Snapshot) | (RoleType::Targets, RoleType::Targets)
            | (RoleType::Timestamp, RoleType::Timestamp) | (RoleType::DelegatedTargets, RoleType::DelegatedTargets) => true,
            _ => false,
        }
    }
}

/// A signed metadata object.
pub struct Signed<T> {
    pub signed: T,
    pub signatures: Vec<Signature>,
}

/// A signature and the key ID that made it.
pub struct Signature { pub keyid: Vec<u8>, pub sig: Vec<u8> }

impl View for Signature {
    type V = spec::Sig;
    open spec fn view(&self) -> spec::Sig { spec::Sig { keyid: self.keyid@, sig: self.sig@ } }
}

impl<T: View> View for Signed<T> {
    type V = spec::Signed<T::V>;
    open spec fn view(&self) -> spec::Signed<T::V> { spec::Signed { signed: self.signed@, sigs: self.signatures@.map_values(|s: Signature| s@) } }
}

/// [port, T2] `text` is the canonical form, and `form` what upstream's `==` compares: the kind of key, its octets, however they are spelled, and the other fields.
pub struct Key { pub text: Vec<u8>, pub form: Vec<u8> }

impl View for Key {
    type V = spec::Key;
    open spec fn view(&self) -> spec::Key { spec::Key { text: self.text@, form: self.form@ } }
}

pub open spec fn ids(v: Seq<Vec<u8>>) -> Seq<spec::KeyId> { v.map_values(|k: Vec<u8>| k@) }

/// The key IDs used for a role and the threshold of signatures required to validate it.
pub struct RoleKeys { pub keyids: Vec<Vec<u8>>, pub threshold: NonZeroU64 }

impl View for RoleKeys {
    type V = spec::RoleKeys;
    open spec fn view(&self) -> spec::RoleKeys { spec::RoleKeys { keyids: ids(self.keyids@), threshold: self.threshold@ as nat } }
}

pub struct Root {
    pub consistent_snapshot: bool,
    pub version: NonZeroU64,
    pub expires: Timestamp,
    pub keys: VecMap<Vec<u8>, Key>,
    pub roles: VecMap<RoleType, RoleKeys>,
    pub rest: Vec<u8>,
}

impl View for Root {
    type V = spec::Root;
    open spec fn view(&self) -> spec::Root {
        spec::Root {
            version: self.version@ as nat, expires: self.expires as int, consistent: self.consistent_snapshot,
            keys: self.keys@, roles: self.roles@, rest: self.rest@,
        }
    }
}

impl Root {
    /// The keys for a given role. [port, T3] upstream's `KeysIter`, collected: it ends at the first key ID without a key.
    // [port, T7]
    pub fn keys(&self, role: RoleType) -> (r: Vec<&Key>)
        ensures r@.map_values(|k: &Key| k.form@) == spec::online_keys(self@, role@),
    {
        let mut out: Vec<&Key> = Vec::new();
        let keyids = match self.roles.get(&role) {
            Some(role_keys) => &role_keys.keyids,
            None => { proof { assert(out@.map_values(|k: &Key| k.form@) =~= seq![]); } return out; }
        };
        let ghost all = ids(keyids@);
        let mut i = 0;
        proof { assert(all.skip(0) =~= all); assert(out@.map_values(|k: &Key| k.form@) =~= seq![]); }
        while i < keyids.len()
            invariant
                0 <= i <= keyids@.len(), all == ids(keyids@), self@.roles.contains_key(role@), all == self@.roles[role@].keyids,
                spec::keys_of(self.keys@, all) =~= out@.map_values(|k: &Key| k.form@) + spec::keys_of(self.keys@, all.skip(i as int)),
            decreases keyids@.len() - i,
        {
            proof { assert(all.skip(i as int).drop_first() =~= all.skip(i as int + 1)); assert(all.skip(i as int)[0] == keyids@[i as int]@); }
            match self.keys.get(&keyids[i]) {
                Some(key) => {
                    let ghost o = out@.map_values(|k: &Key| k.form@);
                    out.push(key);
                    proof { assert(out@.map_values(|k: &Key| k.form@) =~= o.push(key.form@)); }
                }
                None => {
                    proof { assert(out@.map_values(|k: &Key| k.form@) + Seq::<spec::Bytes>::empty() =~= out@.map_values(|k: &Key| k.form@)); }
                    return out;
                }
            }
            i += 1;
        }
        proof { assert(all.skip(all.len() as int) =~= seq![]); }
        out
    }
}

pub struct Hashes { pub sha256: Vec<u8> }

/// A metadata file in a `snapshot.json` and in a `timestamp.json` file.
pub struct Metafile {
    pub length: Option<u64>,
    pub hashes: Option<Hashes>,
    pub version: NonZeroU64,
    pub rest: Vec<u8>,
}

impl View for Metafile {
    type V = spec::Meta;
    open spec fn view(&self) -> spec::Meta {
        spec::Meta {
            version: self.version@ as nat,
            length: match self.length { Some(n) => Some(n as nat), None => None },
            sha256: match self.hashes { Some(h) => Some(h.sha256@), None => None },
            rest: self.rest@,
        }
    }
}

pub struct Snapshot { pub version: NonZeroU64, pub expires: Timestamp, pub meta: VecMap<String, Metafile>, pub rest: Vec<u8> }

impl View for Snapshot {
    type V = spec::Listing;
    open spec fn view(&self) -> spec::Listing {
        spec::Listing { version: self.version@ as nat, expires: self.expires as int, meta: self.meta@, rest: self.rest@ }
    }
}

/// Upstream's `Timestamp` role; the name is the time's here.
pub struct TimestampRole { pub version: NonZeroU64, pub expires: Timestamp, pub meta: VecMap<String, Metafile>, pub rest: Vec<u8> }

impl View for TimestampRole {
    type V = spec::Listing;
    open spec fn view(&self) -> spec::Listing {
        spec::Listing { version: self.version@ as nat, expires: self.expires as int, meta: self.meta@, rest: self.rest@ }
    }
}

/// target_name.rs
pub struct TargetName { pub raw: String, pub resolved: Option<String> }

impl View for TargetName {
    type V = spec::TName;
    open spec fn view(&self) -> spec::TName {
        spec::TName { raw: self.raw@, resolved: match self.resolved { None => self.raw@, Some(r) => r@ } }
    }
}

impl Same for TargetName {
    /// [port, T3] upstream derives `Eq` on both fields. `resolved` is a function of `raw`, so the two agree.
    fn same(&self, other: &Self) -> (r: bool) { self.raw == other.raw && same_str(self.resolved(), other.resolved()) }
}

impl TargetName {
    // [port, T7]
    pub fn raw(&self) -> (r: &str)
        ensures r@ == self@.raw,
    {
        &self.raw
    }

    // [port, T7]
    pub fn resolved(&self) -> (r: &str)
        ensures r@ == self@.resolved,
    {
        match &self.resolved { None => self.raw(), Some(resolved) => resolved.as_str() }
    }
}

pub struct Target { pub length: u64, pub hashes: Hashes, pub rest: Vec<u8> }

impl View for Target {
    type V = spec::Info;
    open spec fn view(&self) -> spec::Info { spec::Info { length: self.length as nat, sha256: self.hashes.sha256@, rest: self.rest@ } }
}

pub struct Targets {
    pub version: NonZeroU64,
    pub expires: Timestamp,
    pub targets: VecMap<TargetName, Target>,
    pub delegations: Option<Delegations>,
    pub rest: Vec<u8>,
}

impl View for Targets {
    type V = spec::Targets;
    open spec fn view(&self) -> spec::Targets {
        spec::Targets {
            version: self.version@ as nat, expires: self.expires as int, targets: self.targets@,
            delegations: match self.delegations { Some(d) => Some(d@), None => None }, rest: self.rest@,
        }
    }
}

pub struct Delegations { pub keys: VecMap<Vec<u8>, Key>, pub roles: Vec<DelegatedRole> }

impl View for Delegations {
    type V = spec::Delegations;
    open spec fn view(&self) -> spec::Delegations { spec::Delegations { keys: self.keys@, roles: self.roles@.map_values(|r: DelegatedRole| r@) } }
}

/// Each role delegated in a targets file is considered a delegated role
pub struct DelegatedRole {
    pub name: String,
    pub keyids: Vec<Vec<u8>>,
    pub threshold: NonZeroU64,
    pub paths: PathSet,
    /// Indicates whether subsequent delegations should be considered.
    pub terminating: bool,
    /// The targets that are signed by this role: not part of the document.
    pub targets: Option<Signed<Targets>>,
}

impl View for DelegatedRole {
    type V = spec::Delegated;
    open spec fn view(&self) -> spec::Delegated {
        spec::Delegated {
            name: self.name@, keys: spec::RoleKeys { keyids: ids(self.keyids@), threshold: self.threshold@ as nat },
            paths: self.paths@, terminating: self.terminating,
        }
    }
}

/// Specifies the target paths that a delegated role controls.
pub enum PathSet { Paths(Vec<PathPattern>), PathHashPrefixes(Vec<PathHashPrefix>) }

impl View for PathSet {
    type V = spec::Paths;
    open spec fn view(&self) -> spec::Paths {
        match self {
            PathSet::Paths(p) => spec::Paths::Patterns(p@.map_values(|x: PathPattern| x.value@)),
            PathSet::PathHashPrefixes(p) => spec::Paths::HashPrefixes(p@.map_values(|x: PathHashPrefix| x.0@)),
        }
    }
}

/// [port, T2] the compiled `GlobMatcher` is the host's.
pub struct PathPattern { pub value: String }

pub struct PathHashPrefix(pub String);

impl PathPattern {
    // [port, T2]
    fn matches_target_name<H: Host>(&self, host: &H, target_name: &TargetName) -> (r: bool)
        ensures r == (host.env().glob)(self.value@, target_name@.resolved),
    {
        // [fix F9]: a wildcard does not match a slash (the second argument)
        host.glob_match(self.value.as_str(), true, target_name.resolved())
    }
}

impl PathHashPrefix {
    pub fn value(&self) -> (r: &str)
        ensures r@ == self.0@,
    {
        &self.0
    }

    // [port, T2]
    fn matches_target_name<H: Host>(&self, host: &H, target_name: &TargetName) -> (r: bool)
        ensures r == self.0@.is_prefix_of((host.env().path_digest)(target_name@.resolved)),
    {
        let target_name_digest = host.path_digest(target_name.resolved());
        starts_with(target_name_digest.as_str(), self.value())
    }
}

impl PathSet {
    /// Given a `target_name`, returns whether or not this `PathSet` contains a pattern or hash
    /// prefix that matches.
    // [port, T2] [port, T7]
    fn matches_target_name<H: Host>(&self, host: &H, target_name: &TargetName) -> (r: bool)
        ensures r == covers(host.env(), self@, target_name@),
    {
        match self {
            Self::Paths(paths) => {
                let ghost ps = self@->Patterns_0;
                for i in 0..paths.len()
                    invariant self@ == spec::Paths::Patterns(ps), ps == paths@.map_values(|x: PathPattern| x.value@), forall|j: int| 0 <= j < i ==> !(host.env().glob)(#[trigger] ps[j], target_name@.resolved),
                {
                    if paths[i].matches_target_name(host, target_name) {
                        proof {
                            assert(ps[i as int] == paths@[i as int].value@);
                            assert((host.env().glob)(ps[i as int], target_name@.resolved));
                            assert(some_pattern(host.env(), ps, target_name@.resolved));
                        }
                        return true;
                    }
                    proof { assert(ps[i as int] == paths@[i as int].value@); }
                }
            }
            Self::PathHashPrefixes(path_prefixes) => {
                let ghost ps = self@->HashPrefixes_0;
                for i in 0..path_prefixes.len()
                    invariant self@ == spec::Paths::HashPrefixes(ps), ps == path_prefixes@.map_values(|x: PathHashPrefix| x.0@),
                        forall|j: int| 0 <= j < i ==> !(#[trigger] ps[j]).is_prefix_of((host.env().path_digest)(target_name@.resolved)),
                {
                    if path_prefixes[i].matches_target_name(host, target_name) {
                        proof {
                            assert(ps[i as int] == path_prefixes@[i as int].0@);
                            assert(ps[i as int].is_prefix_of((host.env().path_digest)(target_name@.resolved)));
                            assert(some_prefix(host.env(), ps, target_name@.resolved));
                        }
                        return true;
                    }
                    proof { assert(ps[i as int] == path_prefixes@[i as int].0@); }
                }
            }
        }
        false
    }
}

// ---------------------------------------------------------------
// The tree of loaded roles
// ---------------------------------------------------------------

/// The delegated roles that hang under `d`.
pub open spec fn kids(d: Option<Delegations>) -> Seq<Option<Node>>
    decreases d, 0nat,
{
    match d { Some(x) => roles_kids(x.roles@), None => seq![] }
}

pub open spec fn roles_kids(r: Seq<DelegatedRole>) -> Seq<Option<Node>>
    decreases r,
{
    if r.len() == 0 { seq![] } else {
        roles_kids(r.drop_last()).push(match r.last().targets { Some(t) => Some(tree(t)), None => None })
    }
}

/// What the client holds of a targets role and everything below it.
pub open spec fn tree(t: Signed<Targets>) -> Node
    decreases t,
{
    Node { doc: t@, kids: kids(t.signed.delegations) }
}

pub proof fn roles_kids_at(r: Seq<DelegatedRole>)
    ensures
        roles_kids(r).len() == r.len(),
        forall|i: int| 0 <= i < r.len() ==> #[trigger] roles_kids(r)[i] == (match r[i].targets { Some(t) => Some(tree(t)), None => None }),
    decreases r.len(),
{
    if r.len() > 0 {
        let f = r.drop_last();
        roles_kids_at(f);
        assert forall|i: int| 0 <= i < r.len() implies #[trigger] roles_kids(r)[i] == (match r[i].targets { Some(t) => Some(tree(t)), None => None }) by {
            if i < f.len() { assert(roles_kids(r)[i] == roles_kids(f)[i]); assert(f[i] == r[i]); }
        }
    }
}

/// `n` is what the client holds of this role, whatever its signatures.
pub open spec fn is_node(t: Targets, n: Node) -> bool { n.body() == t@ && n.kids == kids(t.delegations) }

pub proof fn node_shape(t: Targets, n: Node)
    requires is_node(t, n),
    ensures
        t.delegations matches Some(d) ==> n.kids.len() == d.roles@.len() && n.roles().len() == d.roles@.len()
            && (forall|i: int| 0 <= i < d.roles@.len() ==> #[trigger] n.roles()[i] == d.roles@[i]@)
            && (forall|i: int| 0 <= i < d.roles@.len() ==> #[trigger] n.kids[i] == (match d.roles@[i].targets { Some(t) => Some(tree(t)), None => None })),
        t.delegations is None ==> n.kids.len() == 0 && n.roles().len() == 0,
{
    reveal_with_fuel(kids, 1);
    if let Some(d) = t.delegations { roles_kids_at(d.roles@); }
}

/// The target is reached through delegation `i`.
pub open spec fn reached_at(e: Env, n: Node, name: TName, path: Set<Name>, i: int) -> bool {
    covers(e, n.roles()[i].paths, name) && !path.contains(n.roles()[i].name)
        && match n.kids[i] { Some(k) => reached(e, k, name, path.insert(n.roles()[i].name)), None => false }
}

/// `b` is `a` with more after it.
pub open spec fn longer<A>(a: Seq<A>, b: Seq<A>) -> bool { a.len() <= b.len() && forall|i: int| 0 <= i < a.len() ==> a[i] == #[trigger] b[i] }

pub open spec fn has_target(v: Seq<&TargetName>, from: int, name: TName) -> bool { exists|i: int| from <= i < v.len() && (#[trigger] v[i])@ == name }

pub open spec fn has_role(v: Seq<&String>, from: int, name: Name) -> bool { exists|i: int| from <= i < v.len() && (#[trigger] v[i])@ == name }

/// A loaded role is a part of the role it hangs on.
pub proof fn below(t: Targets, i: int)
    requires t.delegations is Some, 0 <= i < t.delegations->Some_0.roles@.len(), t.delegations->Some_0.roles@[i].targets is Some,
    ensures decreases_to!(t => t.delegations->Some_0.roles@[i].targets->Some_0.signed),
{
    let v = t.delegations->Some_0.roles;
    assert(decreases_to!(v => v@));
    assert(decreases_to!(v@ => v@[i]));
}

impl Targets {
    /// Given a target url, returns a reference to the Target struct or error if the target is
    /// unreachable.
    ///
    /// **Caution**: does not imply that delegations in this struct or any child are valid.
    // [port, T1] [port, T2]
    pub fn find_target<H: Host>(&self, host: &H, target_name: &TargetName, permissive: bool, Ghost(n): Ghost<Node>) -> (r: Result<&Target>)
        requires is_node(*self, n),
        ensures
            r matches Err(err) ==> err is TargetNotFound,
            permissive ==> (r is Ok <==> reached(host.env(), n, target_name@, set![])) && (r matches Ok(t) ==> reached_as(host.env(), n, target_name@, t@, set![])),
            !permissive ==> match r {
                Ok(t) => search(host.env(), n, target_name@, set![]) == Found::Hit(t@),
                Err(_) => !(search(host.env(), n, target_name@, set![]) is Hit),
            },
    {
        // The roles on the delegation path (specification 5.6.7.1). This breaks any cyclic delegation.
        let mut visited = VecSet::new();
        // terminated: set true when a terminating delegation is selected. No
        // subsequent delegations should be consulted.
        let mut terminated = false;
        self.find_target_from_role(host, target_name, &mut visited, &mut terminated, permissive, Ghost(n))
    }

    // [port, T1] [port, T2] [port, T4] [port, T7]
    fn find_target_from_role<H: Host>(&self, host: &H, target_name: &TargetName, visited: &mut VecSet, terminated: &mut bool, permissive: bool,
        Ghost(n): Ghost<Node>) -> (r: Result<&Target>)
        requires is_node(*self, n), !*old(terminated),
        ensures
            r matches Err(err) ==> visited@ == old(visited)@ && err is TargetNotFound,
            permissive ==> !*terminated && (r is Ok <==> reached(host.env(), n, target_name@, old(visited)@))
                && (r matches Ok(t) ==> reached_as(host.env(), n, target_name@, t@, old(visited)@)),
            !permissive ==> match r {
                Ok(t) => search(host.env(), n, target_name@, old(visited)@) == Found::Hit(t@),
                Err(_) => search(host.env(), n, target_name@, old(visited)@) == if *terminated { Found::Stop } else { Found::Miss },
            },
        decreases self,
    {
        proof { node_shape(*self, n); }
        if let Some(target) = self.targets.get(target_name) {
            return Ok(target);
        }
        let ghost e = host.env();
        let ghost path = visited@;
        let ghost name = target_name@;
        if let Some(delegations) = &self.delegations {
            let mut i = 0;
            while i < delegations.roles.len()
                invariant_except_break
                    !*terminated,
                    !permissive ==> search(e, n, name, path) == search_from(e, n, name, path, i as int),
                    permissive ==> forall|j: int| 0 <= j < i ==> !reached_at(e, n, name, path, j),
                invariant
                    0 <= i <= delegations.roles@.len(), self.delegations == Some(*delegations), is_node(*self, n),
                    n.kids.len() == delegations.roles@.len(), n.roles().len() == delegations.roles@.len(),
                    forall|j: int| 0 <= j < delegations.roles@.len() ==> #[trigger] n.roles()[j] == delegations.roles@[j]@,
                    forall|j: int| 0 <= j < delegations.roles@.len() ==> #[trigger] n.kids[j] == (match delegations.roles@[j].targets { Some(t) => Some(tree(t)), None => None }),
                    e == host.env(), name == target_name@, path == old(visited)@, visited@ == path, !n.body().targets.contains_key(name),
                ensures
                    permissive ==> !*terminated && forall|j: int| 0 <= j < n.kids.len() ==> !reached_at(e, n, name, path, j),
                    !permissive ==> search(e, n, name, path) == if *terminated { Found::Stop } else { Found::Miss },
                decreases delegations.roles@.len() - i,
            {
                let role = &delegations.roles[i];
                let ghost d = n.roles()[i as int];
                // If the target cannot match this DelegatedRole, then we do not want to recurse and
                // check any of its child roles either. If we have already visited this role, we
                // do not need to visit it again.
                if !role.paths.matches_target_name(host, target_name) || visited.contains(&role.name) {
                    proof { assert(!reached_at(e, n, name, path, i as int)); }
                    i += 1;
                    continue;
                }
                let targets = match &role.targets {
                    Some(targets) => targets,
                    None => {
                        proof { assert(!reached_at(e, n, name, path, i as int)); }
                        // [fix F2]: 5.6.7: "If any metadata requested ... cannot be downloaded nor validated, end the search and
                        // report that the target cannot be found." [fix F5]: so does a role that was loaded
                        // under another delegation; upstream passes it over.
                        if permissive { i += 1; continue; }
                        *terminated = true;
                        break;
                    }
                };
                visited.insert(role.name.clone());
                proof { below(*self, i as int); }
                if let Ok(target) = targets.signed.find_target_from_role(host, target_name, visited, terminated, permissive, Ghost(tree(*targets))) {
                    proof { if permissive { assert(reached_at(e, n, name, path, i as int)); } }
                    return Ok(target);
                }
                proof { if permissive { assert(!reached_at(e, n, name, path, i as int)); } }
                // [fix F5]: a role is visited once on the way down, not once in the whole search
                visited.remove(&role.name);
                proof { assert(path.insert(d.name).remove(d.name) =~= path); }
                if !permissive && *terminated {
                    // we encountered a terminating delegation, so we stop iterating immediately
                    break;
                }
                if role.terminating && !permissive {
                    // this role was terminating, so set terminated. This will cause all ancestors
                    // to stop iterating and return not-found.
                    *terminated = true;
                    break;
                }
                i += 1;
            }
            proof {
                if permissive && reached(e, n, name, path) {
                    let j = choose|j: int| 0 <= j < n.kids.len() && j < n.roles().len() && covers(e, n.roles()[j].paths, name) && !path.contains(n.roles()[j].name)
                        && match #[trigger] n.kids[j] { Some(k) => reached(e, k, name, path.insert(n.roles()[j].name)), None => false };
                    assert(reached_at(e, n, name, path, j));
                }
            }
        }
        Err(Error::TargetNotFound)
    }

    /// [port, T3] upstream's `targets_iter`, collected: the names of all targets and all delegated targets.
    // [port, T7]
    pub fn target_names<'a>(&'a self, out: &mut Vec<&'a TargetName>, Ghost(n): Ghost<Node>)
        requires is_node(*self, n),
        ensures
            longer(old(out)@, out@), forall|name: TName| #[trigger] lists(n, name) ==> has_target(out@, old(out)@.len() as int, name),
            forall|i: int| old(out)@.len() <= i < out@.len() ==> lists(n, (#[trigger] out@[i])@),
        decreases self,
    {
        proof { node_shape(*self, n); }
        let ghost from = out@.len() as int;
        let mut i = 0;
        while i < self.targets.len()
            invariant
                is_node(*self, n), from == old(out)@.len(), 0 <= i <= self.targets.size(), out@.len() == from + i, longer(old(out)@, out@),
                forall|j: int| 0 <= j < i ==> (#[trigger] out@[from + j])@ == self.targets.at(j).0@,
                forall|j: int| from <= j < out@.len() ==> self.targets@.contains_key((#[trigger] out@[j])@),
            decreases self.targets.size() - i,
        {
            out.push(self.targets.entry(i).0);
            i += 1;
        }
        proof {
            self.targets.covered();
            assert forall|name: TName| #[trigger] self.targets@.contains_key(name) implies has_target(out@, from, name) by {
                let j = choose|j: int| 0 <= j < self.targets.size() && (#[trigger] self.targets.at(j)).0@ == name;
                assert(out@[from + j]@ == name);
            }
        }
        if let Some(delegations) = &self.delegations {
            let mut i = 0;
            while i < delegations.roles.len()
                invariant
                    0 <= i <= delegations.roles@.len(), self.delegations == Some(*delegations), is_node(*self, n), from == old(out)@.len(), longer(old(out)@, out@),
                    n.kids.len() == delegations.roles@.len(),
                    forall|j: int| 0 <= j < delegations.roles@.len() ==> #[trigger] n.kids[j] == (match delegations.roles@[j].targets { Some(t) => Some(tree(t)), None => None }),
                    forall|name: TName| #[trigger] self.targets@.contains_key(name) ==> has_target(out@, from, name),
                    forall|j: int, name: TName| 0 <= j < i && n.kids[j] is Some && #[trigger] lists(n.kids[j]->Some_0, name) ==> has_target(out@, from, name),
                    forall|j: int| from <= j < out@.len() ==> lists(n, (#[trigger] out@[j])@),
                decreases delegations.roles@.len() - i,
            {
                if let Some(targets) = &delegations.roles[i].targets {
                    proof { below(*self, i as int); }
                    let ghost v = out@;
                    targets.signed.target_names(out, Ghost(tree(*targets)));
                    proof {
                        assert forall|name: TName| #[trigger] has_target(v, from, name) implies has_target(out@, from, name) by {
                            let j = choose|j: int| from <= j < v.len() && (#[trigger] v[j])@ == name;
                            assert(out@[j] == v[j]);
                        }
                        assert(n.kids[i as int] == Some(tree(*targets)));
                        assert forall|j: int| from <= j < out@.len() implies lists(n, (#[trigger] out@[j])@) by {
                            if j < v.len() { assert(out@[j] == v[j]); } else { assert(lists(tree(*targets), out@[j]@)); }
                        }
                    }
                }
                i += 1;
            }
            proof {
                assert forall|name: TName| #[trigger] lists(n, name) implies has_target(out@, from, name) by {
                    if !self.targets@.contains_key(name) {
                        let j = choose|j: int| 0 <= j < n.kids.len() && match #[trigger] n.kids[j] { Some(k) => lists(k, name), None => false };
                        assert(lists(n.kids[j]->Some_0, name));
                    }
                }
            }
        }
    }

    ///Returns a vec of all rolenames
    // [port, T7]
    pub fn role_names<'a>(&'a self, roles: &mut Vec<&'a String>, Ghost(n): Ghost<Node>)
        requires is_node(*self, n),
        ensures
            longer(old(roles)@, roles@), forall|name: Name| #[trigger] hangs(n, name) ==> has_role(roles@, old(roles)@.len() as int, name),
            forall|name: Name| #[trigger] delegates_to(n, name) ==> has_role(roles@, old(roles)@.len() as int, name),
            forall|i: int| old(roles)@.len() <= i < roles@.len() ==> delegates_to(n, (#[trigger] roles@[i])@),
        decreases self,
    {
        proof { node_shape(*self, n); }
        let ghost from = roles@.len() as int;
        if let Some(delegations) = &self.delegations {
            let mut i = 0;
            while i < delegations.roles.len()
                invariant
                    0 <= i <= delegations.roles@.len(), self.delegations == Some(*delegations), is_node(*self, n), from == old(roles)@.len(), longer(old(roles)@, roles@),
                    n.kids.len() == delegations.roles@.len(), n.roles().len() == delegations.roles@.len(),
                    forall|j: int| 0 <= j < delegations.roles@.len() ==> #[trigger] n.roles()[j] == delegations.roles@[j]@,
                    forall|j: int| 0 <= j < delegations.roles@.len() ==> #[trigger] n.kids[j] == (match delegations.roles@[j].targets { Some(t) => Some(tree(t)), None => None }),
                    forall|j: int| 0 <= j < i ==> has_role(roles@, from, (#[trigger] n.roles()[j]).name),
                    forall|j: int, name: Name| 0 <= j < i && n.kids[j] is Some && #[trigger] hangs(n.kids[j]->Some_0, name) ==> has_role(roles@, from, name),
                    forall|j: int, name: Name| 0 <= j < i && n.kids[j] is Some && #[trigger] delegates_to(n.kids[j]->Some_0, name) ==> has_role(roles@, from, name),
                    forall|j: int| from <= j < roles@.len() ==> delegates_to(n, (#[trigger] roles@[j])@),
                decreases delegations.roles@.len() - i,
            {
                let ghost v = roles@;
                roles.push(&delegations.roles[i].name);
                proof { assert(n.roles()[i as int] == delegations.roles@[i as int]@); assert(roles@[v.len() as int]@ == n.roles()[i as int].name); }
                if let Some(targets) = &delegations.roles[i].targets {
                    proof { below(*self, i as int); }
                    targets.signed.role_names(roles, Ghost(tree(*targets)));
                    proof { assert(n.kids[i as int] == Some(tree(*targets))); }
                }
                proof {
                    assert(roles@[v.len() as int]@ == n.roles()[i as int].name);
                    assert forall|name: Name| #[trigger] has_role(v, from, name) implies has_role(roles@, from, name) by {
                        let j = choose|j: int| from <= j < v.len() && (#[trigger] v[j])@ == name;
                        assert(roles@[j] == v[j]);
                    }
                    assert forall|j: int| from <= j < roles@.len() implies delegates_to(n, (#[trigger] roles@[j])@) by {
                        if j < v.len() { assert(roles@[j] == v[j]); }
                        else if j > v.len() { assert(delegates_to(n.kids[i as int]->Some_0, roles@[j]@)); }
                        else { assert(n.kids[i as int] == n.kids[i as int]); }
                    }
                }
                i += 1;
            }
            proof {
                assert forall|name: Name| #[trigger] hangs(n, name) implies has_role(roles@, from, name) by {
                    let j = choose|j: int| 0 <= j < n.kids.len() && j < n.roles().len() && match #[trigger] n.kids[j] { Some(k) => n.roles()[j].name == name || hangs(k, name), None => false };
                    if n.roles()[j].name != name { assert(hangs(n.kids[j]->Some_0, name)); }
                }
                assert forall|name: Name| #[trigger] delegates_to(n, name) implies has_role(roles@, from, name) by {
                    let j = choose|j: int| 0 <= j < n.kids.len() && j < n.roles().len()
                        && (n.roles()[j].name == name || match #[trigger] n.kids[j] { Some(k) => delegates_to(k, name), None => false });
                    if n.roles()[j].name != name { assert(delegates_to(n.kids[j]->Some_0, name)); }
                }
            }
        }
    }

    /// Calls `find_target` on each target (recursively provided by `targets_iter`). This
    /// proves that the target is either owned by us, or correctly matches through some hierarchy of
    /// [`PathSets`] below us. When called on the top level [`Targets`] of a repository, this proves
    /// that the ownership of each target is valid.
    // [port, T2] [port, T7]
    pub fn validate<H: Host>(&self, host: &H, Ghost(n): Ghost<Node>) -> (r: Result<()>)
        requires is_node(*self, n),
        ensures match r {
            Ok(_) => forall|name: TName| #[trigger] lists(n, name) ==> reached(host.env(), n, name, set![]),
            Err(err) => err is TargetNotFound && exists|name: TName| #[trigger] lists(n, name) && !reached(host.env(), n, name, set![]),
        },
    {
        let mut names: Vec<&TargetName> = Vec::new();
        self.target_names(&mut names, Ghost(n));
        let mut i = 0;
        while i < names.len()
            invariant
                is_node(*self, n), 0 <= i <= names@.len(), forall|j: int| 0 <= j < names@.len() ==> lists(n, (#[trigger] names@[j])@),
                forall|j: int| 0 <= j < i ==> reached(host.env(), n, (#[trigger] names@[j])@, set![]),
            decreases names@.len() - i,
        {
            if let Err(e) = self.find_target(host, names[i], true, Ghost(n)) { proof { assert(lists(n, names@[i as int]@)); } return Err(e); }
            i += 1;
        }
        proof {
            assert forall|name: TName| #[trigger] lists(n, name) implies reached(host.env(), n, name, set![]) by {
                assert(has_target(names@, 0, name));
                let j = choose|j: int| 0 <= j < names@.len() && (#[trigger] names@[j])@ == name;
            }
        }
        Ok(())
    }

    /// [fix F8]: the earliest date of this file and of the roles below it
    pub fn earliest_expiration(&self, Ghost(n): Ghost<Node>) -> (r: Timestamp)
        requires is_node(*self, n),
        ensures forall|t: int| t < r <==> #[trigger] fresh_tree(n, t),
        decreases self,
    {
        proof { node_shape(*self, n); }
        let mut earliest = self.expires;
        if let Some(delegations) = &self.delegations {
            let mut i = 0;
            while i < delegations.roles.len()
                invariant
                    0 <= i <= delegations.roles@.len(), self.delegations == Some(*delegations), is_node(*self, n),
                    n.kids.len() == delegations.roles@.len(), earliest <= self.expires,
                    forall|j: int| 0 <= j < delegations.roles@.len() ==> #[trigger] n.kids[j] == (match delegations.roles@[j].targets { Some(t) => Some(tree(t)), None => None }),
                    forall|t: int| fresh_tree(n, t) ==> t < earliest,
                    forall|t: int, j: int| #![trigger n.kids[j], fresh_tree(n.kids[j]->Some_0, t)]
                        0 <= j < i && t < earliest && n.kids[j] is Some ==> fresh_tree(n.kids[j]->Some_0, t),
                decreases delegations.roles@.len() - i,
            {
                if let Some(targets) = &delegations.roles[i].targets {
                    proof { below(*self, i as int); }
                    let below = targets.signed.earliest_expiration(Ghost(tree(*targets)));
                    proof {
                        assert forall|t: int| fresh_tree(n, t) implies t < below by {
                            assert(n.kids[i as int] == Some(tree(*targets)));
                            assert(fresh_tree(tree(*targets), t));
                        }
                    }
                    if below < earliest { earliest = below; }
                }
                i += 1;
            }
        }
        proof {
            assert forall|t: int| t < earliest implies #[trigger] fresh_tree(n, t) by {
                assert forall|i: int| 0 <= i < n.kids.len() implies match #[trigger] n.kids[i] { Some(k) => fresh_tree(k, t), None => true } by {
                    if n.kids[i] is Some { assert(fresh_tree(n.kids[i]->Some_0, t)); }
                }
            }
        }
        earliest
    }
}

} // verus!
