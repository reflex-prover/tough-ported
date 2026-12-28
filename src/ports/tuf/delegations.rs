//! Port of tough/src/lib.rs, the part that loads targets.json and the delegated roles.
use vstd::prelude::*;
use crate::protocol::Tuf as spec;
use crate::protocol::Tuf::*;
use crate::protocol::Tuf::client::*;
use crate::protocol::Tuf::search::*;
use super::coupling::*;
use super::datastore::*;
use super::error::{Error, Result};
use super::given::*;
use super::host::*;
use super::io::*;
use super::load::*;
use super::map::{VecMap, VecSet};
use super::schema::{self, DelegatedRole, RoleType, Signed, kids, roles_kids, roles_kids_at, tree};
use super::schema::de::targets_from_slice;
use super::schema::verify::{Role, first_named, unverified};
use super::text::{concat, decimal_plain, file_name, same_str, split_at_dot};

verus! {

broadcast use io_facts;

// ---------------------------------------------------------------
// File names
// ---------------------------------------------------------------

/// The file name of a role would be that of a top-level role or of a file of the datastore.
// [port, T7]
pub fn is_reserved(file: &str) -> (r: bool)
    ensures r == reserved(file@),
{
    same_str(file, "root") || same_str(file, "timestamp") || same_str(file, "snapshot") || same_str(file, "targets")
        || same_str(file, "latest_known_time")
}

/// The file of a role, as `load_delegations` and the cache name it.
pub open spec fn role_file(consistent: bool, version: nat, enc: Name) -> Name {
    if consistent { decimal(version) + "."@ + (enc + ".json"@) } else { enc + ".json"@ }
}

proof fn same_stem(a: Name, b: Name)
    requires a + ".json"@ == b + ".json"@,
    ensures a == b,
{
    let (x, y) = (a + ".json"@, b + ".json"@);
    assert(x.len() == a.len() + ".json"@.len() && y.len() == b.len() + ".json"@.len());
    assert forall|i: int| 0 <= i < a.len() implies a[i] == b[i] by { assert(x[i] == a[i] && y[i] == b[i]); }
    assert(a =~= b);
}

/// A role that is not reserved has a file of its own.
pub proof fn own_file(consistent: bool, version: nat, enc: Name)
    requires !reserved(enc),
    ensures
        !kept_file(role_file(consistent, version, enc)),
        role_file(consistent, version, enc) != timestamp_json(),
        forall|v: nat| #[trigger] decimal(v) + "."@ + snapshot_json() != role_file(consistent, version, enc) || !consistent,
        forall|v: nat| #[trigger] decimal(v) + "."@ + targets_json() != role_file(consistent, version, enc) || !consistent,
        !consistent ==> role_file(consistent, version, enc) != snapshot_json() && role_file(consistent, version, enc) != targets_json(),
{
    reveal_strlit("root.json"); reveal_strlit("timestamp.json"); reveal_strlit("snapshot.json"); reveal_strlit("targets.json");
    reveal_strlit("latest_known_time.json"); reveal_strlit(".json");
    reveal_strlit("root"); reveal_strlit("timestamp"); reveal_strlit("snapshot"); reveal_strlit("targets"); reveal_strlit("latest_known_time");
    assert("root"@ + ".json"@ =~= root_json());
    assert("timestamp"@ + ".json"@ =~= timestamp_json());
    assert("snapshot"@ + ".json"@ =~= snapshot_json());
    assert("targets"@ + ".json"@ =~= targets_json());
    assert("latest_known_time"@ + ".json"@ =~= time_json());
    let f = enc + ".json"@;
    if f == root_json() { same_stem(enc, "root"@); }
    if f == timestamp_json() { same_stem(enc, "timestamp"@); }
    if f == snapshot_json() { same_stem(enc, "snapshot"@); }
    if f == targets_json() { same_stem(enc, "targets"@); }
    if f == time_json() { same_stem(enc, "latest_known_time"@); }
    if consistent {
        decimal_plain(version);
        assert(role_file(consistent, version, enc)[0] == decimal(version)[0]);
        assert forall|v: nat| #[trigger] decimal(v) + "."@ + snapshot_json() != role_file(consistent, version, enc) by {
            decimal_plain(v);
            if decimal(v) + "."@ + snapshot_json() == decimal(version) + "."@ + f { split_at_dot(decimal(v), decimal(version), snapshot_json(), f); }
        }
        assert forall|v: nat| #[trigger] decimal(v) + "."@ + targets_json() != role_file(consistent, version, enc) by {
            decimal_plain(v);
            if decimal(v) + "."@ + targets_json() == decimal(version) + "."@ + f { split_at_dot(decimal(v), decimal(version), targets_json(), f); }
        }
    }
}

// ---------------------------------------------------------------
// The tree under construction
// ---------------------------------------------------------------

/// Every role that is left out below `n` is not listed or is in `l`.
pub open spec fn whole_in(n: Node, l: Set<Name>, listed: Map<Name, Meta>) -> bool
    decreases n,
{
    forall|i: int| 0 <= i < n.kids.len() && i < n.roles().len() ==> match #[trigger] n.kids[i] {
        Some(k) => whole_in(k, l, listed),
        None => !listed.contains_key(role_json(n.roles()[i].name)) || l.contains(n.roles()[i].name),
    }
}

/// The role of delegation `i` is in its place.
pub open spec fn placed(k: Option<Node>, by: Delegations, i: int, acc: Set<Accepted>, l: Set<Name>, listed: Map<Name, Meta>) -> bool {
    match k {
        Some(k) => accepted_for(acc, by, i, k.doc) && grown(k, acc) && whole_in(k, l, listed),
        None => !listed.contains_key(role_json(by.roles[i].name)) || l.contains(by.roles[i].name),
    }
}

/// `name` is the role of one of the delegations or hangs below one.
pub open spec fn found_in(ks: Seq<Option<Node>>, by: Delegations, name: Name) -> bool {
    exists|i: int| 0 <= i < ks.len() && i < by.roles.len() && match #[trigger] ks[i] {
        Some(k) => by.roles[i].name == name || hangs(k, name),
        None => false,
    }
}

proof fn grown_more(n: Node, a: Set<Accepted>, b: Set<Accepted>)
    requires grown(n, a), a.subset_of(b),
    ensures grown(n, b),
    decreases n,
{
    assert forall|i: int| 0 <= i < n.kids.len() implies match #[trigger] n.kids[i] {
        Some(k) => accepted_for(b, n.body().delegations->Some_0, i, k.doc) && grown(k, b), None => true } by {
        if let Some(k) = n.kids[i] {
            grown_more(k, a, b);
            accepted_more(a, b, n.body().delegations->Some_0, i, k.doc);
        }
    }
}

proof fn accepted_more(a: Set<Accepted>, b: Set<Accepted>, by: Delegations, i: int, doc: spec::Signed<Targets>)
    requires accepted_for(a, by, i, doc), a.subset_of(b),
    ensures accepted_for(b, by, i, doc),
{
    let x = choose|x: Accepted| #[trigger] a.contains(x) && x.by == by && x.i == i && x.file.doc == doc;
    assert(b.contains(x));
}

proof fn whole_in_more(n: Node, l: Set<Name>, m: Set<Name>, listed: Map<Name, Meta>)
    requires whole_in(n, l, listed), l.subset_of(m),
    ensures whole_in(n, m, listed),
    decreases n,
{
    assert forall|i: int| 0 <= i < n.kids.len() && i < n.roles().len() implies match #[trigger] n.kids[i] {
        Some(k) => whole_in(k, m, listed),
        None => !listed.contains_key(role_json(n.roles()[i].name)) || m.contains(n.roles()[i].name) } by {
        if let Some(k) = n.kids[i] { whole_in_more(k, l, m, listed); }
    }
}

proof fn placed_more(k: Option<Node>, by: Delegations, i: int, a: Set<Accepted>, b: Set<Accepted>, l: Set<Name>, m: Set<Name>, listed: Map<Name, Meta>)
    requires placed(k, by, i, a, l, listed), a.subset_of(b), l.subset_of(m),
    ensures placed(k, by, i, b, m, listed),
{
    if let Some(k) = k { accepted_more(a, b, by, i, k.doc); grown_more(k, a, b); whole_in_more(k, l, m, listed); }
}

/// Once every name in `l` hangs in the tree, nothing is left out without a reason.
proof fn whole_at_last(n: Node, top: Node, l: Set<Name>, listed: Map<Name, Meta>)
    requires whole_in(n, l, listed), forall|x: Name| #[trigger] l.contains(x) ==> !listed.contains_key(role_json(x)) || hangs(top, x),
    ensures whole(n, top, listed),
    decreases n,
{
    assert forall|i: int| 0 <= i < n.kids.len() && i < n.roles().len() implies match #[trigger] n.kids[i] {
        Some(k) => whole(k, top, listed),
        None => !listed.contains_key(role_json(n.roles()[i].name)) || hangs(top, n.roles()[i].name) } by {
        if let Some(k) = n.kids[i] { whole_at_last(k, top, l, listed); }
    }
}

/// The listed files whose roles are not loaded: what bounds the recursion.
pub open spec fn left(listed: Map<Name, Meta>, l: Set<Name>) -> Set<Name> {
    listed.dom().filter(|f: Name| !names_role(l, f))
}

pub open spec fn names_role(l: Set<Name>, file: Name) -> bool { exists|x: Name| #[trigger] l.contains(x) && role_json(x) == file }

proof fn fewer_left(listed: Map<Name, Meta>, l: Set<Name>, m: Set<Name>)
    requires l.subset_of(m),
    ensures left(listed, m).len() <= left(listed, l).len(),
{
    assert(left(listed, m).subset_of(left(listed, l))) by {
        assert forall|f: Name| left(listed, m).contains(f) implies left(listed, l).contains(f) by {
            if names_role(l, f) { let x = choose|x: Name| #[trigger] l.contains(x) && role_json(x) == f; assert(m.contains(x)); }
        }
    }
    vstd::set_lib::lemma_len_subset(left(listed, m), left(listed, l));
}

proof fn one_less(listed: Map<Name, Meta>, l: Set<Name>, name: Name)
    requires listed.contains_key(role_json(name)), !l.contains(name),
    ensures left(listed, l.insert(name)).len() < left(listed, l).len(),
{
    let (a, b) = (left(listed, l), left(listed, l.insert(name)));
    let f = role_json(name);
    fewer_left(listed, l, l.insert(name));
    assert(l.insert(name).contains(name));
    assert(!b.contains(f));
    assert(a.contains(f)) by {
        if names_role(l, f) { let x = choose|x: Name| #[trigger] l.contains(x) && role_json(x) == f; same_stem(x, name); }
    }
    assert(b.subset_of(a.remove(f))) by {
        assert forall|g: Name| #[trigger] b.contains(g) implies a.remove(f).contains(g) by {
            if names_role(l, g) { let x = choose|x: Name| #[trigger] l.contains(x) && role_json(x) == g; assert(l.insert(name).contains(x)); }
        }
    }
    vstd::set_lib::lemma_len_subset(b, a.remove(f));
}

/// A loaded role with nothing below it yet.
pub struct Fresh(pub Signed<schema::Targets>);

impl View for Fresh {
    type V = (spec::Signed<Targets>, bool);
    open spec fn view(&self) -> (spec::Signed<Targets>, bool) { (self.0@, bare(self.0.signed)) }
}

// ---------------------------------------------------------------
// Loading
// ---------------------------------------------------------------

/// The roles delegated by `by` may be loaded now.
pub open spec fn may_load(s: Client, by: Delegations, sn: spec::Signed<Listing>, ee: ExpirationEnforcement, start: schema::Timestamp) -> bool {
    s.cycle matches Some(y) && begun(y, ee, start) && y.tree is None && y.targets is Some && delegates(y, by)
        && y.snapshot is Some && y.snapshot->Some_0.doc == sn
}

/// The cycle was begun with these settings for roles.
pub open spec fn set_so(s: Client, consistent: bool, metadata: Place, max: u64) -> bool {
    s.cycle matches Some(y) && y.root().consistent == consistent && y.plan.metadata == metadata && y.plan.max_targets == max
}

/// Only roles were accepted between `s` and `t`.
pub open spec fn more_roles(s: Client, t: Client) -> bool {
    s.cycle matches Some(y) && t.cycle matches Some(z) && y.accepted.subset_of(z.accepted)
        && t == (Client { cycle: Some(Cycle { accepted: z.accepted, ..y }), ..s })
}

/// `m` has a file for every accepted role, and all of them are listed and have names of their own.
pub open spec fn role_bytes(e: Env, m: Map<Name, Bytes>, acc: Set<Accepted>, listed: Map<Name, Meta>) -> bool {
    &&& forall|r: Name| #[trigger] m.contains_key(r) ==> !reserved((e.encode)(r)) && listed.contains_key(role_json(r))
    &&& forall|a: Accepted| #[trigger] acc.contains(a) ==> m.contains_key(a.by.roles[a.i].name)
}

/// Each file in `m` is the one that hangs in the tree under this name.
pub open spec fn role_files(n: Node, acc: Set<Accepted>, m: Map<Name, Bytes>) -> bool { forall|r: Name| #[trigger] m.contains_key(r) ==> hangs_as(n, acc, r, m[r]) }

/// One more role is accepted.
proof fn role_bytes_more(e: Env, m: Map<Name, Bytes>, acc: Set<Accepted>, listed: Map<Name, Meta>, a: Accepted)
    requires role_bytes(e, m, acc, listed), !reserved((e.encode)(a.by.roles[a.i].name)), listed.contains_key(role_json(a.by.roles[a.i].name)),
    ensures role_bytes(e, m.insert(a.by.roles[a.i].name, a.file.bytes), acc.insert(a), listed),
{
    let (n, b) = (m.insert(a.by.roles[a.i].name, a.file.bytes), acc.insert(a));
    assert forall|r: Name| #[trigger] n.contains_key(r) implies !reserved((e.encode)(r)) && listed.contains_key(role_json(r)) by { if r != a.by.roles[a.i].name { assert(m.contains_key(r)); } }
    assert forall|x: Accepted| #[trigger] b.contains(x) implies n.contains_key(x.by.roles[x.i].name) by { if x != a { assert(acc.contains(x)); } }
}

/// Every role that hangs in the tree was accepted.
pub proof fn hung(n: Node, acc: Set<Accepted>, name: Name) -> (a: Accepted)
    requires grown(n, acc), hangs(n, name),
    ensures acc.contains(a), a.by.roles[a.i].name == name,
    decreases n,
{
    let i = choose|i: int| 0 <= i < n.kids.len() && i < n.roles().len() && match #[trigger] n.kids[i] {
        Some(k) => n.roles()[i].name == name || hangs(k, name), None => false };
    let k = n.kids[i]->Some_0;
    let by = n.body().delegations->Some_0;
    if n.roles()[i].name == name { choose|a: Accepted| #[trigger] acc.contains(a) && a.by == by && a.i == i && a.file.doc == k.doc } else { hung(k, acc, name) }
}

// Where each file of the table belongs, while the roles are being put in their places.

/// `name` is the role of one of the delegations, or hangs below one, and the file there has these bytes.
pub open spec fn found_as(ks: Seq<Option<Node>>, by: Delegations, acc: Set<Accepted>, name: Name, bytes: Bytes) -> bool {
    exists|i: int| 0 <= i < ks.len() && i < by.roles.len() && match #[trigger] ks[i] {
        Some(k) => by.roles[i].name == name && accepted_as(acc, by, i, k.doc, bytes) || hangs_as(k, acc, name, bytes),
        None => false,
    }
}

/// The table was `m0` and the loaded roles were `l0`; now they are `m` and `l`, and the roles in `wait` are loaded but not in their places. The file
/// of a role that was loaded before is the same. That of a role loaded since is in its place below `ks`. That of a role that waits is the one that
/// waits. Any other is the same.
spec fn sorted(m0: Map<Name, Bytes>, m: Map<Name, Bytes>, l0: Set<Name>, l: Set<Name>, wait: Map<Name, (spec::Signed<Targets>, bool)>, ks: Seq<Option<Node>>, by: Delegations,
    acc: Set<Accepted>) -> bool {
    &&& forall|r: Name| #[trigger] m0.contains_key(r) ==> m.contains_key(r)
    &&& forall|r: Name| #[trigger] m.contains_key(r) ==> if l0.contains(r) { m0.contains_key(r) && m[r] == m0[r] } else if l.contains(r) { found_as(ks, by, acc, r, m[r]) }
            else if wait.contains_key(r) { forall|j: int| #[trigger] first_named(by, r, j) ==> accepted_as(acc, by, j, wait[r].0, m[r]) } else { m0.contains_key(r) && m[r] == m0[r] }
    &&& forall|r: Name| #[trigger] wait.contains_key(r) ==> m.contains_key(r) && !l0.contains(r) && exists|j: int| #[trigger] first_named(by, r, j)
}

proof fn accepted_as_more(a: Set<Accepted>, b: Set<Accepted>, by: Delegations, i: int, doc: spec::Signed<Targets>, bytes: Bytes)
    requires accepted_as(a, by, i, doc, bytes), a.subset_of(b),
    ensures accepted_as(b, by, i, doc, bytes),
{
    let x = choose|x: Accepted| #[trigger] a.contains(x) && x.by == by && x.i == i && x.file.doc == doc && x.file.bytes == bytes;
    assert(b.contains(x));
}

proof fn hangs_as_more(n: Node, a: Set<Accepted>, b: Set<Accepted>, name: Name, bytes: Bytes)
    requires hangs_as(n, a, name, bytes), a.subset_of(b),
    ensures hangs_as(n, b, name, bytes),
    decreases n,
{
    let i = choose|i: int| 0 <= i < n.kids.len() && i < n.roles().len() && match #[trigger] n.kids[i] {
        Some(k) => n.roles()[i].name == name && accepted_as(a, n.body().delegations->Some_0, i, k.doc, bytes) || hangs_as(k, a, name, bytes), None => false };
    let k = n.kids[i]->Some_0;
    if n.roles()[i].name == name && accepted_as(a, n.body().delegations->Some_0, i, k.doc, bytes) { accepted_as_more(a, b, n.body().delegations->Some_0, i, k.doc, bytes); }
    else { hangs_as_more(k, a, b, name, bytes); }
    assert(n.kids[i] is Some);
}

/// What is in its place stays there when role `i` is put in its own.
proof fn found_as_more(ks: Seq<Option<Node>>, ks1: Seq<Option<Node>>, by: Delegations, i: int, a: Set<Accepted>, b: Set<Accepted>, name: Name, bytes: Bytes)
    requires found_as(ks, by, a, name, bytes), a.subset_of(b), ks1.len() == ks.len(), forall|j: int| 0 <= j < ks.len() && #[trigger] ks[j] is Some ==> ks1[j] == ks[j],
    ensures found_as(ks1, by, b, name, bytes),
{
    let j = choose|j: int| 0 <= j < ks.len() && j < by.roles.len() && match #[trigger] ks[j] {
        Some(k) => by.roles[j].name == name && accepted_as(a, by, j, k.doc, bytes) || hangs_as(k, a, name, bytes), None => false };
    let k = ks[j]->Some_0;
    if by.roles[j].name == name && accepted_as(a, by, j, k.doc, bytes) { accepted_as_more(a, b, by, j, k.doc, bytes); } else { hangs_as_more(k, a, b, name, bytes); }
    assert(ks1[j] == ks[j]);
}

/// The file of a role came in, and waits.
proof fn sorted_got(m0: Map<Name, Bytes>, m: Map<Name, Bytes>, l0: Set<Name>, l: Set<Name>, wait: Map<Name, (spec::Signed<Targets>, bool)>, ks: Seq<Option<Node>>, by: Delegations,
    a: Set<Accepted>, b: Set<Accepted>, name: Name, at: int, x: (spec::Signed<Targets>, bool), bytes: Bytes)
    requires sorted(m0, m, l0, l, wait, ks, by, a), a.subset_of(b), l0.subset_of(l), !l.contains(name), first_named(by, name, at), accepted_as(b, by, at, x.0, bytes),
    ensures sorted(m0, m.insert(name, bytes), l0, l, wait.insert(name, x), ks, by, b),
{
    let (n, w) = (m.insert(name, bytes), wait.insert(name, x));
    assert forall|r: Name| #[trigger] n.contains_key(r) implies if l0.contains(r) { m0.contains_key(r) && n[r] == m0[r] } else if l.contains(r) { found_as(ks, by, b, r, n[r]) }
        else if w.contains_key(r) { forall|j: int| #[trigger] first_named(by, r, j) ==> accepted_as(b, by, j, w[r].0, n[r]) } else { m0.contains_key(r) && n[r] == m0[r] } by {
        if r == name {
            assert forall|j: int| #[trigger] first_named(by, r, j) implies accepted_as(b, by, j, w[r].0, n[r]) by {
                if j < at { assert(by.roles[j].name != name); } else if at < j { assert(by.roles[at].name != name); }
            }
        } else {
            assert(m.contains_key(r));
            if !l0.contains(r) && l.contains(r) { found_as_more(ks, ks, by, 0, a, b, r, m[r]); }
            else if !l0.contains(r) && wait.contains_key(r) {
                assert forall|j: int| #[trigger] first_named(by, r, j) implies accepted_as(b, by, j, w[r].0, n[r]) by { accepted_as_more(a, b, by, j, wait[r].0, m[r]); }
            }
        }
    }
    assert forall|r: Name| #[trigger] w.contains_key(r) implies n.contains_key(r) && !l0.contains(r) && exists|j: int| #[trigger] first_named(by, r, j) by { if r != name { assert(wait.contains_key(r)); } }
}

/// The snapshot does not list the role: no file came in.
proof fn sorted_none(m0: Map<Name, Bytes>, m: Map<Name, Bytes>, l0: Set<Name>, l: Set<Name>, wait: Map<Name, (spec::Signed<Targets>, bool)>, ks: Seq<Option<Node>>, by: Delegations,
    a: Set<Accepted>, b: Set<Accepted>, name: Name)
    requires sorted(m0, m, l0, l, wait, ks, by, a), a.subset_of(b), !m.contains_key(name),
    ensures sorted(m0, m, l0, l.insert(name), wait, ks, by, b),
{
    assert forall|r: Name| #[trigger] m.contains_key(r) implies if l0.contains(r) { m0.contains_key(r) && m[r] == m0[r] } else if l.insert(name).contains(r) { found_as(ks, by, b, r, m[r]) }
        else if wait.contains_key(r) { forall|j: int| #[trigger] first_named(by, r, j) ==> accepted_as(b, by, j, wait[r].0, m[r]) } else { m0.contains_key(r) && m[r] == m0[r] } by {
        if !l0.contains(r) && l.contains(r) { found_as_more(ks, ks, by, 0, a, b, r, m[r]); }
        else if !l0.contains(r) && wait.contains_key(r) {
            assert forall|j: int| #[trigger] first_named(by, r, j) implies accepted_as(b, by, j, wait[r].0, m[r]) by { accepted_as_more(a, b, by, j, wait[r].0, m[r]); }
        }
    }
}

/// Role `i` is put in its place, with all that was loaded below it: `m1` is the table before that, `m2` after it.
proof fn sorted_put(m0: Map<Name, Bytes>, m1: Map<Name, Bytes>, m2: Map<Name, Bytes>, l0: Set<Name>, l1: Set<Name>, l2: Set<Name>, wait: Map<Name, (spec::Signed<Targets>, bool)>,
    ks: Seq<Option<Node>>, by: Delegations, i: int, k: Node, a: Set<Accepted>, b: Set<Accepted>, name: Name)
    requires
        sorted(m0, m1, l0, l1, wait, ks, by, a), a.subset_of(b), l0.subset_of(l1), 0 <= i < ks.len(), ks.len() == by.roles.len(), ks[i] is None, by.roles[i].name == name,
        first_named(by, name, i), !l1.contains(name), wait.contains_key(name), wait[name].0 == k.doc,
        // What the loading below it did to the table.
        forall|r: Name| #[trigger] m1.contains_key(r) ==> m2.contains_key(r),
        forall|r: Name| #[trigger] m2.contains_key(r) ==> if l1.insert(name).contains(r) || !l2.contains(r) { m1.contains_key(r) && m2[r] == m1[r] } else { hangs_as(k, b, r, m2[r]) },
        l1.insert(name).subset_of(l2),
    ensures sorted(m0, m2, l0, l2, wait.remove(name), ks.update(i, Some(k)), by, b),
{
    let (w, ks1) = (wait.remove(name), ks.update(i, Some(k)));
    assert forall|r: Name| l1.contains(r) implies l2.contains(r) by { assert(l1.insert(name).contains(r)); }
    assert forall|r: Name| #[trigger] m2.contains_key(r) implies if l0.contains(r) { m0.contains_key(r) && m2[r] == m0[r] } else if l2.contains(r) { found_as(ks1, by, b, r, m2[r]) }
        else if w.contains_key(r) { forall|j: int| #[trigger] first_named(by, r, j) ==> accepted_as(b, by, j, w[r].0, m2[r]) } else { m0.contains_key(r) && m2[r] == m0[r] } by {
        if l0.contains(r) { assert(l1.insert(name).contains(r)); }
        else if r == name { accepted_as_more(a, b, by, i, k.doc, m1[r]); assert(ks1[i] == Some(k)); }
        else if l1.contains(r) { found_as_more(ks, ks1, by, i, a, b, r, m1[r]); }
        else if l2.contains(r) { assert(ks1[i] == Some(k)); }
        else if wait.contains_key(r) {
            assert forall|j: int| #[trigger] first_named(by, r, j) implies accepted_as(b, by, j, w[r].0, m2[r]) by { accepted_as_more(a, b, by, j, wait[r].0, m1[r]); }
        }
    }
    assert forall|r: Name| #[trigger] w.contains_key(r) implies m2.contains_key(r) && !l0.contains(r) && exists|j: int| #[trigger] first_named(by, r, j) by { assert(wait.contains_key(r)); }
}

/// All roles are loaded: none waits.
proof fn sorted_last(m0: Map<Name, Bytes>, m: Map<Name, Bytes>, l0: Set<Name>, l: Set<Name>, wait: Map<Name, (spec::Signed<Targets>, bool)>, ks: Seq<Option<Node>>, by: Delegations, acc: Set<Accepted>)
    requires sorted(m0, m, l0, l, wait, ks, by, acc), forall|j: int| 0 <= j < by.roles.len() ==> l.contains((#[trigger] by.roles[j]).name),
    ensures sorted(m0, m, l0, l, Map::empty(), ks, by, acc),
{
    assert forall|r: Name| #[trigger] m.contains_key(r) && !l0.contains(r) && !l.contains(r) implies m0.contains_key(r) && m[r] == m0[r] by {
        if wait.contains_key(r) { let j = choose|j: int| #[trigger] first_named(by, r, j); assert(l.contains(by.roles[j].name)); }
    }
}

proof fn first_with(by: Delegations, i: int) -> (at: int)
    requires 0 <= i < by.roles.len(),
    ensures first_named(by, by.roles[i].name, at), at <= i,
    decreases i,
{
    let name = by.roles[i].name;
    if exists|j: int| 0 <= j < i && (#[trigger] by.roles[j]).name == name {
        let j = choose|j: int| 0 <= j < i && (#[trigger] by.roles[j]).name == name;
        first_with(by, j)
    } else { i }
}

/// [port, T3] the body of the first loop of `load_delegations`: downloads and verifies the file of one delegated role.
/// `None`: the snapshot does not list it. An error ends the whole load, as in tough (K4 in findings.md).
#[verifier::spinoff_prover]
// [port, T2] [port, T4] [port, T5]
fn load_role<H: Host>(io: &mut Io<H>, snapshot: &Signed<schema::Snapshot>, consistent_snapshot: bool, metadata_base_url: &H::Url,
    max_targets_size: u64, delegation: &schema::Delegations, delegated_role: &DelegatedRole, Ghost(at): Ghost<int>, update_start: schema::Timestamp,
    expiration_enforcement: ExpirationEnforcement, delegated_metadata_bytes: &mut VecMap<String, Vec<u8>>)
    -> (r: Result<Option<Signed<schema::Targets>>>)
    requires
        old(io).at(None), may_load(old(io).s(), delegation@, snapshot@, expiration_enforcement, update_start), own_ids(old(io).env(), delegation@.keys),
        H::slashed(*metadata_base_url), set_so(old(io).s(), consistent_snapshot, metadata_base_url@, max_targets_size), first_named(delegation@, delegated_role.name@, at),
        role_bytes(old(io).env(), old(delegated_metadata_bytes)@, old(io).s().cycle->Some_0.accepted, snapshot@.signed.meta),
    ensures
        io.at(None), io.went(*old(io), Part::Load), r matches Err(e) ==> io.blames(*old(io), e) && of_store(e),
        r is Ok ==> more_roles(old(io).s(), io.s())
            && role_bytes(io.env(), delegated_metadata_bytes@, io.s().cycle->Some_0.accepted, snapshot@.signed.meta),
        r matches Ok(None) ==> !snapshot@.signed.meta.contains_key(role_json(delegated_role.name@)) && delegated_metadata_bytes@ == old(delegated_metadata_bytes)@,
        r matches Ok(Some(t)) ==> snapshot@.signed.meta.contains_key(role_json(delegated_role.name@)) && bare(t.signed) && delegated_ids(io.env(), t@.signed)
            && accepted_for(io.s().cycle->Some_0.accepted, delegation@, at, t@) && {
                let bytes = delegated_metadata_bytes@[delegated_role.name@];
                // The file is in the table now, also if another one was there.
                delegated_metadata_bytes@ == old(delegated_metadata_bytes)@.insert(delegated_role.name@, bytes) && accepted_as(io.s().cycle->Some_0.accepted, delegation@, at, t@, bytes)
            },
{
    hide(guard);
    hide(effect);
    proof { follows_self(*io); }
    let ghost s0 = io.s();
    let ghost e = io.env();
    let ghost want = Want::Role(delegation@, at);
    // find the role file metadata
    let role_meta = match snapshot.signed.meta.get(&concat(delegated_role.name.as_str(), ".json")) { Some(m) => m, None => return Ok(None) };
    let encoded = io.host.encode_filename(delegated_role.name.as_str());
    // [fix F6]: the role's file would replace one that the client relies on
    if is_reserved(encoded.as_str()) {
        proof { reserved_is(io.c(), io.s(), delegation@, at); }
        io.record(Ghost(Label::Reserved(delegation@, at)));
        return Err(Error::ReservedRoleName);
    }
    let path = file_name(consistent_snapshot, role_meta.version.get(), concat(encoded.as_str(), ".json").as_str());
    proof { own_file(consistent_snapshot, role_meta.version@ as nat, encoded@); }
    let role_url = match io.host.url_join(metadata_base_url, path.as_str()) { Some(u) => u, None => { proof { blames_join(*old(io), *io, want); } return Err(Error::JoinUrl); } };
    // load the role json file, enforcing snapshot hash when available, and the snapshot-pinned length
    let stream = fetch_listed(io, &role_url, role_meta, max_targets_size, Ghost(want))?;
    let ghost s = io.s();
    proof { assert(io.went(*old(io), Part::Load)); }
    let data = stream.into_vec(io, Ghost(want))?;
    proof { assert(io.went(*old(io), Part::Load)); }
    // since each role is a targets, we load them as such
    let role = match targets_from_slice(&io.host, &data) {
        Some(t) => t,
        None => { return Err(io.refuse(Ghost(want), Ghost(data@), Ghost(Reason::Malformed), Error::ParseMetadata)); }
    };
    let ghost a = Accepted { by: delegation@, i: at, file: File { bytes: data@, doc: role@ } };
    // verify each role with the delegation
    if let Err(err) = delegation.verify_role(&io.host, &role, &delegated_role.name, Ghost(at)) {
        return Err(io.refuse(Ghost(want), Ghost(data@), Ghost(unverified(err, Body::Targets(role@.signed))), Error::VerifyMetadata));
    }
    if role.signed.version.get() != role_meta.version.get() {
        return Err(io.refuse(Ghost(want), Ghost(data@), Ghost(Reason::Version), Error::VersionMismatch));
    }
    if expiration_enforcement.is_safe() {
        if let Err(err) = check_expired(update_start, &role.signed) {
            return Err(io.refuse(Ghost(want), Ghost(data@), Ghost(Reason::Expired), err));
        }
    }
    proof {
        step_is(io.c(), io.s(), Label::NewRole(a));
        role_bytes_more(e, delegated_metadata_bytes@, s0.cycle->Some_0.accepted, snapshot@.signed.meta, a);
    }
    io.record(Ghost(Label::NewRole(a)));
    proof { assert(io.s().cycle->Some_0.accepted.contains(a)); }
    delegated_metadata_bytes.insert(delegated_role.name.clone(), data);

    io.create_targets(path.as_str(), &role)?;
    Ok(Some(role))
}

proof fn reserved_is(c: Consts, s: Client, by: Delegations, i: int)
    ensures
        guard(c, s, Label::Reserved(by, i)) == (s.cycle matches Some(y) && y.tree is None && delegates(y, by) && 0 <= i < by.roles.len()
            && (y.snapshot matches Some(sn) && sn.doc.signed.meta.contains_key(role_json(by.roles[i].name))) && reserved((c.env.encode)(by.roles[i].name))),
        effect(s, Label::Reserved(by, i)) == (Client { cycle: None, ..s }),
{
}

proof fn misplaced_is(c: Consts, s: Client, n: Node, name: TName)
    ensures
        grown_whole(s, n) && lists(n, name) && !reached(c.env, n, name, set![]) ==> guard(c, s, Label::Misplaced(name)),
        effect(s, Label::Misplaced(name)) == (Client { cycle: None, ..s }),
{
}

/// The state of the recursion: everything below `ks` is in its place, and every new name is accounted for.
pub open spec fn all_placed(ks: Seq<Option<Node>>, by: Delegations, n: int, acc: Set<Accepted>, l: Set<Name>, listed: Map<Name, Meta>) -> bool {
    ks.len() == by.roles.len() && forall|j: int| 0 <= j < n ==> placed(#[trigger] ks[j], by, j, acc, l, listed)
}

pub open spec fn accounted(ks: Seq<Option<Node>>, by: Delegations, l0: Set<Name>, l: Set<Name>, listed: Map<Name, Meta>) -> bool {
    forall|x: Name| #[trigger] l.contains(x) && !l0.contains(x) ==> !listed.contains_key(role_json(x)) || found_in(ks, by, x)
}

/// A role with everything below it loaded.
proof fn assemble(t: Signed<schema::Targets>, acc: Set<Accepted>, l: Set<Name>, listed: Map<Name, Meta>)
    requires t.signed.delegations matches Some(d) ==> all_placed(roles_kids(d.roles@), d@, d.roles@.len() as int, acc, l, listed),
    ensures
        grown(tree(t), acc), whole_in(tree(t), l, listed),
        t.signed.delegations matches Some(d) ==> forall|x: Name| found_in(roles_kids(d.roles@), d@, x) ==> #[trigger] hangs(tree(t), x),
        t.signed.delegations matches Some(d) ==> forall|x: Name, b: Bytes| found_as(roles_kids(d.roles@), d@, acc, x, b) ==> #[trigger] hangs_as(tree(t), acc, x, b),
{
    let n = tree(t);
    assert(n.doc == t@);
    if let Some(d) = t.signed.delegations {
        let ks = roles_kids(d.roles@);
        assert(n.kids == ks);
        assert(n.roles() == d@.roles);
        assert forall|i: int| 0 <= i < n.kids.len() implies match #[trigger] n.kids[i] {
            Some(k) => accepted_for(acc, n.body().delegations->Some_0, i, k.doc) && grown(k, acc), None => true } by { assert(placed(ks[i], d@, i, acc, l, listed)); }
        assert forall|i: int| 0 <= i < n.kids.len() && i < n.roles().len() implies match #[trigger] n.kids[i] {
            Some(k) => whole_in(k, l, listed),
            None => !listed.contains_key(role_json(n.roles()[i].name)) || l.contains(n.roles()[i].name) } by { assert(placed(ks[i], d@, i, acc, l, listed)); }
        assert forall|x: Name| found_in(ks, d@, x) implies #[trigger] hangs(n, x) by {
            let i = choose|i: int| 0 <= i < ks.len() && i < d@.roles.len() && match #[trigger] ks[i] {
                Some(k) => d@.roles[i].name == x || hangs(k, x), None => false };
            assert(n.kids[i] == ks[i]);
        }
        assert forall|x: Name, b: Bytes| found_as(ks, d@, acc, x, b) implies #[trigger] hangs_as(n, acc, x, b) by {
            let i = choose|i: int| 0 <= i < ks.len() && i < d@.roles.len() && match #[trigger] ks[i] {
                Some(k) => d@.roles[i].name == x && accepted_as(acc, d@, i, k.doc, b) || hangs_as(k, acc, x, b), None => false };
            assert(n.kids[i] == ks[i]);
        }
    }
}

/// Role `i`, not there before, is put in its place.
proof fn put_in(ks: Seq<Option<Node>>, ks1: Seq<Option<Node>>, by: Delegations, i: int, k: Node, name: Name,
    a0: Set<Accepted>, a1: Set<Accepted>, l0: Set<Name>, l1: Set<Name>, l2: Set<Name>, listed: Map<Name, Meta>)
    requires
        0 <= i < by.roles.len(), by.roles[i].name == name, all_placed(ks, by, i, a0, l1, listed), accounted(ks, by, l0, l1, listed),
        ks[i] is None, ks1 == ks.update(i, Some(k)), a0.subset_of(a1), l1.insert(name).subset_of(l2),
        accepted_for(a1, by, i, k.doc), grown(k, a1), whole_in(k, l2, listed),
        forall|x: Name| #[trigger] l2.contains(x) && !l1.insert(name).contains(x) ==> !listed.contains_key(role_json(x)) || hangs(k, x),
    ensures all_placed(ks1, by, i + 1, a1, l2, listed), accounted(ks1, by, l0, l2, listed),
{
    assert(l1.subset_of(l2)) by { assert forall|x: Name| l1.contains(x) implies l2.contains(x) by { assert(l1.insert(name).contains(x)); } }
    assert forall|j: int| 0 <= j < i + 1 implies placed(#[trigger] ks1[j], by, j, a1, l2, listed) by {
        if j < i { placed_more(ks[j], by, j, a0, a1, l1, l2, listed); }
    }
    assert forall|x: Name| #[trigger] l2.contains(x) && !l0.contains(x) implies !listed.contains_key(role_json(x)) || found_in(ks1, by, x) by {
        if listed.contains_key(role_json(x)) {
            if x == name || !l1.insert(name).contains(x) { assert(ks1[i] == Some(k)); } else {
                assert(l1.contains(x));
                let j = choose|j: int| 0 <= j < ks.len() && j < by.roles.len() && match #[trigger] ks[j] {
                    Some(k) => by.roles[j].name == x || hangs(k, x), None => false };
                assert(ks1[j] == ks[j]);
            }
        }
    }
}

/// Every role of `m` was accepted for the first delegation with its name.
spec fn waiting(m: Map<Name, (spec::Signed<Targets>, bool)>, by: Delegations, acc: Set<Accepted>, listed: Map<Name, Meta>) -> bool {
    &&& forall|r: Name| #[trigger] m.contains_key(r) ==> m[r].1 && listed.contains_key(role_json(r))
    &&& forall|r: Name, j: int| #[trigger] m.contains_key(r) && #[trigger] first_named(by, r, j) ==> accepted_for(acc, by, j, m[r].0)
}

proof fn waiting_more(m: Map<Name, (spec::Signed<Targets>, bool)>, by: Delegations, a: Set<Accepted>, b: Set<Accepted>, listed: Map<Name, Meta>)
    requires waiting(m, by, a, listed), a.subset_of(b),
    ensures waiting(m, by, b, listed),
{
    assert forall|r: Name, j: int| #[trigger] m.contains_key(r) && #[trigger] first_named(by, r, j) implies accepted_for(b, by, j, m[r].0) by {
        accepted_more(a, b, by, j, m[r].0);
    }
}

/// Follow the paths of delegations starting with the top level targets.json delegation
#[verifier::spinoff_prover]
// [port, T1] [port, T4] [port, T5] [port, T7]
fn load_delegations<H: Host>(io: &mut Io<H>, snapshot: &Signed<schema::Snapshot>, consistent_snapshot: bool, metadata_base_url: &H::Url,
    max_targets_size: u64, delegation: &mut schema::Delegations, loaded_roles: &mut VecSet, update_start: schema::Timestamp,
    expiration_enforcement: ExpirationEnforcement, delegated_metadata_bytes: &mut VecMap<String, Vec<u8>>) -> (r: Result<()>)
    requires
        old(io).at(None), may_load(old(io).s(), old(delegation)@, snapshot@, expiration_enforcement, update_start), own_ids(old(io).env(), old(delegation)@.keys),
        H::slashed(*metadata_base_url), set_so(old(io).s(), consistent_snapshot, metadata_base_url@, max_targets_size),
        forall|i: int| 0 <= i < old(delegation).roles@.len() ==> (#[trigger] old(delegation).roles@[i]).targets is None,
        role_bytes(old(io).env(), old(delegated_metadata_bytes)@, old(io).s().cycle->Some_0.accepted, snapshot@.signed.meta),
    ensures
        io.at(None), io.went(*old(io), Part::Load), r matches Err(e) ==> io.blames(*old(io), e) && of_store(e),
        r is Ok ==> {
            &&& more_roles(old(io).s(), io.s())
            &&& role_bytes(io.env(), delegated_metadata_bytes@, io.s().cycle->Some_0.accepted, snapshot@.signed.meta)
            &&& delegation@ == old(delegation)@ && old(loaded_roles)@.subset_of(loaded_roles@)
            &&& all_placed(roles_kids(delegation.roles@), delegation@, delegation.roles@.len() as int, io.s().cycle->Some_0.accepted,
                    loaded_roles@, snapshot@.signed.meta)
            &&& accounted(roles_kids(delegation.roles@), delegation@, old(loaded_roles)@, loaded_roles@, snapshot@.signed.meta)
            &&& sorted(old(delegated_metadata_bytes)@, delegated_metadata_bytes@, old(loaded_roles)@, loaded_roles@, Map::empty(), roles_kids(delegation.roles@), delegation@,
                    io.s().cycle->Some_0.accepted)
        },
    decreases left(snapshot@.signed.meta, old(loaded_roles)@).len(),
{
    let ghost by = delegation@;
    let ghost listed = snapshot@.signed.meta;
    let ghost l0 = loaded_roles@;
    let ghost s0 = io.s();
    let ghost m0 = delegated_metadata_bytes@;
    let ghost ks0 = roles_kids(delegation.roles@);
    proof { follows_self(*io); }
    let mut delegated_roles: VecMap<String, Fresh> = VecMap::new();
    let mut i = 0;
    while i < delegation.roles.len()
        invariant
            0 <= i <= delegation.roles@.len(), *delegation == *old(delegation), by == delegation@, listed == snapshot@.signed.meta,
            io.at(None), io.went(*old(io), Part::Load), s0 == old(io).s(), more_roles(s0, io.s()), may_load(io.s(), by, snapshot@, expiration_enforcement, update_start),
            H::slashed(*metadata_base_url), set_so(io.s(), consistent_snapshot, metadata_base_url@, max_targets_size),
            role_bytes(io.env(), delegated_metadata_bytes@, io.s().cycle->Some_0.accepted, listed),
            l0 == old(loaded_roles)@, l0.subset_of(loaded_roles@),
            forall|x: Name| #[trigger] loaded_roles@.contains(x) && !l0.contains(x) ==> !listed.contains_key(role_json(x)),
            own_ids(io.env(), by.keys), forall|r: Name| #[trigger] delegated_roles@.contains_key(r) ==> delegated_ids(io.env(), delegated_roles@[r].0.signed),
            waiting(delegated_roles@, by, io.s().cycle->Some_0.accepted, listed), m0 == old(delegated_metadata_bytes)@, ks0 == roles_kids(delegation.roles@),
            sorted(m0, delegated_metadata_bytes@, l0, loaded_roles@, delegated_roles@, ks0, by, io.s().cycle->Some_0.accepted),
            forall|j: int| 0 <= j < i ==> loaded_roles@.contains((#[trigger] by.roles[j]).name) || delegated_roles@.contains_key(by.roles[j].name),
        decreases delegation.roles@.len() - i,
    {
        let delegated_role = &delegation.roles[i];
        proof { assert(by.roles[i as int] == delegated_role@); }
        if loaded_roles.contains(&delegated_role.name) {
            // we have already loaded this role, continue
            i += 1;
            continue;
        }
        let ghost at = first_with(by, i as int);
        let ghost acc = io.s().cycle->Some_0.accepted;
        let ghost m = delegated_roles@;
        let ghost files = delegated_metadata_bytes@;
        let ghost l = loaded_roles@;
        match load_role(io, snapshot, consistent_snapshot, metadata_base_url, max_targets_size, delegation, delegated_role, Ghost(at), update_start,
            expiration_enforcement, delegated_metadata_bytes)? {
            None => {
                // [fix F2]: upstream returns here, and leaves out the roles after this one. 5.6.7: "If any metadata requested in
                // steps 5.6.7.1 - 5.6.7.2 cannot be downloaded nor validated, end the search and report that the target cannot be
                // found": `find_target` does.
                loaded_roles.insert(delegated_role.name.clone());
                proof {
                    waiting_more(m, by, acc, io.s().cycle->Some_0.accepted, listed);
                    sorted_none(m0, files, l0, l, m, ks0, by, acc, io.s().cycle->Some_0.accepted, delegated_role.name@);
                }
            }
            Some(role) => {
                let ghost fresh = Fresh(role)@;
                delegated_roles.insert(delegated_role.name.clone(), Fresh(role));
                proof {
                    let acc1 = io.s().cycle->Some_0.accepted;
                    waiting_more(m, by, acc, acc1, listed);
                    let name = delegated_role.name@;
                    sorted_got(m0, files, l0, l, m, ks0, by, acc, acc1, name, at, fresh, delegated_metadata_bytes@[name]);
                    assert forall|r: Name, j: int| #[trigger] delegated_roles@.contains_key(r) && #[trigger] first_named(by, r, j) implies
                        accepted_for(acc1, by, j, delegated_roles@[r].0) by {
                        if r == name { assert(j == at) by { if j < at { assert(by.roles[j].name != name); } else if at < j { assert(by.roles[at].name != name); } } }
                        else { assert(m.contains_key(r)); }
                    }
                }
            }
        }
        i += 1;
    }
    // load all roles delegated by this role
    let mut i = 0;
    proof {
        roles_kids_at(delegation.roles@);
        assert(accounted(roles_kids(delegation.roles@), by, l0, loaded_roles@, listed));
    }
    while i < delegation.roles.len()
        invariant
            0 <= i <= delegation.roles@.len(), by == delegation@, by == old(delegation)@, listed == snapshot@.signed.meta,
            forall|j: int| i <= j < delegation.roles@.len() ==> (#[trigger] delegation.roles@[j]).targets is None,
            io.at(None), io.went(*old(io), Part::Load), s0 == old(io).s(), more_roles(s0, io.s()), may_load(io.s(), by, snapshot@, expiration_enforcement, update_start),
            H::slashed(*metadata_base_url), set_so(io.s(), consistent_snapshot, metadata_base_url@, max_targets_size),
            role_bytes(io.env(), delegated_metadata_bytes@, io.s().cycle->Some_0.accepted, listed),
            l0 == old(loaded_roles)@, l0.subset_of(loaded_roles@),
            forall|j: int| 0 <= j < i ==> loaded_roles@.contains((#[trigger] by.roles[j]).name),
            forall|j: int| 0 <= j < by.roles.len() ==> loaded_roles@.contains((#[trigger] by.roles[j]).name) || delegated_roles@.contains_key(by.roles[j].name),
            own_ids(io.env(), by.keys), forall|r: Name| #[trigger] delegated_roles@.contains_key(r) ==> delegated_ids(io.env(), delegated_roles@[r].0.signed),
            waiting(delegated_roles@, by, io.s().cycle->Some_0.accepted, listed), m0 == old(delegated_metadata_bytes)@,
            sorted(m0, delegated_metadata_bytes@, l0, loaded_roles@, delegated_roles@, roles_kids(delegation.roles@), by, io.s().cycle->Some_0.accepted),
            all_placed(roles_kids(delegation.roles@), by, i as int, io.s().cycle->Some_0.accepted, loaded_roles@, listed),
            accounted(roles_kids(delegation.roles@), by, l0, loaded_roles@, listed),
        decreases delegation.roles@.len() - i,
    {
        let ghost roles0 = delegation.roles@;
        let ghost ks = roles_kids(roles0);
        let ghost acc = io.s().cycle->Some_0.accepted;
        proof { roles_kids_at(roles0); assert(by.roles[i as int] == roles0[i as int]@); }
        let name = delegation.roles[i].name.clone();
        if loaded_roles.contains(&name) {
            i += 1;
            continue;
        }
        let ghost l1 = loaded_roles@;
        let ghost files = delegated_metadata_bytes@;
        loaded_roles.insert(name.clone());
        let ghost m = delegated_roles@;
        // The error is unreachable: a role that is not among those just loaded was loaded before.
        proof { assert(m.contains_key(by.roles[i as int].name)); }
        let mut targets = match delegated_roles.remove(&name) { Some(t) => t.0, None => return Err(Error::DelegatedRolesNotConsistent) };
        let ghost doc = targets@;
        proof {
            assert(first_named(by, name@, i as int));
            assert(m.contains_key(name@));
            fewer_left(listed, l0, l1);
            one_less(listed, l1, name@);
            assert forall|r: Name| #[trigger] delegated_roles@.contains_key(r) implies m.contains_key(r) && delegated_roles@[r] == m[r] by {}
        }
        // [port, T3] upstream hangs the role in its place first and then loads what is below it
        if let Some(delegations) = &mut targets.signed.delegations {
            let ghost below = delegations@;
            proof { let a = choose|a: Accepted| #[trigger] acc.contains(a) && a.by == by && a.i == i && a.file.doc == doc; }
            load_delegations(io, snapshot, consistent_snapshot, metadata_base_url, max_targets_size, delegations, loaded_roles, update_start,
                expiration_enforcement, delegated_metadata_bytes)?;
        }
        let ghost acc1 = io.s().cycle->Some_0.accepted;
        proof {
            assert(targets@ == doc);
            assemble(targets, acc1, loaded_roles@, listed);
            assert forall|r: Name| #[trigger] delegated_metadata_bytes@.contains_key(r) implies if l1.insert(name@).contains(r) || !loaded_roles@.contains(r) {
                files.contains_key(r) && delegated_metadata_bytes@[r] == files[r] } else { hangs_as(tree(targets), acc1, r, delegated_metadata_bytes@[r]) } by {}
            accepted_more(acc, acc1, by, i as int, doc);
            waiting_more(delegated_roles@, by, acc, acc1, listed);
        }
        let ghost node = tree(targets);
        delegation.roles[i].targets = Some(targets);
        proof {
            let roles1 = delegation.roles@;
            roles_kids_at(roles1);
            assert(delegation@.roles =~= by.roles);
            assert(roles_kids(roles1) =~= ks.update(i as int, Some(node)));
            put_in(ks, roles_kids(roles1), by, i as int, node, name@, acc, acc1, l0, l1, loaded_roles@, listed);
            sorted_put(m0, files, delegated_metadata_bytes@, l0, l1, loaded_roles@, m, ks, by, i as int, node, acc, acc1, name@);
        }
        i += 1;
    }
    proof { sorted_last(m0, delegated_metadata_bytes@, l0, loaded_roles@, delegated_roles@, roles_kids(delegation.roles@), by, io.s().cycle->Some_0.accepted); }
    Ok(())
}

/// The whole tree, once the search below the targets file is over.
proof fn assemble_top(t: Signed<schema::Targets>, acc: Set<Accepted>, l: Set<Name>, listed: Map<Name, Meta>, m: Map<Name, Bytes>)
    requires
        t.signed.delegations matches Some(d) ==> all_placed(roles_kids(d.roles@), d@, d.roles@.len() as int, acc, l, listed)
            && accounted(roles_kids(d.roles@), d@, set![], l, listed) && sorted(Map::empty(), m, set![], l, Map::empty(), roles_kids(d.roles@), d@, acc),
        t.signed.delegations is None ==> l == Set::<Name>::empty() && m == Map::<Name, Bytes>::empty(),
    ensures grown(tree(t), acc), whole(tree(t), tree(t), listed), role_files(tree(t), acc, m),
{
    let node = tree(t);
    assemble(t, acc, l, listed);
    assert forall|x: Name| #[trigger] l.contains(x) implies !listed.contains_key(role_json(x)) || hangs(node, x) by {
        if let Some(d) = t.signed.delegations { assert(found_in(roles_kids(d.roles@), d@, x) ==> hangs(node, x)); }
    }
    whole_at_last(node, node, l, listed);
}

/// Steps 5.6.1 to 5.6.6: the targets file alone, verified and kept.
#[verifier::spinoff_prover]
// [port, T1] [port, T2] [port, T3] [port, T4] [port, T5]
fn top_targets<H: Host>(io: &mut Io<H>, root: &Signed<schema::Root>, snapshot: &Signed<schema::Snapshot>, max_targets_size: u64,
    metadata_base_url: &H::Url, expiration_enforcement: ExpirationEnforcement, update_start: schema::Timestamp) -> (r: Result<(Signed<schema::Targets>, Vec<u8>)>)
    requires
        old(io).at(None), rooted(old(io).s(), root@, expiration_enforcement, update_start), own_ids(old(io).env(), root@.signed.keys),
        old(io).s().cycle->Some_0.snapshot matches Some(f) && f.doc == snapshot@, old(io).s().snapshot == Some(snapshot@),
        old(io).s().cycle->Some_0.targets is None, old(io).s().cycle->Some_0.accepted == Set::<Accepted>::empty(),
        snapshot@.signed.meta.contains_key(targets_json()), H::slashed(*metadata_base_url), set_so(old(io).s(), root@.signed.consistent, metadata_base_url@, max_targets_size),
    ensures
        io.at(None), io.went(*old(io), Part::Load), r matches Err(e) ==> io.blames(*old(io), e) && of_store(e),
        r matches Ok((targets, data)) ==> {
            &&& io.s() == (Client { cycle: Some(Cycle { targets: Some(File { bytes: data@, doc: targets@ }), ..old(io).s().cycle->Some_0 }), ..old(io).s() })
            &&& bare(targets.signed) && delegated_ids(io.env(), targets@.signed)
        },
{
    hide(guard);
    hide(effect);
    proof { follows_self(*io); names_differ(); }
    let ghost listed = snapshot@.signed.meta;
    let ghost want = Want::Targets;
    // 5.6.1. Download the top-level targets metadata file, up to either the number of bytes specified
    //    in the snapshot metadata file, or some Z number of bytes. The value for Z is set by the
    //    authors of the application using TUF. If consistent snapshots are not used (see Section 7), then the filename
    //    used to download the targets metadata file is of the fixed form FILENAME.EXT (e.g., targets.json).  Otherwise,
    //    the filename is of the form VERSION_NUMBER.FILENAME.EXT (e.g., 42.targets.json), where
    //    VERSION_NUMBER is the version number of the targets metadata file listed in the snapshot
    //    metadata file.
    let targets_meta = match snapshot.signed.meta.get(&to_owned("targets.json")) { Some(m) => m, None => { proof { assert(listed.contains_key(targets_json())); } return Err(Error::MetaMissing); } };
    let path = file_name(root.signed.consistent_snapshot, targets_meta.version.get(), "targets.json");
    let targets_url = match io.host.url_join(metadata_base_url, path.as_str()) { Some(u) => u, None => { proof { blames_join(*old(io), *io, want); } return Err(Error::JoinUrl); } };
    // 5.6.2. The hashes of the new targets metadata file MUST match the hashes, if any,
    // listed in the trusted snapshot metadata.
    let stream = fetch_listed(io, &targets_url, targets_meta, max_targets_size, Ghost(want))?;
    proof { assert(io.went(*old(io), Part::Load)); }
    let data = stream.into_vec(io, Ghost(want))?;
    proof { assert(io.went(*old(io), Part::Load)); }
    let targets = match targets_from_slice(&io.host, &data) {
        Some(t) => t,
        None => { return Err(io.refuse(Ghost(want), Ghost(data@), Ghost(Reason::Malformed), Error::ParseMetadata)); }
    };
    let ghost doc = targets@;

    // 5.6.3. Check for an arbitrary software attack. The new targets metadata file MUST have been
    //   signed by a threshold of keys specified in the trusted root metadata file.
    if let Err(err) = root.signed.verify_role(&io.host, &targets) {
        return Err(io.refuse(Ghost(want), Ghost(data@), Ghost(unverified(err, Body::Targets(targets@.signed))), Error::VerifyMetadata));
    }

    // 5.6.4. Check against the snapshot role's targets version
    if targets.signed.version.get() != targets_meta.version.get() {
        return Err(io.refuse(Ghost(want), Ghost(data@), Ghost(Reason::Version), Error::VersionMismatch));
    }
    // 5.6.5. Check for a freeze attack. The expiration timestamp in the new targets
    // metadata file MUST be higher than the fixed update start time.
    if expiration_enforcement.is_safe() {
        if let Err(err) = check_expired(update_start, &targets.signed) {
            return Err(io.refuse(Ghost(want), Ghost(data@), Ghost(Reason::Expired), err));
        }
    }
    proof { step_is(io.c(), io.s(), Label::NewTargets(File { bytes: data@, doc })); }
    io.record(Ghost(Label::NewTargets(File { bytes: data@, doc })));

    // Now that everything seems okay, write the targets file to the datastore.
    io.create_targets("targets.json", &targets)?;
    Ok((targets, data))
}

/// Step 5.6.7: all the delegated roles below the targets file, each in its place in `targets`.
#[verifier::spinoff_prover]
// [port, T1] [port, T2] [port, T3] [port, T4] [port, T5]
fn delegated_targets<H: Host>(io: &mut Io<H>, root: &Signed<schema::Root>, snapshot: &Signed<schema::Snapshot>, max_targets_size: u64, metadata_base_url: &H::Url,
    expiration_enforcement: ExpirationEnforcement, update_start: schema::Timestamp, targets: &mut Signed<schema::Targets>) -> (r: Result<VecMap<String, Vec<u8>>>)
    requires
        old(io).at(None), rooted(old(io).s(), root@, expiration_enforcement, update_start), own_ids(old(io).env(), root@.signed.keys),
        old(io).s().cycle->Some_0.snapshot matches Some(f) && f.doc == snapshot@, old(io).s().snapshot == Some(snapshot@),
        old(io).s().cycle->Some_0.targets matches Some(f) && f.doc == old(targets)@, bare(old(targets).signed), delegated_ids(old(io).env(), old(targets)@.signed),
        old(io).s().cycle->Some_0.accepted == Set::<Accepted>::empty(),
        H::slashed(*metadata_base_url), set_so(old(io).s(), root@.signed.consistent, metadata_base_url@, max_targets_size),
    ensures
        io.at(None), io.went(*old(io), Part::Load), r matches Err(e) ==> io.blames(*old(io), e) && of_store(e),
        r matches Ok(roles) ==> {
            &&& targets@ == old(targets)@ && more_roles(old(io).s(), io.s())
            &&& role_bytes(io.env(), roles@, io.s().cycle->Some_0.accepted, snapshot@.signed.meta) && role_files(tree(*targets), io.s().cycle->Some_0.accepted, roles@)
            &&& grown(tree(*targets), io.s().cycle->Some_0.accepted) && whole(tree(*targets), tree(*targets), snapshot@.signed.meta)
        },
{
    proof { follows_self(*io); }
    let mut delegated_metadata_bytes: VecMap<String, Vec<u8>> = VecMap::new();
    let mut loaded_roles = VecSet::new();
    if let Some(delegations) = &mut targets.signed.delegations {
        load_delegations(io, snapshot, root.signed.consistent_snapshot, metadata_base_url, max_targets_size, delegations, &mut loaded_roles,
            update_start, expiration_enforcement, &mut delegated_metadata_bytes)?;
    }
    proof { assemble_top(*targets, io.s().cycle->Some_0.accepted, loaded_roles@, snapshot@.signed.meta, delegated_metadata_bytes@); }
    Ok(delegated_metadata_bytes)
}

/// The end of `load_targets`: every target is one that the client can find.
#[verifier::spinoff_prover]
// [port, T3] [port, T4] [port, T5]
fn right_places<H: Host>(io: &mut Io<H>, targets: &Signed<schema::Targets>, Ghost(root): Ghost<Root>) -> (r: Result<()>)
    requires old(io).at(None), grown_whole(old(io).s(), tree(*targets)), old(io).s().cycle->Some_0.root() == root,
    ensures
        io.at(None), io.went(*old(io), Part::Load), r matches Err(e) ==> io.blames(*old(io), e) && of_store(e),
        r is Ok ==> io.s() == (Client { cycle: Some(Cycle { tree: Some(tree(*targets)), ..old(io).s().cycle->Some_0 }), ..old(io).s() })
            && old(io).acts().len() < io.acts().len() && io.acts().last().0 == Label::Loaded(tree(*targets), root),
{
    hide(guard);
    hide(effect);
    proof { follows_self(*io); }
    let ghost node = tree(*targets);
    // This validation can only be done from the top level targets.json role. This check verifies
    // that each target's delegate hierarchy is a match (i.e. it's delegate ownership is valid).
    if let Err(_) = targets.signed.validate(&io.host, Ghost(node)) {
        let ghost name = choose|name: TName| #[trigger] lists(node, name) && !reached(io.env(), node, name, set![]);
        proof { misplaced_is(io.c(), io.s(), node, name); }
        io.record(Ghost(Label::Misplaced(name)));
        return Err(Error::InvalidPath);
    }
    proof { step_is(io.c(), io.s(), Label::Loaded(node, root)); }
    io.record(Ghost(Label::Loaded(node, root)));
    Ok(())
}

/// Step 4 of the client application, which loads the targets metadata file. Also returns the raw
/// bytes of the file and of each delegated targets metadata file.
#[verifier::spinoff_prover]
// [port, T1] [port, T2] [port, T3] [port, T4] [port, T5] [port, T7]
pub fn load_targets<H: Host>(io: &mut Io<H>, root: &Signed<schema::Root>, snapshot: &Signed<schema::Snapshot>, max_targets_size: u64,
    metadata_base_url: &H::Url, expiration_enforcement: ExpirationEnforcement, update_start: schema::Timestamp)
    -> (r: Result<(Signed<schema::Targets>, Vec<u8>, VecMap<String, Vec<u8>>)>)
    requires
        old(io).at(None), rooted(old(io).s(), root@, expiration_enforcement, update_start), own_ids(old(io).env(), root@.signed.keys),
        old(io).s().cycle->Some_0.snapshot matches Some(f) && f.doc == snapshot@, old(io).s().snapshot == Some(snapshot@),
        old(io).s().cycle->Some_0.targets is None, old(io).s().cycle->Some_0.accepted == Set::<Accepted>::empty(),
        snapshot@.signed.meta.contains_key(targets_json()), H::slashed(*metadata_base_url), set_so(old(io).s(), root@.signed.consistent, metadata_base_url@, max_targets_size),
    ensures
        io.at(None), io.went(*old(io), Part::Load), r matches Err(e) ==> io.blames(*old(io), e) && of_store(e),
        r matches Ok((targets, data, roles)) ==> {
            &&& io.s().cycle matches Some(z)
            &&& io.s() == (Client { cycle: Some(Cycle {
                    targets: Some(File { bytes: data@, doc: targets@ }), accepted: z.accepted, tree: Some(tree(targets)),
                    ..old(io).s().cycle->Some_0 }), ..old(io).s() })
            &&& role_bytes(io.env(), roles@, z.accepted, snapshot@.signed.meta) && role_files(tree(targets), z.accepted, roles@) && grown(tree(targets), z.accepted)
            &&& old(io).acts().len() < io.acts().len() && io.acts().last().0 == Label::Loaded(tree(targets), root@.signed)
        },
{
    proof { follows_self(*io); names_differ(); }
    let (mut targets, data) = top_targets(io, root, snapshot, max_targets_size, metadata_base_url, expiration_enforcement, update_start)?;
    let ghost doc = targets@;

    // 5.6.7. Perform a preorder depth-first search for metadata about the desired target, beginning
    //   with the top-level targets role.
    let delegated_metadata_bytes = delegated_targets(io, root, snapshot, max_targets_size, metadata_base_url, expiration_enforcement, update_start, &mut targets)?;
    proof { assert(targets@ == doc); }
    right_places(io, &targets, Ghost(root@.signed))?;
    Ok((targets, data, delegated_metadata_bytes))
}

} // verus!
