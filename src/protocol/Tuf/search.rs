//! §5.6.7: the pre-order depth-first search for a target through the delegations, and what a loaded tree of
//! delegated roles must satisfy.
use vstd::prelude::*;
use super::*;

verus! {

/// A targets role and, for each of its delegations in order, the role's own metadata if the client has it.
pub struct Node { pub doc: Signed<Targets>, pub kids: Seq<Option<Node>> }

impl Node {
    pub open spec fn body(self) -> Targets { self.doc.signed }
    pub open spec fn roles(self) -> Seq<Delegated> {
        match self.body().delegations { Some(d) => d.roles, None => seq![] }
    }
}

/// Some pattern matches the path.
pub open spec fn some_pattern(e: Env, ps: Seq<Name>, path: Name) -> bool { exists|i: int| 0 <= i < ps.len() && (e.glob)(#[trigger] ps[i], path) }

/// The hex digest of the path begins with one of the prefixes.
pub open spec fn some_prefix(e: Env, ps: Seq<Name>, path: Name) -> bool {
    exists|i: int| 0 <= i < ps.len() && (#[trigger] ps[i]).is_prefix_of((e.path_digest)(path))
}

/// §4.5: "Clients MUST check that a target is in one of the trusted paths of all roles in a delegation chain".
pub open spec fn covers(e: Env, p: Paths, name: TName) -> bool {
    match p {
        Paths::Patterns(ps) => some_pattern(e, ps, name.resolved),
        Paths::HashPrefixes(ps) => some_prefix(e, ps, name.resolved),
    }
}

/// `Hit`: the first role in order that lists the target. `Miss`: this part of the tree does not list it, go on.
/// `Stop`: the search is over without a result.
pub enum Found { Hit(Info), Miss, Stop }

/// The search at role `n`, reached through the roles named in `path`.
pub open spec fn search(e: Env, n: Node, name: TName, path: Set<Name>) -> Found
    decreases n, n.roles().len() + 1int,
{
    if n.body().targets.contains_key(name) { Found::Hit(n.body().targets[name]) } else { search_from(e, n, name, path, 0) }
}

/// The search through the delegations of `n` from the `i`th on, "in order of appearance" (§5.6.7.2).
pub open spec fn search_from(e: Env, n: Node, name: TName, path: Set<Name>, i: int) -> Found
    decreases n, n.roles().len() - i,
{
    if i < 0 || i >= n.roles().len() || n.kids.len() != n.roles().len() { Found::Miss } else {
        let d = n.roles()[i];
        // A role that is not trusted for the path is not asked; one "visited before in the delegation path used to
        // reach this role" is skipped (§5.6.7.1).
        if !covers(e, d.paths, name) || path.contains(d.name) { search_from(e, n, name, path, i + 1) } else {
            match n.kids[i] {
                // "If any metadata requested ... cannot be downloaded nor validated, end the search and report that
                // the target cannot be found" (§5.6.7).
                None => Found::Stop,
                Some(k) => match search(e, k, name, path.insert(d.name)) {
                    // "If the current delegation is a terminating delegation, then jump to step [5.7]" (§5.6.7.2.1).
                    Found::Miss => if d.terminating { Found::Stop } else { search_from(e, n, name, path, i + 1) },
                    r => r,
                },
            }
        }
    }
}

/// The search for a target from the top-level targets role.
pub open spec fn lookup(e: Env, top: Node, name: TName) -> Found { search(e, top, name, set![]) }

/// The accepted file of a delegated role: whose delegation, which one, the file.
pub struct Accepted { pub by: Delegations, pub i: int, pub file: File<Targets> }

/// A file with document `doc` was accepted for delegation `i` of `by`.
pub open spec fn accepted_for(accepted: Set<Accepted>, by: Delegations, i: int, doc: Signed<Targets>) -> bool {
    exists|a: Accepted| #[trigger] accepted.contains(a) && a.by == by && a.i == i && a.file.doc == doc
}

/// Every role in the tree was accepted for exactly the delegation it hangs on.
pub open spec fn grown(n: Node, accepted: Set<Accepted>) -> bool
    decreases n,
{
    &&& n.kids.len() == n.roles().len()
    &&& forall|i: int| 0 <= i < n.kids.len() ==> match #[trigger] n.kids[i] {
        Some(k) => accepted_for(accepted, n.body().delegations->Some_0, i, k.doc) && grown(k, accepted),
        None => true,
    }
}

/// `name` hangs somewhere in the tree.
pub open spec fn hangs(n: Node, name: Name) -> bool
    decreases n,
{
    exists|i: int| 0 <= i < n.kids.len() && i < n.roles().len() && match #[trigger] n.kids[i] {
        Some(k) => n.roles()[i].name == name || hangs(k, name),
        None => false,
    }
}

/// `accepted_for`, and the file has these bytes.
pub open spec fn accepted_as(accepted: Set<Accepted>, by: Delegations, i: int, doc: Signed<Targets>, bytes: Bytes) -> bool {
    exists|a: Accepted| #[trigger] accepted.contains(a) && a.by == by && a.i == i && a.file.doc == doc && a.file.bytes == bytes
}

/// `name` hangs somewhere in the tree, and the file that hangs there has these bytes. A role may be accepted twice, for two delegations: then it
/// is the file that the search goes through that counts, not the other one.
pub open spec fn hangs_as(n: Node, accepted: Set<Accepted>, name: Name, bytes: Bytes) -> bool
    decreases n,
{
    exists|i: int| 0 <= i < n.kids.len() && i < n.roles().len() && match #[trigger] n.kids[i] {
        Some(k) => n.roles()[i].name == name && accepted_as(accepted, n.body().delegations->Some_0, i, k.doc, bytes) || hangs_as(k, accepted, name, bytes),
        None => false,
    }
}

/// A role is left out only if the snapshot does not list it or if it hangs elsewhere in the tree.
pub open spec fn whole(n: Node, top: Node, listed: Map<Name, Meta>) -> bool
    decreases n,
{
    forall|i: int| 0 <= i < n.kids.len() && i < n.roles().len() ==> match #[trigger] n.kids[i] {
        Some(k) => whole(k, top, listed),
        None => !listed.contains_key(role_json(n.roles()[i].name)) || hangs(top, n.roles()[i].name),
    }
}

/// Every date in the tree is later than `t`.
pub open spec fn fresh_tree(n: Node, t: Time) -> bool
    decreases n,
{
    &&& t < n.body().expires
    &&& forall|i: int| 0 <= i < n.kids.len() ==> match #[trigger] n.kids[i] { Some(k) => fresh_tree(k, t), None => true }
}

/// Some role of the tree lists the target.
pub open spec fn lists(n: Node, name: TName) -> bool
    decreases n,
{
    n.body().targets.contains_key(name)
        || exists|i: int| 0 <= i < n.kids.len() && match #[trigger] n.kids[i] { Some(k) => lists(k, name), None => false }
}

/// A role that lists the target is reached through delegations that are all trusted for its path.
pub open spec fn reached(e: Env, n: Node, name: TName, path: Set<Name>) -> bool
    decreases n,
{
    n.body().targets.contains_key(name)
        || exists|i: int| 0 <= i < n.kids.len() && i < n.roles().len() && covers(e, n.roles()[i].paths, name) && !path.contains(n.roles()[i].name)
            && match #[trigger] n.kids[i] { Some(k) => reached(e, k, name, path.insert(n.roles()[i].name)), None => false }
}

/// The same, and a role that is reached so describes the target in this way.
pub open spec fn reached_as(e: Env, n: Node, name: TName, info: Info, path: Set<Name>) -> bool
    decreases n,
{
    n.body().targets.contains_key(name) && n.body().targets[name] == info
        || exists|i: int| 0 <= i < n.kids.len() && i < n.roles().len() && covers(e, n.roles()[i].paths, name) && !path.contains(n.roles()[i].name)
            && match #[trigger] n.kids[i] { Some(k) => reached_as(e, k, name, info, path.insert(n.roles()[i].name)), None => false }
}

/// Some role of the tree delegates to a role with this name, whether that one is loaded or not.
pub open spec fn delegates_to(n: Node, name: Name) -> bool
    decreases n,
{
    exists|i: int| 0 <= i < n.kids.len() && i < n.roles().len()
        && (n.roles()[i].name == name || match #[trigger] n.kids[i] { Some(k) => delegates_to(k, name), None => false })
}

/// A role in the tree: reached by following `at` from `n`.
pub open spec fn node_at(n: Node, at: Seq<int>) -> Option<Node>
    decreases at.len(),
{
    if at.len() == 0 { Some(n) } else if 0 <= at[0] < n.kids.len() {
        match n.kids[at[0]] { Some(k) => node_at(k, at.drop_first()), None => None }
    } else { None }
}

} // verus!
