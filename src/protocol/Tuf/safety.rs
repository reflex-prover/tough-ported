//! T1 to T6 of every run of the system (docs/ghost-log/tuf/property-map.md): the statements, then their proofs from the
//! step relation alone. The other side may publish anything, so each is a statement about an active attacker.
use vstd::prelude::*;
use super::*;
use super::search::*;
use super::client::*;
use super::dist::*;

verus! {

pub open spec fn behavior(cfg: Cfg, b: Seq<World>) -> bool {
    &&& cfg.stored.cycle is None && cfg.stored.now is None
    // What is read from the datastore is a root (`root_of`).
    &&& (cfg.stored.root matches Some(r) ==> own_ids(cfg.env, r.signed.keys))
    &&& b.len() > 0 && b[0] == world_init(cfg)
    &&& forall|k: int| 0 <= k < b.len() - 1 ==> world_next(cfg, #[trigger] b[k], b[k + 1])
}

// ---------------------------------------------------------------
// T1: the root chain
// ---------------------------------------------------------------

/// `r` came with the application and is signed by a threshold of its own keys.
pub open spec fn shipped_root(cfg: Cfg, r: Signed<Root>) -> bool {
    &&& exists|x: Bytes| #[trigger] cfg.shipped.contains(x) && root_of(cfg.env, x) == Some(r)
    &&& signed_for(cfg.env, r.signed, Top::Root, Body::Root(r.signed), r.sigs)
}

/// Each root is signed by a threshold of the keys of the one before it and of its own, and is one version newer.
pub open spec fn linked(e: Env, c: Seq<Signed<Root>>) -> bool {
    forall|i: int| #![trigger c[i]] 0 < i < c.len() ==> succeeds(e, c[i - 1].signed, c[i])
}

/// Where a trusted root comes from: a chain of successors that begins with a shipped root, or with the one that was
/// trusted when the run began.
pub open spec fn root_known(cfg: Cfg, r: Signed<Root>) -> bool {
    exists|c: Seq<Signed<Root>>| #[trigger] linked(cfg.env, c) && c.len() > 0 && c.last() == r
        && (cfg.stored.root == Some(c[0]) || shipped_root(cfg, c[0]))
}

/// How the trusted root may change: to its successor, or to a shipped root that is not older, or to that one's successor.
pub open spec fn root_step(cfg: Cfg, old: Option<Signed<Root>>, new: Option<Signed<Root>>) -> bool {
    ||| new == old
    ||| new matches Some(n) && {
        ||| old matches Some(o) && succeeds(cfg.env, o.signed, n)
        ||| exists|r: Signed<Root>| #[trigger] shipped_root(cfg, r) && (old matches Some(o) ==> o.signed.version <= r.signed.version)
                && (n == r || succeeds(cfg.env, r.signed, n))
    }
}

pub open spec fn docs(c: Seq<File<Root>>) -> Seq<Signed<Root>> { c.map_values(|f: File<Root>| f.doc) }

pub open spec fn t1(cfg: Cfg, b: Seq<World>) -> bool {
    &&& forall|k: int| 0 <= k < b.len() ==> ((#[trigger] b[k]).client.root matches Some(r) ==> root_known(cfg, r))
    &&& forall|k: int| 0 <= k < b.len() - 1 ==> root_step(cfg, (#[trigger] b[k]).client.root, b[k + 1].client.root)
    // The roots a cycle goes through.
    &&& forall|k: int| 0 <= k < b.len() ==> ((#[trigger] b[k]).client.cycle matches Some(y) ==>
            y.chain.len() > 0 && root_known(cfg, y.chain[0].doc) && linked(cfg.env, docs(y.chain)))
    // §5.3.1: the root update goes on "until the latest available one is reached". The cycle goes past it only after the client has
    // asked for the root after its last one, and the answer was that it is not available. TUF also goes past it when the limit on updates is
    // reached (§5.3.3); the load ends there, as in tough (`source: code`).
    &&& forall|k: int| 0 <= k < b.len() ==> ((#[trigger] b[k]).client.cycle matches Some(y) ==> (y.newest || y.fixed ==> none_newer(b[k], y)))
}

/// The client was waiting for the root after `y`'s last one, and was told that it is not available.
pub open spec fn none_newer(w: World, y: Cycle) -> bool { exists|x: int| 0 <= x < w.acts.len() && no_newer(#[trigger] w.acts[x], y) }

pub open spec fn no_newer(a: (Label, Client), y: Cycle) -> bool {
    &&& a.0 matches Label::NoFile(w, begun, why) && w is Root && missing(begun, why)
    &&& a.1.cycle matches Some(z) && z.waiting == Some(Want::Root) && z.chain == y.chain && z.plan == y.plan && z.start == y.start
}

// ---------------------------------------------------------------
// T2: no rollback
// ---------------------------------------------------------------

/// The trusted root version at `s`, 0 if there is none yet.
pub open spec fn root_version(s: Client) -> nat { match s.root { Some(r) => r.signed.version, None => 0 } }

/// Two roots ask the same of `top`: key IDs, threshold and the keys behind them.
pub open spec fn same_role(a: Root, b: Root, top: Top) -> bool {
    &&& a.roles.contains_key(top) && b.roles.contains_key(top) && a.roles[top] == b.roles[top]
    &&& forall|k: KeyId| #[trigger] a.roles[top].keyids.contains(k) ==>
            a.keys.contains_key(k) == b.keys.contains_key(k) && (a.keys.contains_key(k) ==> a.keys[k] == b.keys[k])
}

/// From `i` to `j` the trusted root asks the same of `top`.
pub open spec fn role_kept(b: Seq<World>, i: int, j: int, top: Top) -> bool {
    &&& b[i].client.root is Some
    &&& forall|k: int| i <= k <= j ==> (#[trigger] b[k]).client.root is Some
            && same_role(b[i].client.root->Some_0.signed, b[k].client.root->Some_0.signed, top)
}

/// The trusted timestamp (snapshot) was deleted between `i` and `j`.
pub open spec fn timestamp_dropped(b: Seq<World>, i: int, j: int) -> bool {
    exists|k: int| i <= k < j && (#[trigger] b[k]).client.timestamp is Some && b[k + 1].client.timestamp is None
}
pub open spec fn snapshot_dropped(b: Seq<World>, i: int, j: int) -> bool {
    exists|k: int| i <= k < j && (#[trigger] b[k]).client.snapshot is Some && b[k + 1].client.snapshot is None
}

/// A deletion answers a rotation (§5.3.11): the current root names other timestamp or snapshot keys than the root that
/// was trusted when the update cycle began, and is newer.
pub open spec fn rotation(s: Client) -> bool {
    &&& s.cycle matches Some(y)
    &&& !y.fixed && rotated(y.base, y.root()) && s.root == Some(y.chain.last().doc)
}

/// `base` is the root that was trusted when the cycle began.
pub open spec fn base_kept(s: Client, s_: Client) -> bool {
    s_.cycle matches Some(y_) ==> (s.cycle matches Some(y) && y.base == y_.base) || (s.root matches Some(r) ==> y_.base == r.signed)
}

pub open spec fn timestamp_at(cfg: Cfg, s: Client) -> Option<Listing> {
    match s.root { Some(r) => trusted_timestamp(cfg.env, r.signed, s.timestamp), None => None }
}
pub open spec fn snapshot_at(cfg: Cfg, s: Client) -> Option<Listing> {
    match s.root { Some(r) => trusted_snapshot(cfg.env, r.signed, s.snapshot), None => None }
}

/// `n` is not older than `o`: its own version, and the version of every file `o` lists, delegated roles included, which
/// it still lists.
pub open spec fn not_older(o: Listing, n: Listing) -> bool { o.version <= n.version && no_older(o, n) }

pub open spec fn t2(cfg: Cfg, b: Seq<World>) -> bool {
    &&& forall|i: int, j: int| 0 <= i <= j < b.len() ==> root_version((#[trigger] b[i]).client) <= root_version((#[trigger] b[j]).client)
    &&& forall|i: int, j: int| 0 <= i <= j < b.len() && role_kept(b, i, j, Top::Timestamp) && !timestamp_dropped(b, i, j)
            && timestamp_at(cfg, (#[trigger] b[i]).client) is Some
            ==> timestamp_at(cfg, (#[trigger] b[j]).client) is Some
                && not_older(timestamp_at(cfg, b[i].client)->Some_0, timestamp_at(cfg, b[j].client)->Some_0)
    &&& forall|i: int, j: int| 0 <= i <= j < b.len() && role_kept(b, i, j, Top::Snapshot) && !snapshot_dropped(b, i, j)
            && snapshot_at(cfg, (#[trigger] b[i]).client) is Some
            ==> snapshot_at(cfg, (#[trigger] b[j]).client) is Some
                && not_older(snapshot_at(cfg, b[i].client)->Some_0, snapshot_at(cfg, b[j].client)->Some_0)
    &&& forall|k: int| 0 <= k < b.len() - 1 && ((#[trigger] b[k]).client.timestamp is Some && b[k + 1].client.timestamp is None
            || b[k].client.snapshot is Some && b[k + 1].client.snapshot is None) ==> rotation(b[k].client)
    &&& forall|k: int| 0 <= k < b.len() - 1 ==> base_kept((#[trigger] b[k]).client, b[k + 1].client)
    // What a cycle works with is the trusted state itself.
    &&& forall|k: int| 0 <= k < b.len() ==> ((#[trigger] b[k]).client.cycle matches Some(y) ==> {
            &&& (y.fixed ==> b[k].client.root == Some(y.chain.last().doc))
            &&& (y.snapshot is Some ==> b[k].client.timestamp == Some(y.timestamp->Some_0.doc))
            &&& (y.targets is Some ==> b[k].client.snapshot == Some(y.snapshot->Some_0.doc))
        })
}

// ---------------------------------------------------------------
// T3: nothing expired
// ---------------------------------------------------------------

/// Every document the cycle holds is fresh at its start.
pub open spec fn cycle_fresh(y: Cycle) -> bool {
    &&& (y.fixed ==> fresh(y, y.root().expires))
    &&& (y.timestamp matches Some(f) ==> fresh(y, f.doc.signed.expires))
    &&& (y.snapshot matches Some(f) ==> fresh(y, f.doc.signed.expires))
    &&& (y.targets matches Some(f) ==> fresh(y, f.doc.signed.expires))
    &&& forall|a: Accepted| #[trigger] y.accepted.contains(a) ==> fresh(y, a.file.doc.signed.expires)
}

pub open spec fn t3(cfg: Cfg, b: Seq<World>) -> bool {
    // Every cycle holds metadata to its expiration, unless the application asked for one that does not.
    &&& forall|k: int| 0 <= k < b.len() ==> ((#[trigger] b[k]).client.cycle matches Some(y) ==> cycle_fresh(y) && (y.plan.enforce || cfg.lax))
    // The time of a cycle is a time the client has seen, and that time does not go back.
    &&& forall|k: int| 0 <= k < b.len() ==> ((#[trigger] b[k]).client.cycle matches Some(y) ==>
            (b[k].client.clock matches Some(t) && y.start <= t))
    &&& forall|i: int, j: int| 0 <= i <= j < b.len() ==> ((#[trigger] b[i]).client.clock matches Some(t) ==>
            ((#[trigger] b[j]).client.clock matches Some(u) && t <= u))
    // Both are readings of the clock: of this run, or the one that the datastore kept from an earlier run.
    &&& forall|k: int| 0 <= k < b.len() ==> clock_read(cfg, #[trigger] b[k])
    // A target is opened only while everything the client relies on is still unexpired, by a reading of the clock that was made
    // after every earlier target was opened and after the cycle began.
    &&& forall|k: int, o: (TName, Info)| 0 <= k < b.len() - 1 && #[trigger] newly_opened(b[k], b[k + 1], o) ==>
            (b[k].client.cycle matches Some(y) && (y.plan.enforce ==> (b[k].client.now matches Some(t) && own_reading(b[k], t) && all_fresh(y, t))))
}

/// The client read the clock, it said `t`, and nothing has relied on that yet.
pub open spec fn own_reading(w: World, t: Time) -> bool {
    exists|x: int| 0 <= x < w.acts.len() && (#[trigger] w.acts[x]).0 == Label::Clock(t)
        && forall|z: int| x < z < w.acts.len() ==> !((#[trigger] w.acts[z]).0 is Begin || w.acts[z].0 is Open || w.acts[z].0 is Clock)
}

/// The client was told the time `t`, or the datastore held it when the run began.
pub open spec fn was_read(cfg: Cfg, w: World, t: Time) -> bool {
    cfg.stored.clock == Some(t) || exists|x: int| 0 <= x < w.acts.len() && (#[trigger] w.acts[x]).0 == Label::Clock(t)
}

pub open spec fn clock_read(cfg: Cfg, w: World) -> bool {
    &&& (w.client.clock matches Some(t) ==> was_read(cfg, w, t))
    &&& (w.client.cycle matches Some(y) ==> was_read(cfg, w, y.start))
    &&& (w.client.now matches Some(t) ==> own_reading(w, t))
}

pub open spec fn newly_opened(w: World, w_: World, o: (TName, Info)) -> bool {
    &&& w_.client.cycle matches Some(y_)
    &&& #[trigger] y_.opened.contains(o)
    &&& !(w.client.cycle matches Some(y) && y.opened.contains(o))
}

// ---------------------------------------------------------------
// T4: timestamp, snapshot and targets agree
// ---------------------------------------------------------------

pub open spec fn cycle_listed(e: Env, y: Cycle) -> bool {
    &&& (y.timestamp matches Some(f) ==> (e.timestamp_in)(f.bytes) == Some(f.doc) && only_snapshot(f.doc.signed)
            && signed_for(e, y.root(), Top::Timestamp, Body::Timestamp(f.doc.signed), f.doc.sigs))
    &&& (y.snapshot matches Some(f) ==> (e.snapshot_in)(f.bytes) == Some(f.doc) && y.timestamp is Some
            && as_listed(e, y.timestamp->Some_0.doc.signed.meta[snapshot_json()], f.bytes, f.doc.signed.version)
            && f.doc.signed.meta.contains_key(targets_json())
            && signed_for(e, y.root(), Top::Snapshot, Body::Snapshot(f.doc.signed), f.doc.sigs))
    &&& (y.targets matches Some(f) ==> targets_of(e, f.bytes) == Some(f.doc) && y.snapshot is Some
            && as_listed(e, y.snapshot->Some_0.doc.signed.meta[targets_json()], f.bytes, f.doc.signed.version)
            && signed_for(e, y.root(), Top::Targets, Body::Targets(f.doc.signed), f.doc.sigs))
    &&& forall|a: Accepted| #[trigger] y.accepted.contains(a) ==> role_listed(e, y, a)
}

/// A delegated role's file is what the snapshot lists for its name, and is signed as its delegator requires.
pub open spec fn role_listed(e: Env, y: Cycle, a: Accepted) -> bool {
    &&& y.snapshot matches Some(sn)
    &&& 0 <= a.i < a.by.roles.len()
    &&& targets_of(e, a.file.bytes) == Some(a.file.doc)
    &&& sn.doc.signed.meta.contains_key(role_json(a.by.roles[a.i].name))
    &&& as_listed(e, sn.doc.signed.meta[role_json(a.by.roles[a.i].name)], a.file.bytes, a.file.doc.signed.version)
    &&& signed_for_delegation(e, a.by, a.i, a.file.doc)
    &&& delegates(y, a.by)
}

pub open spec fn t4(cfg: Cfg, b: Seq<World>) -> bool {
    forall|k: int| 0 <= k < b.len() ==> ((#[trigger] b[k]).client.cycle matches Some(y) ==> cycle_listed(cfg.env, y))
}

// ---------------------------------------------------------------
// T5: the target
// ---------------------------------------------------------------

/// Following `at` from `n` leads to a role that lists the target as `i`. Every delegation on the way is trusted for the
/// path. No role before it does: each earlier delegation at each level is not trusted for the path, or closes a cycle,
/// or was searched to the end without a result and is not terminating.
pub open spec fn first_match(e: Env, n: Node, name: TName, path: Set<Name>, at: Seq<int>, i: Info) -> bool
    decreases at.len(),
{
    if at.len() == 0 { n.body().targets.contains_key(name) && n.body().targets[name] == i } else {
        &&& !n.body().targets.contains_key(name)
        &&& 0 <= at[0] < n.roles().len() && n.kids.len() == n.roles().len()
        &&& covers(e, n.roles()[at[0]].paths, name) && !path.contains(n.roles()[at[0]].name)
        &&& n.kids[at[0]] matches Some(k) && first_match(e, k, name, path.insert(n.roles()[at[0]].name), at.drop_first(), i)
        &&& forall|j: int| 0 <= j < at[0] ==> passed(e, n, name, path, j)
    }
}

/// The search goes past delegation `j` of `n`.
pub open spec fn passed(e: Env, n: Node, name: TName, path: Set<Name>, j: int) -> bool {
    let d = n.roles()[j];
    ||| !covers(e, d.paths, name)
    ||| path.contains(d.name)
    ||| !d.terminating && n.kids[j] is Some && search(e, n.kids[j]->Some_0, name, path.insert(d.name)) == Found::Miss
}

/// The first role in search order that lists the target describes these bytes (and the file name, if there is one).
pub open spec fn vouched(e: Env, n: Node, name: TName, bytes: Bytes, file: Option<Name>) -> bool {
    exists|at: Seq<int>, i: Info| #[trigger] first_match(e, n, name, set![], at, i) && target_ok(e, i, bytes)
        && (file matches Some(f) ==> saved_name(e, name, i, f))
}

/// The client may hand out `bytes` as the target.
pub open spec fn target_found(e: Env, s: Client, name: TName, bytes: Bytes, file: Option<Name>) -> bool {
    &&& s.cycle matches Some(y)
    &&& y.tree matches Some(n)
    &&& y.targets is Some && y.targets->Some_0.doc == n.doc && grown(n, y.accepted)
    &&& vouched(e, n, name, bytes, file)
}

/// What the client says about a target, and the state it says it in.
pub open spec fn target_true(e: Env, m: Msg, s: Client) -> bool {
    match m {
        Msg::Target(name, bytes) => target_found(e, s, name, bytes, None),
        Msg::Saved(name, _, file, bytes) => target_found(e, s, name, bytes, Some(file)),
        Msg::Absent(name) => {
            &&& s.cycle matches Some(y)
            &&& y.tree matches Some(n)
            &&& !(lookup(e, n, name) is Hit)
        },
        _ => true,
    }
}

pub open spec fn t5(cfg: Cfg, b: Seq<World>) -> bool {
    &&& forall|k: int, x: int| 0 <= k < b.len() && 0 <= x < b[k].out.len() ==>
            target_true(cfg.env, (#[trigger] b[k].out[x]).0, b[k].out[x].1)
    // Only what the snapshot does not list, or what hangs on another delegation, is left out of the tree.
    &&& forall|k: int| 0 <= k < b.len() ==> ((#[trigger] b[k]).client.cycle matches Some(y) ==>
            (y.tree matches Some(n) ==> y.targets is Some && y.targets->Some_0.doc == n.doc && y.snapshot is Some && grown(n, y.accepted)
                && whole(n, n, y.snapshot->Some_0.doc.signed.meta)))
}

// ---------------------------------------------------------------
// T6: copies
// ---------------------------------------------------------------

pub open spec fn copy_true(e: Env, m: Msg, s: Client) -> bool {
    m matches Msg::Copy(k, _, file, bytes) ==> copy_ok(e, s, k, file, bytes)
}

/// Older root `i` is signed by itself and signs the next newer version, which is the root the cycle began with or an
/// older root found before it.
pub open spec fn older_root(e: Env, y: Cycle, i: int) -> bool {
    &&& root_of(e, y.older[i].bytes) == Some(y.older[i].doc)
    &&& exists|next: Signed<Root>| #[trigger] known_newer(y, i, next) && succeeds(e, y.older[i].doc.signed, next)
    &&& signed_for(e, y.older[i].doc.signed, Top::Root, Body::Root(y.older[i].doc.signed), y.older[i].doc.sigs)
}

/// Older roots lead up to the one the cycle began with.
pub open spec fn older_chain(e: Env, y: Cycle) -> bool {
    forall|i: int| #![trigger y.older[i]] 0 <= i < y.older.len() ==> older_root(e, y, i)
}

pub open spec fn t6(cfg: Cfg, b: Seq<World>) -> bool {
    &&& forall|k: int, x: int| 0 <= k < b.len() && 0 <= x < b[k].out.len() ==>
            copy_true(cfg.env, (#[trigger] b[k].out[x]).0, b[k].out[x].1)
    // The state a copy was made in had passed T1, T3 and T4.
    &&& forall|k: int, x: int| 0 <= k < b.len() && 0 <= x < b[k].out.len() ==>
            ((#[trigger] b[k].out[x]).1.cycle matches Some(y) ==> y.chain.len() > 0 && root_known(cfg, y.chain[0].doc)
                && linked(cfg.env, docs(y.chain)) && cycle_listed(cfg.env, y) && cycle_fresh(y) && (y.plan.enforce || cfg.lax) && older_chain(cfg.env, y))
}

/// Every action was allowed in the state it was taken in (`guard`). So every file was asked for, at the address where TUF puts it;
/// it was accepted where the rules allow it, or refused for a reason that is true of it: a file that the client would have
/// accepted is given up only because a call to its own machine failed. And every reading of the clock was used, unless the clock
/// went back or such a call failed.
pub open spec fn accounted(cfg: Cfg, b: Seq<World>) -> bool {
    forall|k: int, x: int| 0 <= k < b.len() && 0 <= x < b[k].acts.len() ==>
        guard(client_consts(cfg), (#[trigger] b[k].acts[x]).1, b[k].acts[x].0) && explained(cfg.env, b[k].acts[x].1, b[k].acts[x].0)
}

pub open spec fn explained(e: Env, s: Client, l: Label) -> bool {
    match l {
        Label::Ask(w, at) => s.cycle matches Some(y) && at == address(e, y, w) && (w is Target ==> (e.below)(at, y.plan.targets)),
        Label::Discard(w, bytes, why) => (s.cycle matches Some(y) && asked(y, w)) && faulty(e, s, w, bytes, why)
            && (!acceptable(e, s, w, bytes) || (why matches Reason::Host(call) && e.fails.contains(call))),
        Label::Cut(w, got) => s.cycle matches Some(y) && asked(y, w) && got.len() > limit(y, w),
        Label::NoFile(w, _, _) => s.cycle matches Some(y) && asked(y, w),
        Label::Unused(t, call) => match call { None => set_back(s, t), Some(call) => e.fails.contains(call) },
        // The root to begin with cannot be read, or is not signed by itself.
        Label::NoRoot(file, why) => {
            let d = match file { Some(b) => root_of(e, b), None => s.root };
            match why {
                Reason::Malformed => file is Some && d is None,
                Reason::Signatures => d matches Some(d) && (repeats(d.sigs) || !signed_for(e, d.signed, Top::Root, Body::Root(d.signed), d.sigs)),
                Reason::Host(call) => e.fails.contains(call) && (d matches Some(d) && call == Call::Canonical(Body::Root(d.signed))),
                _ => false,
            }
        },
        // As many roots as the application allows, or no number after the last one.
        Label::Enough => s.cycle matches Some(y) && (y.chain.len() > y.plan.max_updates || y.root().version >= last_version()),
        Label::Frozen => s.cycle matches Some(y) && y.plan.enforce && y.root().expires <= y.start,
        Label::Stale(t) => s.cycle matches Some(y) && y.plan.enforce && s.now == Some(t) && !all_fresh(y, t),
        Label::Reserved(by, i) => 0 <= i < by.roles.len() && reserved((e.encode)(by.roles[i].name)),
        Label::Misplaced(name) => exists|n: Node| #[trigger] grown_whole(s, n) && lists(n, name) && !reached(e, n, name, set![]),
        Label::NotFound(name) | Label::Missing(name) => s.cycle matches Some(y) && (y.tree matches Some(n) && !(lookup(e, n, name) is Hit)),
        Label::Torn(k, _, file) => e.fails.contains(Call::WriteFile) && exists|bytes: Bytes| copy_ok(e, s, k, file, bytes),
        _ => true,
    }
}

pub open spec fn safe(cfg: Cfg, b: Seq<World>) -> bool {
    accounted(cfg, b) && t1(cfg, b) && t2(cfg, b) && t3(cfg, b) && t4(cfg, b) && t5(cfg, b) && t6(cfg, b)
}

// ---------------------------------------------------------------
// Proofs
// ---------------------------------------------------------------

/// What holds of the client in every state.
pub open spec fn holds(cfg: Cfg, s: Client) -> bool {
    &&& (s.root matches Some(r) ==> root_known(cfg, r))
    // A reading that nothing has relied on yet is the latest time seen.
    &&& (s.now is Some ==> s.clock == s.now)
    &&& (s.cycle matches Some(y) ==> cycle_holds(cfg, s, y))
}

/// The current root is trusted, or it is the successor of the trusted one, or the cycle began with a shipped root.
pub open spec fn next_root(cfg: Cfg, s: Client, y: Cycle) -> bool {
    ||| s.root == Some(y.chain.last().doc)
    ||| y.chain.len() >= 2 && s.root == Some(y.chain[y.chain.len() - 2].doc)
    ||| y.chain.len() <= 2 && shipped_root(cfg, y.chain[0].doc) && (s.root matches Some(o) ==> o.signed.version <= y.chain[0].doc.signed.version)
}

pub open spec fn cycle_holds(cfg: Cfg, s: Client, y: Cycle) -> bool {
    &&& y.chain.len() > 0 && root_known(cfg, y.chain[0].doc) && linked(cfg.env, docs(y.chain))
    &&& next_root(cfg, s, y)
    &&& (y.fixed ==> s.root == Some(y.chain.last().doc))
    &&& (y.timestamp is Some ==> y.fixed)
    &&& (y.waiting == Some(Want::Root) ==> !y.fixed && !y.newest)
    &&& (y.snapshot is Some ==> y.timestamp is Some && s.timestamp == Some(y.timestamp->Some_0.doc))
    &&& (y.targets is Some ==> y.snapshot is Some && s.snapshot == Some(y.snapshot->Some_0.doc))
    // Accepted, not yet written: no older than what it replaces.
    &&& (y.timestamp matches Some(f) ==> (trusted_timestamp(cfg.env, y.root(), s.timestamp) matches Some(o) ==> not_older(o, f.doc.signed)))
    &&& (y.snapshot matches Some(f) ==> (trusted_snapshot(cfg.env, y.root(), s.snapshot) matches Some(o) ==> not_older(o, f.doc.signed)))
    &&& cycle_fresh(y) && (y.plan.enforce || cfg.lax)
    &&& s.clock matches Some(t)
    &&& y.start <= t
    &&& cycle_listed(cfg.env, y)
    &&& older_chain(cfg.env, y)
    &&& (y.tree matches Some(n) ==> y.targets is Some && y.targets->Some_0.doc == n.doc && y.snapshot is Some && grown(n, y.accepted)
            && whole(n, n, y.snapshot->Some_0.doc.signed.meta))
    &&& forall|o: (TName, Info)| #[trigger] y.opened.contains(o) ==> y.tree is Some
            && lookup(cfg.env, y.tree->Some_0, o.0) == Found::Hit(o.1)
}

/// The two search functions as one statement: a hit has a first match behind it.
proof fn search_first(e: Env, n: Node, name: TName, path: Set<Name>, i: int) -> (at: Seq<int>)
    requires i < 0 ==> search(e, n, name, path) is Hit, 0 <= i ==> search_from(e, n, name, path, i) is Hit,
    ensures
        i < 0 ==> first_match(e, n, name, path, at, search(e, n, name, path)->Hit_0),
        0 <= i ==> {
            &&& at.len() > 0 && i <= at[0] < n.roles().len() && n.kids.len() == n.roles().len()
            &&& covers(e, n.roles()[at[0]].paths, name) && !path.contains(n.roles()[at[0]].name)
            &&& n.kids[at[0]] is Some
            &&& first_match(e, n.kids[at[0]]->Some_0, name, path.insert(n.roles()[at[0]].name), at.drop_first(), search_from(e, n, name, path, i)->Hit_0)
            &&& forall|j: int| i <= j < at[0] ==> passed(e, n, name, path, j)
        },
    decreases n, if i < 0 { n.roles().len() + 1int } else { n.roles().len() - i },
{
    if i < 0 {
        if n.body().targets.contains_key(name) { seq![] } else { search_first(e, n, name, path, 0) }
    } else {
        let d = n.roles()[i];
        if !covers(e, d.paths, name) || path.contains(d.name) {
            search_first(e, n, name, path, i + 1)
        } else {
            let k = n.kids[i]->Some_0;
            assert(decreases_to!(n => n.kids[i]->Some_0));
            if search(e, k, name, path.insert(d.name)) is Hit {
                let rest = search_first(e, k, name, path.insert(d.name), -1);
                let at = seq![i] + rest;
                assert(at.drop_first() =~= rest);
                at
            } else {
                search_first(e, n, name, path, i + 1)
            }
        }
    }
}

proof fn grown_more(n: Node, a: Set<Accepted>, b: Set<Accepted>)
    requires grown(n, a), a.subset_of(b),
    ensures grown(n, b),
    decreases n,
{
    assert forall|i: int| 0 <= i < n.kids.len() implies match #[trigger] n.kids[i] {
        Some(k) => accepted_for(b, n.body().delegations->Some_0, i, k.doc) && grown(k, b),
        None => true,
    } by {
        if n.kids[i] is Some {
            assert(decreases_to!(n => n.kids[i]->Some_0));
            grown_more(n.kids[i]->Some_0, a, b);
        }
    }
}

proof fn chain_known(cfg: Cfg, c: Seq<Signed<Root>>, i: int)
    requires 0 <= i < c.len(), root_known(cfg, c[0]), linked(cfg.env, c),
    ensures root_known(cfg, c[i]),
    decreases i,
{
    if i > 0 {
        chain_known(cfg, c, i - 1);
        let d = choose|d: Seq<Signed<Root>>| #[trigger] linked(cfg.env, d) && d.len() > 0 && d.last() == c[i - 1]
            && (cfg.stored.root == Some(d[0]) || shipped_root(cfg, d[0]));
        let d_ = d.push(c[i]);
        assert(succeeds(cfg.env, c[i - 1].signed, c[i]));
        assert forall|j: int| #![trigger d_[j]] 0 < j < d_.len() implies succeeds(cfg.env, d_[j - 1].signed, d_[j]) by {
            assert(d_[j - 1] == d[j - 1]);
            if j < d.len() { assert(d_[j] == d[j]); }
        }
        assert(linked(cfg.env, d_) && d_[0] == d[0]);
    }
}

/// The older roots a cycle has stay vouched for.
proof fn older_stay(e: Env, y: Cycle, y_: Cycle)
    requires older_chain(e, y), y.older.is_prefix_of(y_.older), y_.chain[0] == y.chain[0],
    ensures forall|i: int| #![trigger y_.older[i]] 0 <= i < y.older.len() ==> older_root(e, y_, i),
{
    assert forall|i: int| #![trigger y_.older[i]] 0 <= i < y.older.len() implies older_root(e, y_, i) by {
        assert(y_.older[i] == y.older[i]);
        assert(older_root(e, y, i));
        let next = choose|next: Signed<Root>| #[trigger] known_newer(y, i, next) && succeeds(e, y.older[i].doc.signed, next);
        if next != y.chain[0].doc {
            let j = choose|j: int| 0 <= j < i && (#[trigger] y.older[j]).doc == next;
            assert(y_.older[j].doc == next);
        }
        assert(known_newer(y_, i, next));
    }
}

/// The labels that change which root is current or trusted.
#[verifier::spinoff_prover]
proof fn holds_root_step(cfg: Cfg, s: Client, l: Label, s_: Client)
    requires holds(cfg, s), step(client_consts(cfg), s, l, s_),
        l is Begin || l is NewRoot || l is RootDone || l is KeepRoot || l is DropTimestamp || l is DropSnapshot,
    ensures holds(cfg, s_), root_step(cfg, s.root, s_.root),
{
    hide(search); hide(grown); hide(whole); hide(vouchers); hide(fresh_tree);
    hide(root_of); hide(succeeds);
    hide(signed_for); hide(faulty); hide(as_listed); hide(no_older); hide(repeats); hide(no_root);
    let e = cfg.env;
    let y = s.cycle->Some_0;
    let y_ = s_.cycle->Some_0;
    if s.cycle is Some { assert(cycle_holds(cfg, s, y)); }
    if s.cycle is Some && s_.cycle is Some && !(l is Begin) { older_stay(e, y, y_); }
    match l {
        Label::Begin(f, _, _) => {
            let one = seq![f.doc];
            assert(docs(y_.chain) =~= one);
            assert(linked(e, one));
            if s.root != Some(f.doc) { assert(shipped_root(cfg, f.doc)); }
            assert(root_known(cfg, f.doc)) by { if s.root != Some(f.doc) { assert(one.last() == f.doc && one[0] == f.doc); } }
            assert(cycle_holds(cfg, s_, y_));
        }
        Label::NewRoot(f) => {
            let c = docs(y.chain);
            let c_ = docs(y_.chain);
            assert forall|i: int| #![trigger c_[i]] 0 < i < c_.len() implies succeeds(e, c_[i - 1].signed, c_[i]) by {
                assert(c_[i - 1] == c[i - 1]);
                if i < c.len() { assert(c_[i] == c[i]); }
            }
            assert(y_.chain[0] == y.chain[0]);
            assert(cycle_holds(cfg, s_, y_));
        }
        Label::KeepRoot => {
            let c = docs(y.chain);
            chain_known(cfg, c, c.len() - 1);
            if c.len() >= 2 { assert(succeeds(e, c[c.len() - 2].signed, c[c.len() - 1])); }
            assert(cycle_holds(cfg, s_, y_));
        }
        _ => { assert(cycle_holds(cfg, s_, y_)); }
    }
}

/// The labels that ask, give up or read the clock, and those that end a cycle.
#[verifier::spinoff_prover]
proof fn holds_wait_step(cfg: Cfg, s: Client, l: Label, s_: Client)
    requires holds(cfg, s), step(client_consts(cfg), s, l, s_),
        l is Restart || l is Clock || l is Ask || l is NoFile || l is Cut || l is Discard || l is Frozen || l is Enough || l is Reserved || l is Misplaced || l is Stale,
    ensures holds(cfg, s_), s_.root == s.root,
{
    hide(search); hide(grown); hide(whole); hide(vouchers); hide(fresh_tree);
    hide(signed_for); hide(faulty); hide(as_listed); hide(no_older); hide(repeats); hide(no_root);
    let y = s.cycle->Some_0;
    let y_ = s_.cycle->Some_0;
    if s.cycle is Some { assert(cycle_holds(cfg, s, y)); }
    if s_.cycle is Some { older_stay(cfg.env, y, y_); assert(cycle_holds(cfg, s_, y_)); }
}

/// The labels that accept or keep one of the listed files.
#[verifier::spinoff_prover]
proof fn holds_file_step(cfg: Cfg, s: Client, l: Label, s_: Client)
    requires holds(cfg, s), step(client_consts(cfg), s, l, s_),
        l is NewTimestamp || l is KeepTimestamp || l is NewSnapshot || l is KeepSnapshot || l is NewTargets,
    ensures holds(cfg, s_), s_.root == s.root,
{
    hide(search); hide(grown); hide(whole); hide(vouchers); hide(fresh_tree);
    let e = cfg.env;
    let y = s.cycle->Some_0;
    let y_ = s_.cycle->Some_0;
    assert(cycle_holds(cfg, s, y));
    older_stay(e, y, y_);
    // A role is accepted only after the snapshot and the targets are.
    assert forall|x: Accepted| #[trigger] y_.accepted.contains(x) implies role_listed(e, y_, x) by {
        assert(role_listed(e, y, x));
        still_delegates(y, y_, x.by);
    }
    assert(cycle_holds(cfg, s_, y_));
}

/// The labels of the delegated roles, the targets and the older roots.
#[verifier::spinoff_prover]
proof fn holds_tree_step(cfg: Cfg, s: Client, l: Label, s_: Client)
    requires holds(cfg, s), step(client_consts(cfg), s, l, s_), l is NewRole || l is Loaded || l is Open || l is OlderRoot,
    ensures holds(cfg, s_), s_.root == s.root,
{
    hide(search); hide(grown); hide(whole); hide(vouchers); hide(fresh_tree);
    let e = cfg.env;
    let y = s.cycle->Some_0;
    let y_ = s_.cycle->Some_0;
    assert(cycle_holds(cfg, s, y));
    assert forall|x: Accepted| #[trigger] y_.accepted.contains(x) implies role_listed(e, y_, x) && fresh(y_, x.file.doc.signed.expires) by {
        if !y.accepted.contains(x) { assert(l is NewRole && x == l->NewRole_0); } else { assert(role_listed(e, y, x)); }
        still_delegates(y, y_, x.by);
    }
    older_stay(e, y, y_);
    if let Label::OlderRoot(newer, f) = l {
        assert forall|i: int| #![trigger y_.older[i]] 0 <= i < y_.older.len() implies older_root(e, y_, i) by {
            if i == y.older.len() {
                if newer != y.chain[0].doc {
                    let j = choose|j: int| 0 <= j < i && (#[trigger] y.older[j]).doc == newer;
                    assert(y_.older[j].doc == newer);
                }
                assert(known_newer(y_, i, newer));
            }
        }
    }
    assert(cycle_holds(cfg, s_, y_));
}

proof fn holds_step(cfg: Cfg, s: Client, l: Label, s_: Client)
    requires holds(cfg, s), step(client_consts(cfg), s, l, s_),
    ensures holds(cfg, s_), root_step(cfg, s.root, s_.root),
{
    hide(holds); hide(guard); hide(effect); hide(root_step);
    match l {
        Label::Begin(..) | Label::NewRoot(_) | Label::RootDone | Label::KeepRoot | Label::DropTimestamp | Label::DropSnapshot => { holds_root_step(cfg, s, l, s_); }
        Label::Restart | Label::Clock(_) | Label::Ask(..) | Label::NoFile(..) | Label::Cut(..) | Label::Discard(..) | Label::Frozen | Label::Enough | Label::Reserved(..)
            | Label::Misplaced(_) | Label::Stale(_) => { holds_wait_step(cfg, s, l, s_); reveal(root_step); }
        Label::NewTimestamp(_) | Label::KeepTimestamp | Label::NewSnapshot(_) | Label::KeepSnapshot | Label::NewTargets(_) => {
            holds_file_step(cfg, s, l, s_);
            reveal(root_step);
        }
        Label::NewRole(_) | Label::Loaded(..) | Label::Open(..) | Label::OlderRoot(..) => { holds_tree_step(cfg, s, l, s_); reveal(root_step); }
        _ => { assert(s_ == s) by { reveal(effect); } reveal(root_step); }
    }
}

/// Roles are only added, and the top-level targets role stays.
proof fn still_delegates(y: Cycle, y_: Cycle, by: Delegations)
    requires delegates(y, by), y.accepted.subset_of(y_.accepted), y.targets is Some ==> y_.targets == y.targets,
    ensures delegates(y_, by),
{
    if !(y.targets matches Some(t) && t.doc.signed.delegations == Some(by)) {
        let p = choose|p: Accepted| #[trigger] y.accepted.contains(p) && p.file.doc.signed.delegations == Some(by);
        assert(y_.accepted.contains(p));
    }
}

/// Every trusted root names its keys by their own IDs.
proof fn known_ids(cfg: Cfg, r: Signed<Root>)
    requires root_known(cfg, r), cfg.stored.root matches Some(o) ==> own_ids(cfg.env, o.signed.keys),
    ensures own_ids(cfg.env, r.signed.keys),
{
    let c = choose|c: Seq<Signed<Root>>| #[trigger] linked(cfg.env, c) && c.len() > 0 && c.last() == r && (cfg.stored.root == Some(c[0]) || shipped_root(cfg, c[0]));
    if c.len() > 1 { assert(succeeds(cfg.env, c[c.len() - 2].signed, c[c.len() - 1])); }
}

/// Two roots that ask the same of a role find the same signatures.
proof fn same_role_vouchers(e: Env, a: Root, b: Root, top: Top, body: Body, sigs: Seq<Sig>)
    requires same_role(a, b, top),
    ensures vouchers(e, a.keys, a.roles[top], body, sigs) == vouchers(e, b.keys, b.roles[top], body, sigs),
    decreases sigs.len(),
{
    if sigs.len() > 0 {
        same_role_vouchers(e, a, b, top, body, sigs.drop_last());
        assert(vouches(e, a.keys, a.roles[top], body, sigs.last()) == vouches(e, b.keys, b.roles[top], body, sigs.last()));
    }
}

/// The trusted timestamp and snapshot over one step.
proof fn no_rollback_step(cfg: Cfg, s: Client, l: Label, s_: Client)
    requires
        holds(cfg, s), step(client_consts(cfg), s, l, s_), s.root is Some, s_.root is Some,
        own_ids(cfg.env, s.root->Some_0.signed.keys), own_ids(cfg.env, s_.root->Some_0.signed.keys),
    ensures
        same_role(s.root->Some_0.signed, s_.root->Some_0.signed, Top::Timestamp) && !(s.timestamp is Some && s_.timestamp is None)
            && timestamp_at(cfg, s) is Some ==> timestamp_at(cfg, s_) is Some && not_older(timestamp_at(cfg, s)->Some_0, timestamp_at(cfg, s_)->Some_0),
        same_role(s.root->Some_0.signed, s_.root->Some_0.signed, Top::Snapshot) && !(s.snapshot is Some && s_.snapshot is None)
            && snapshot_at(cfg, s) is Some ==> snapshot_at(cfg, s_) is Some && not_older(snapshot_at(cfg, s)->Some_0, snapshot_at(cfg, s_)->Some_0),
{
    let e = cfg.env;
    let (r, r_) = (s.root->Some_0.signed, s_.root->Some_0.signed);
    if s.cycle is Some { assert(cycle_holds(cfg, s, s.cycle->Some_0)); }
    if same_role(r, r_, Top::Timestamp) && s.timestamp is Some {
        same_role_vouchers(e, r, r_, Top::Timestamp, Body::Timestamp(s.timestamp->Some_0.signed), s.timestamp->Some_0.sigs);
    }
    if same_role(r, r_, Top::Snapshot) && s.snapshot is Some {
        same_role_vouchers(e, r, r_, Top::Snapshot, Body::Snapshot(s.snapshot->Some_0.signed), s.snapshot->Some_0.sigs);
    }
}

/// The same, of step `k` of a run.
proof fn no_rollback_at(cfg: Cfg, b: Seq<World>, k: int)
    requires
        behavior(cfg, b), 0 <= k < b.len() - 1, holds(cfg, b[k].client), holds(cfg, b[k + 1].client), b[k].client.root is Some, b[k + 1].client.root is Some,
    ensures
        same_role(b[k].client.root->Some_0.signed, b[k + 1].client.root->Some_0.signed, Top::Timestamp) && !(b[k].client.timestamp is Some && b[k + 1].client.timestamp is None)
            && timestamp_at(cfg, b[k].client) is Some
            ==> timestamp_at(cfg, b[k + 1].client) is Some && not_older(timestamp_at(cfg, b[k].client)->Some_0, timestamp_at(cfg, b[k + 1].client)->Some_0),
        same_role(b[k].client.root->Some_0.signed, b[k + 1].client.root->Some_0.signed, Top::Snapshot) && !(b[k].client.snapshot is Some && b[k + 1].client.snapshot is None)
            && snapshot_at(cfg, b[k].client) is Some
            ==> snapshot_at(cfg, b[k + 1].client) is Some && not_older(snapshot_at(cfg, b[k].client)->Some_0, snapshot_at(cfg, b[k + 1].client)->Some_0),
{
    hide(guard);
    hide(effect);
    hide(timestamp_at);
    hide(snapshot_at);
    hide(own_ids);
    let (s, s_) = (b[k].client, b[k + 1].client);
    assert(world_next(cfg, b[k], b[k + 1]));
    if s_ != s {
        let l = choose|l: Label| #[trigger] client_step(cfg, b[k], l, b[k + 1]);
        known_ids(cfg, s.root->Some_0);
        known_ids(cfg, s_.root->Some_0);
        no_rollback_step(cfg, s, l, s_);
    }
}

/// The trusted timestamp and snapshot over a run.
proof fn no_rollback(cfg: Cfg, b: Seq<World>, i: int, j: int)
    requires behavior(cfg, b), 0 <= i <= j < b.len(), forall|k: int| 0 <= k < b.len() ==> holds(cfg, (#[trigger] b[k]).client),
    ensures
        role_kept(b, i, j, Top::Timestamp) && !timestamp_dropped(b, i, j) && timestamp_at(cfg, b[i].client) is Some
            ==> timestamp_at(cfg, b[j].client) is Some
                && not_older(timestamp_at(cfg, b[i].client)->Some_0, timestamp_at(cfg, b[j].client)->Some_0),
        role_kept(b, i, j, Top::Snapshot) && !snapshot_dropped(b, i, j) && snapshot_at(cfg, b[i].client) is Some
            ==> snapshot_at(cfg, b[j].client) is Some
                && not_older(snapshot_at(cfg, b[i].client)->Some_0, snapshot_at(cfg, b[j].client)->Some_0),
    decreases j - i,
{
    hide(holds);
    hide(behavior);
    hide(timestamp_at);
    hide(snapshot_at);
    if i < j {
        let k = j - 1;
        no_rollback(cfg, b, i, k);
        if role_kept(b, i, j, Top::Timestamp) || role_kept(b, i, j, Top::Snapshot) {
            assert(b[k].client.root is Some && b[j].client.root is Some);
            assert(holds(cfg, b[k].client) && holds(cfg, b[j].client));
            no_rollback_at(cfg, b, k);
        }
        if role_kept(b, i, j, Top::Timestamp) && !timestamp_dropped(b, i, j) {
            assert(role_kept(b, i, k, Top::Timestamp));
            assert(!timestamp_dropped(b, i, k));
            assert(same_role(b[k].client.root->Some_0.signed, b[j].client.root->Some_0.signed, Top::Timestamp));
            assert(!(b[k].client.timestamp is Some && b[k + 1].client.timestamp is None));
        }
        if role_kept(b, i, j, Top::Snapshot) && !snapshot_dropped(b, i, j) {
            assert(role_kept(b, i, k, Top::Snapshot));
            assert(!snapshot_dropped(b, i, k));
            assert(same_role(b[k].client.root->Some_0.signed, b[j].client.root->Some_0.signed, Top::Snapshot));
            assert(!(b[k].client.snapshot is Some && b[k + 1].client.snapshot is None));
        }
    }
}

/// What holds of a message handed out in state `s`.
pub open spec fn out_true(cfg: Cfg, o: (Msg, Client)) -> bool { holds(cfg, o.1) && target_true(cfg.env, o.0, o.1) && copy_true(cfg.env, o.0, o.1) }

proof fn handed_true(cfg: Cfg, s: Client, l: Label, s_: Client)
    requires holds(cfg, s), step(client_consts(cfg), s, l, s_),
    ensures forall|x: int| 0 <= x < handed(l, client_consts(cfg), s).len() ==> out_true(cfg, #[trigger] handed(l, client_consts(cfg), s)[x]),
{
    let e = cfg.env;
    let found = match l { Label::Deliver(name, i, bytes) => Some((name, i, bytes, None::<Name>)), Label::Save(name, i, _, file, bytes) => Some((name, i, bytes, Some(file))), _ => None };
    if let Some((name, i, bytes, file)) = found {
        let y = s.cycle->Some_0;
        assert(cycle_holds(cfg, s, y));
        assert(y.opened.contains((name, i)));
        let n = y.tree->Some_0;
        let at = search_first(e, n, name, set![], -1);
        assert(first_match(e, n, name, set![], at, i) && target_ok(e, i, bytes));
        assert(vouched(e, n, name, bytes, file));
        assert(target_found(e, s, name, bytes, file));
    }
    let sent = outputs(client_consts(cfg), l);
    assert forall|x: int| 0 <= x < handed(l, client_consts(cfg), s).len() implies out_true(cfg, #[trigger] handed(l, client_consts(cfg), s)[x]) by {
        assert(x == 0 && handed(l, client_consts(cfg), s)[x] == (sent[0], s));
        assert(target_true(e, sent[0], s));
        assert(copy_true(e, sent[0], s));
    }
}

/// Every action was allowed, by induction over the run.
proof fn run_accounted(cfg: Cfg, b: Seq<World>, k: int)
    requires behavior(cfg, b), 0 <= k < b.len(),
    ensures forall|x: int| 0 <= x < b[k].acts.len() ==> guard(client_consts(cfg), (#[trigger] b[k].acts[x]).1, b[k].acts[x].0),
    decreases k,
{
    hide(guard);
    if k > 0 {
        run_accounted(cfg, b, k - 1);
        assert(world_next(cfg, b[k - 1], b[k - 1 + 1]));
        if exists|x: Msg| #[trigger] publish_step(b[k - 1], x, b[k]) {} else {
            let l = choose|l: Label| #[trigger] client_step(cfg, b[k - 1], l, b[k]);
            assert forall|x: int| 0 <= x < b[k].acts.len() implies guard(client_consts(cfg), (#[trigger] b[k].acts[x]).1, b[k].acts[x].0) by {
                if x < b[k - 1].acts.len() { assert(b[k].acts[x] == b[k - 1].acts[x]); } else { assert(b[k].acts[x] == (l, b[k - 1].client)); }
            }
        }
    }
}

/// Each action was taken in the state that the one before it left.
pub open spec fn in_line(acts: Seq<(Label, Client)>) -> bool {
    forall|x: int, y: int| 0 <= x && y == x + 1 && y < acts.len() ==> (#[trigger] acts[y]).1 == effect((#[trigger] acts[x]).1, acts[x].0)
}

pub proof fn acts_in_line(cfg: Cfg, b: Seq<World>, k: int)
    requires behavior(cfg, b), 0 <= k < b.len(),
    ensures in_line(b[k].acts), b[k].acts.len() > 0 ==> b[k].client == effect(b[k].acts.last().1, b[k].acts.last().0),
    decreases k,
{
    hide(guard);
    hide(effect);
    if k > 0 {
        acts_in_line(cfg, b, k - 1);
        assert(world_next(cfg, b[k - 1], b[k - 1 + 1]));
        let (v, w) = (b[k - 1], b[k]);
        if exists|x: Msg| #[trigger] publish_step(v, x, w) {} else {
            let l = choose|l: Label| #[trigger] client_step(cfg, v, l, w);
            assert(w.client == effect(v.client, l));
            assert forall|x: int, y: int| 0 <= x && y == x + 1 && y < w.acts.len() implies (#[trigger] w.acts[y]).1 == effect((#[trigger] w.acts[x]).1, w.acts[x].0) by {
                assert(w.acts[x] == v.acts[x]);
                if y < v.acts.len() { assert(w.acts[y] == v.acts[y]); }
            }
        }
    }
}

proof fn all_accounted(cfg: Cfg, b: Seq<World>)
    requires behavior(cfg, b),
    ensures accounted(cfg, b),
{
    hide(guard);
    hide(explained);
    assert forall|k: int, x: int| 0 <= k < b.len() && 0 <= x < b[k].acts.len() implies
        guard(client_consts(cfg), (#[trigger] b[k].acts[x]).1, b[k].acts[x].0) && explained(cfg.env, b[k].acts[x].1, b[k].acts[x].0) by {
        run_accounted(cfg, b, k);
        guard_explains(cfg, b[k].acts[x].1, b[k].acts[x].0);
    }
}

proof fn guard_explains(cfg: Cfg, s: Client, l: Label)
    requires guard(client_consts(cfg), s, l),
    ensures explained(cfg.env, s, l),
{
    hide(vouchers);
    if let Label::Discard(w, bytes, why) = l { if !(why is Host) { reason_excludes(cfg.env, s, w, bytes, why); } }
}

/// A file with a fault is not one that the client would accept.
#[verifier::spinoff_prover]
proof fn reason_excludes(e: Env, s: Client, w: Want, bytes: Bytes, why: Reason)
    requires s.cycle is Some, asked(s.cycle->Some_0, w), faulty(e, s, w, bytes, why), !(why is Host),
    ensures !acceptable(e, s, w, bytes),
{
    hide(vouchers);
    if acceptable(e, s, w, bytes) {
        let y = s.cycle->Some_0;
        let h = head(e, y, w, bytes);
        if why is Entries {
            one_entry(h->Some_0.meta);
            if let Some(o) = trusted_before(e, s, w) { one_entry(o.meta); }
        }
        if let Some(o) = trusted_before(e, s, w) {
            if why is OlderEntry {
                let k = choose|k: Name| #[trigger] o.meta.contains_key(k) && h->Some_0.meta.contains_key(k)
                    && h->Some_0.meta[k].version < o.meta[k].version && (w is Timestamp ==> k == snapshot_json());
                assert(o.meta.contains_key(k));
            }
            if why is LostEntry {
                let k = choose|k: Name| #[trigger] o.meta.contains_key(k) && !h->Some_0.meta.contains_key(k);
                assert(o.meta.contains_key(k));
            }
        }
        assert(false);
    }
}

/// A listing of snapshot.json only has one entry.
proof fn one_entry(m: Map<Name, Meta>)
    ensures (forall|k: Name| #[trigger] m.contains_key(k) <==> k == snapshot_json()) ==> m.dom().len() == 1,
{
    if forall|k: Name| #[trigger] m.contains_key(k) <==> k == snapshot_json() {
        let d = m.dom();
        assert forall|k: Name| #[trigger] d.contains(k) <==> Set::<Name>::empty().insert(snapshot_json()).contains(k) by { assert(m.contains_key(k) <==> d.contains(k)); }
        assert(d =~= Set::<Name>::empty().insert(snapshot_json()));
    }
}

/// Everything that is said of single states and steps, by induction over the run.
proof fn run_holds(cfg: Cfg, b: Seq<World>, k: int)
    requires behavior(cfg, b), 0 <= k < b.len(),
    ensures holds(cfg, b[k].client), forall|x: int| 0 <= x < b[k].out.len() ==> out_true(cfg, #[trigger] b[k].out[x]),
    decreases k,
{
    if k == 0 {
        if let Some(r) = cfg.stored.root {
            let c = seq![r];
            assert(linked(cfg.env, c) && c.last() == r && c[0] == r);
        }
    } else {
        run_holds(cfg, b, k - 1);
        assert(world_next(cfg, b[k - 1], b[k - 1 + 1]));
        if exists|x: Msg| #[trigger] publish_step(b[k - 1], x, b[k]) {} else {
            let l = choose|l: Label| #[trigger] client_step(cfg, b[k - 1], l, b[k]);
            holds_step(cfg, b[k - 1].client, l, b[k].client);
            handed_true(cfg, b[k - 1].client, l, b[k].client);
            let new = handed(l, client_consts(cfg), b[k - 1].client);
            assert forall|x: int| 0 <= x < b[k].out.len() implies out_true(cfg, #[trigger] b[k].out[x]) by {
                if x < b[k - 1].out.len() { assert(b[k].out[x] == b[k - 1].out[x]); } else { assert(b[k].out[x] == new[x - b[k - 1].out.len()]); }
            }
        }
    }
}

/// What one step does, to the client and as seen by the statements about steps.
proof fn step_true(cfg: Cfg, w: World, w_: World)
    requires holds(cfg, w.client), world_next(cfg, w, w_),
    ensures
        root_step(cfg, w.client.root, w_.client.root),
        root_version(w.client) <= root_version(w_.client),
        w.client.clock matches Some(t) ==> (w_.client.clock matches Some(u) && t <= u),
        w.client.timestamp is Some && w_.client.timestamp is None || w.client.snapshot is Some && w_.client.snapshot is None
            ==> rotation(w.client),
        base_kept(w.client, w_.client),
        forall|o: (TName, Info)| #[trigger] newly_opened(w, w_, o) ==>
            (w.client.cycle matches Some(y) && (y.plan.enforce ==> (w.client.now matches Some(t) && all_fresh(y, t)))),
{
    if exists|x: Msg| #[trigger] publish_step(w, x, w_) {} else {
        let l = choose|l: Label| #[trigger] client_step(cfg, w, l, w_);
        holds_step(cfg, w.client, l, w_.client);
        root_true(cfg, w.client, w_.client);
        files_true(cfg, w.client, l, w_.client);
        assert forall|o: (TName, Info)| #[trigger] newly_opened(w, w_, o) implies
            (w.client.cycle matches Some(y) && (y.plan.enforce ==> (w.client.now matches Some(t) && all_fresh(y, t)))) by { opened_true(cfg, w, l, w_, o); }
    }
}

/// A root step never goes back.
proof fn root_true(cfg: Cfg, s: Client, s_: Client)
    requires root_step(cfg, s.root, s_.root),
    ensures root_version(s) <= root_version(s_),
{
}

/// The clock never goes back, and the stored files go only when the keys were rotated.
proof fn files_true(cfg: Cfg, s: Client, l: Label, s_: Client)
    requires step(client_consts(cfg), s, l, s_),
    ensures
        s.clock matches Some(t) ==> (s_.clock matches Some(u) && t <= u),
        s.timestamp is Some && s_.timestamp is None || s.snapshot is Some && s_.snapshot is None ==> rotation(s),
        base_kept(s, s_),
{
    hide(succeeds); hide(signed_for); hide(as_listed); hide(no_older); hide(faulty); hide(no_root); hide(shipped_ok); hide(whole); hide(grown); hide(lookup); hide(repeats);
}

proof fn opened_true(cfg: Cfg, w: World, l: Label, w_: World, o: (TName, Info))
    requires client_step(cfg, w, l, w_), newly_opened(w, w_, o),
    ensures w.client.cycle matches Some(y) && (y.plan.enforce ==> (w.client.now matches Some(t) && all_fresh(y, t))),
{
    hide(succeeds); hide(signed_for); hide(as_listed); hide(no_older); hide(faulty); hide(no_root); hide(shipped_ok); hide(whole); hide(grown); hide(lookup); hide(repeats);
}

proof fn monotone(cfg: Cfg, b: Seq<World>, i: int, j: int)
    requires behavior(cfg, b), 0 <= i <= j < b.len(), forall|k: int| 0 <= k < b.len() ==> holds(cfg, (#[trigger] b[k]).client),
    ensures
        root_version(b[i].client) <= root_version(b[j].client),
        b[i].client.clock matches Some(t) ==> (b[j].client.clock matches Some(u) && t <= u),
    decreases j - i,
{
    if i < j {
        monotone(cfg, b, i, j - 1);
        assert(world_next(cfg, b[j - 1], b[j - 1 + 1]));
        step_true(cfg, b[j - 1], b[j]);
    }
}

proof fn still_read(cfg: Cfg, w: World, w_: World, t: Time)
    requires was_read(cfg, w, t), w.acts.is_prefix_of(w_.acts),
    ensures was_read(cfg, w_, t),
{
    if cfg.stored.clock != Some(t) {
        let x = choose|x: int| 0 <= x < w.acts.len() && (#[trigger] w.acts[x]).0 == Label::Clock(t);
        assert(w_.acts[x] == w.acts[x]);
    }
}

proof fn clock_read_step(cfg: Cfg, w: World, w_: World)
    requires clock_read(cfg, w), world_next(cfg, w, w_),
    ensures clock_read(cfg, w_),
{
    if exists|x: Msg| #[trigger] publish_step(w, x, w_) {
        assert(w_.acts == w.acts && w_.client == w.client);
        assert(w.acts.is_prefix_of(w_.acts)) by { assert(w.acts =~= w_.acts.subrange(0, w.acts.len() as int)); }
        if let Some(t) = w.client.clock { still_read(cfg, w, w_, t); }
        if let Some(y) = w.client.cycle { still_read(cfg, w, w_, y.start); }
    } else {
        let l = choose|l: Label| #[trigger] client_step(cfg, w, l, w_);
        let n = w.acts.len() as int;
        assert(w_.acts[n] == (l, w.client));
        assert(w.acts.is_prefix_of(w_.acts)) by { assert(w.acts =~= w_.acts.subrange(0, n)); }
        if let Some(t) = w.client.clock { still_read(cfg, w, w_, t); }
        if let Some(y) = w.client.cycle { still_read(cfg, w, w_, y.start); }
        if let Label::Clock(t) = l { assert(was_read(cfg, w_, t)); assert(own_reading(w_, t)); }
        else if let Some(t) = w_.client.now {
            let x = choose|x: int| 0 <= x < n && (#[trigger] w.acts[x]).0 == Label::Clock(t)
                && forall|z: int| x < z < n ==> !((#[trigger] w.acts[z]).0 is Begin || w.acts[z].0 is Open || w.acts[z].0 is Clock);
            assert(w_.acts[x] == w.acts[x]);
            assert forall|z: int| x < z < w_.acts.len() implies !((#[trigger] w_.acts[z]).0 is Begin || w_.acts[z].0 is Open || w_.acts[z].0 is Clock) by {
                if z < n { assert(w_.acts[z] == w.acts[z]); }
            }
        }
        if let Label::Begin(..) = l {
            let t = w.client.now->Some_0;
            let x = choose|x: int| 0 <= x < n && (#[trigger] w.acts[x]).0 == Label::Clock(t)
                && forall|z: int| x < z < n ==> !((#[trigger] w.acts[z]).0 is Begin || w.acts[z].0 is Open || w.acts[z].0 is Clock);
            assert(w_.acts[x] == w.acts[x]);
            assert(was_read(cfg, w_, t));
        }
    }
}

/// Same roots, same settings: what was heard of the next root holds of both.
pub open spec fn same_quest(y: Cycle, z: Cycle) -> bool { y.chain == z.chain && y.plan == z.plan && y.start == z.start }

/// One action, seen from the client: a cycle that has its last root had it before, or has just been told that there is no newer one.
proof fn newest_step(cfg: Cfg, s: Client, l: Label)
    requires holds(cfg, s), guard(client_consts(cfg), s, l), effect(s, l).cycle matches Some(z) && (z.newest || z.fixed),
    ensures
        ({
            let z = effect(s, l).cycle->Some_0;
            no_newer((l, s), z) || (s.cycle matches Some(y) && (y.newest || y.fixed) && same_quest(y, z))
        }),
{
    hide(succeeds);
    hide(faulty);
    hide(cycle_listed);
    hide(cycle_fresh);
    hide(older_chain);
    hide(root_known);
    hide(linked);
    hide(address);
    hide(signed_for); hide(signed_for_delegation); hide(as_listed); hide(no_older); hide(only_snapshot); hide(delegates);
    hide(search); hide(grown); hide(whole); hide(lists); hide(reached); hide(all_fresh); hide(not_found);
    let y = s.cycle->Some_0;
    assert(s.cycle is Some && cycle_holds(cfg, s, y));
    let z = effect(s, l).cycle->Some_0;
    assert(same_quest(y, z));
    if l is NoFile { assert(y.newest || y.fixed || no_newer((l, s), z)); } else { assert(y.newest || y.fixed); }
}

/// The answer that there is no newer root stays on record as long as the cycle goes by it.
proof fn none_newer_step(cfg: Cfg, w: World, w_: World)
    requires
        holds(cfg, w.client), world_next(cfg, w, w_),
        w.client.cycle matches Some(y) ==> (y.newest || y.fixed ==> none_newer(w, y)),
    ensures w_.client.cycle matches Some(y) ==> (y.newest || y.fixed ==> none_newer(w_, y)),
{
    hide(guard);
    hide(effect);
    hide(cycle_holds);
    if exists|x: Msg| #[trigger] publish_step(w, x, w_) {
        assert(w_.acts == w.acts && w_.client == w.client);
        if let Some(y) = w.client.cycle { if y.newest || y.fixed {
            let x = choose|x: int| 0 <= x < w.acts.len() && no_newer(#[trigger] w.acts[x], y);
            assert(no_newer(w_.acts[x], y));
        } }
    } else {
        let l = choose|l: Label| #[trigger] client_step(cfg, w, l, w_);
        let n = w.acts.len() as int;
        assert(w_.acts[n] == (l, w.client));
        if let Some(z) = w_.client.cycle { if z.newest || z.fixed {
            newest_step(cfg, w.client, l);
            if !no_newer((l, w.client), z) {
                let y = w.client.cycle->Some_0;
                let x = choose|x: int| 0 <= x < w.acts.len() && no_newer(#[trigger] w.acts[x], y);
                assert(w_.acts[x] == w.acts[x]);
                assert(no_newer(w_.acts[x], z));
            }
        } }
    }
}

proof fn run_none_newer(cfg: Cfg, b: Seq<World>, k: int)
    requires behavior(cfg, b), 0 <= k < b.len(), forall|k: int| 0 <= k < b.len() ==> holds(cfg, (#[trigger] b[k]).client),
    ensures b[k].client.cycle matches Some(y) ==> (y.newest || y.fixed ==> none_newer(b[k], y)),
    decreases k,
{
    hide(world_next);
    if k > 0 {
        run_none_newer(cfg, b, k - 1);
        assert(world_next(cfg, b[k - 1], b[k - 1 + 1]));
        none_newer_step(cfg, b[k - 1], b[k]);
    }
}

proof fn run_clock_read(cfg: Cfg, b: Seq<World>, k: int)
    requires behavior(cfg, b), 0 <= k < b.len(),
    ensures clock_read(cfg, b[k]),
    decreases k,
{
    hide(world_next);
    if k > 0 {
        run_clock_read(cfg, b, k - 1);
        assert(world_next(cfg, b[k - 1], b[k - 1 + 1]));
        clock_read_step(cfg, b[k - 1], b[k]);
    }
}

/// T1 to T6 hold of every run.
pub proof fn theorem_safe(cfg: Cfg, b: Seq<World>)
    requires behavior(cfg, b),
    ensures safe(cfg, b),
{
    assert forall|k: int| 0 <= k < b.len() implies holds(cfg, (#[trigger] b[k]).client) by { run_holds(cfg, b, k); }
    assert forall|k: int, x: int| 0 <= k < b.len() && 0 <= x < b[k].out.len() implies out_true(cfg, #[trigger] b[k].out[x]) by { run_holds(cfg, b, k); }
    assert forall|k: int| 0 <= k < b.len() implies ((#[trigger] b[k]).client.cycle matches Some(y) ==> cycle_holds(cfg, b[k].client, y)) by {}
    assert forall|k: int| 0 <= k < b.len() - 1 implies {
        &&& root_step(cfg, (#[trigger] b[k]).client.root, b[k + 1].client.root)
        &&& (b[k].client.timestamp is Some && b[k + 1].client.timestamp is None
                || b[k].client.snapshot is Some && b[k + 1].client.snapshot is None ==> rotation(b[k].client))
        &&& base_kept(b[k].client, b[k + 1].client)
    } by { step_true(cfg, b[k], b[k + 1]); }
    all_accounted(cfg, b);
    assert(t1(cfg, b)) by {
        assert forall|k: int| 0 <= k < b.len() implies ((#[trigger] b[k]).client.cycle matches Some(y) ==> (y.newest || y.fixed ==> none_newer(b[k], y))) by {
            run_none_newer(cfg, b, k);
        }
    }
    assert(t2(cfg, b)) by {
        assert forall|i: int, j: int| 0 <= i <= j < b.len() implies root_version((#[trigger] b[i]).client) <= root_version((#[trigger] b[j]).client) by {
            monotone(cfg, b, i, j);
        }
        assert forall|i: int, j: int| 0 <= i <= j < b.len() && role_kept(b, i, j, Top::Timestamp) && !timestamp_dropped(b, i, j)
            && timestamp_at(cfg, (#[trigger] b[i]).client) is Some implies timestamp_at(cfg, (#[trigger] b[j]).client) is Some
                && not_older(timestamp_at(cfg, b[i].client)->Some_0, timestamp_at(cfg, b[j].client)->Some_0) by { no_rollback(cfg, b, i, j); }
        assert forall|i: int, j: int| 0 <= i <= j < b.len() && role_kept(b, i, j, Top::Snapshot) && !snapshot_dropped(b, i, j)
            && snapshot_at(cfg, (#[trigger] b[i]).client) is Some implies snapshot_at(cfg, (#[trigger] b[j]).client) is Some
                && not_older(snapshot_at(cfg, b[i].client)->Some_0, snapshot_at(cfg, b[j].client)->Some_0) by { no_rollback(cfg, b, i, j); }
    }
    assert(t3(cfg, b)) by {
        assert forall|i: int, j: int| 0 <= i <= j < b.len() implies ((#[trigger] b[i]).client.clock matches Some(t) ==>
            ((#[trigger] b[j]).client.clock matches Some(u) && t <= u)) by { monotone(cfg, b, i, j); }
        assert forall|k: int| 0 <= k < b.len() implies clock_read(cfg, #[trigger] b[k]) by { run_clock_read(cfg, b, k); }
        assert forall|k: int, o: (TName, Info)| 0 <= k < b.len() - 1 && #[trigger] newly_opened(b[k], b[k + 1], o) implies
            (b[k].client.cycle matches Some(y) && (y.plan.enforce ==> (b[k].client.now matches Some(t) && own_reading(b[k], t) && all_fresh(y, t)))) by {
            assert(world_next(cfg, b[k], b[k + 1]));
            step_true(cfg, b[k], b[k + 1]);
            run_clock_read(cfg, b, k);
        }
    }
    assert(t4(cfg, b));
    assert(t5(cfg, b));
    assert(t6(cfg, b)) by {
        assert forall|k: int, x: int| 0 <= k < b.len() && 0 <= x < b[k].out.len() implies
            ((#[trigger] b[k].out[x]).1.cycle matches Some(y) ==> y.chain.len() > 0 && root_known(cfg, y.chain[0].doc)
                && linked(cfg.env, docs(y.chain)) && cycle_listed(cfg.env, y) && cycle_fresh(y) && (y.plan.enforce || cfg.lax) && older_chain(cfg.env, y)) by {
            assert(out_true(cfg, b[k].out[x]));
        }
    }
}

} // verus!
