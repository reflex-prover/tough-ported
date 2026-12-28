//! What each definition of this directory that the claim uses means, said a second time. If one of them changes, a lemma here
//! fails, so a view cannot be changed along with the code unseen. The specification's own definitions are not repeated.
use vstd::prelude::*;
use crate::protocol::ghost_log_core::{last_boundary, log_grows, replay_from, fully_closed, Entry};
use crate::protocol::Tuf as spec;
use crate::protocol::Tuf::*;
use crate::protocol::Tuf::client::*;
use crate::protocol::Tuf::dist::*;
use crate::protocol::Tuf::search::{fresh_tree, hangs, hangs_as, lists, lookup, Accepted, Found, Node};
use super::cache;
use super::contracts::{about_clock, about_file, about_machine};
use super::client::*;
use super::coupling::{self, acts_of, after, gave, took, Io};
use super::delegations::{self, role_file};
use super::error::Error;
use super::exec_bridge::*;
use super::given::*;
use super::host::{self, Host};
use super::io::{DigestAdapter, TransportStream};
use super::load::{self, ExpirationEnforcement, Limits};
use super::map::{entries_map, Same, VecMap};
use super::repository::{Repository, RepositoryLoader, TargetStream};
use super::schema::{self, kids, tree, DelegatedRole, Delegations, Hashes, Key, Metafile, PathHashPrefix, PathPattern, PathSet, RoleKeys, RoleType, Root, Signature, Snapshot, Target, TargetName, Targets, TimestampRole};

verus! {

// ---- documents ----

// The view of each document, field by field. Each pattern below names every field, without `..`: a field that is added to a document must be
// named here, and then said to be in its view, or this file is no longer accepted. So nothing that a file says can be kept beside the view,
// where neither the signatures nor the specification would see it.

pub open spec fn key_view(k: Key) -> spec::Key {
    let Key { text, form } = k;
    spec::Key { text: text@, form: form@ }
}

pub open spec fn role_keys_view(k: RoleKeys) -> spec::RoleKeys {
    let RoleKeys { keyids, threshold } = k;
    spec::RoleKeys { keyids: Seq::new(keyids@.len(), |i: int| keyids@[i]@), threshold: threshold@ as nat }
}

pub open spec fn root_view(r: Root) -> spec::Root {
    let Root { consistent_snapshot, version, expires, keys, roles, rest } = r;
    spec::Root { version: version@ as nat, expires: expires as int, consistent: consistent_snapshot, keys: keys@, roles: roles@, rest: rest@ }
}

pub open spec fn top_view(r: RoleType) -> Top {
    match r {
        RoleType::Root => Top::Root,
        RoleType::Snapshot => Top::Snapshot,
        RoleType::Targets => Top::Targets,
        RoleType::Timestamp => Top::Timestamp,
        RoleType::DelegatedTargets => Top::Delegated,
    }
}

pub proof fn roots_fixed(r: Root, k: RoleKeys, key: Key, t: RoleType)
    ensures r@ == root_view(r), k@ == role_keys_view(k), key@ == key_view(key), t@ == top_view(t),
{
    assert(k@.keyids =~= role_keys_view(k).keyids);
}

pub open spec fn hashes_view(h: Hashes) -> Hash {
    let Hashes { sha256 } = h;
    sha256@
}

pub open spec fn meta_view(m: Metafile) -> Meta {
    let Metafile { length, hashes, version, rest } = m;
    Meta {
        version: version@ as nat, length: if length is Some { Some(length->Some_0 as nat) } else { None },
        sha256: if hashes is Some { Some(hashes_view(hashes->Some_0)) } else { None }, rest: rest@,
    }
}

pub open spec fn snapshot_view(s: Snapshot) -> Listing {
    let Snapshot { version, expires, meta, rest } = s;
    Listing { version: version@ as nat, expires: expires as int, meta: meta@, rest: rest@ }
}

pub open spec fn timestamp_view(t: TimestampRole) -> Listing {
    let TimestampRole { version, expires, meta, rest } = t;
    Listing { version: version@ as nat, expires: expires as int, meta: meta@, rest: rest@ }
}

pub proof fn listings_fixed(m: Metafile, s: Snapshot, t: TimestampRole)
    ensures m@ == meta_view(m), s@ == snapshot_view(s), t@ == timestamp_view(t),
{
}

/// `resolved` is kept only if it differs from `raw`.
pub open spec fn name_view(n: TargetName) -> TName {
    let TargetName { raw, resolved } = n;
    TName { raw: raw@, resolved: if resolved is Some { resolved->Some_0@ } else { raw@ } }
}

pub open spec fn target_view(i: Target) -> Info {
    let Target { length, hashes, rest } = i;
    Info { length: length as nat, sha256: hashes_view(hashes), rest: rest@ }
}

pub open spec fn paths_view(p: PathSet) -> Paths {
    match p {
        PathSet::Paths(v) => Paths::Patterns(Seq::new(v@.len(), |i: int| { let PathPattern { value } = v@[i]; value@ })),
        PathSet::PathHashPrefixes(v) => Paths::HashPrefixes(Seq::new(v@.len(), |i: int| { let PathHashPrefix(value) = v@[i]; value@ })),
    }
}

/// `targets` is not part of the document: the file of the role is there, once it is loaded (`tree_fixed`).
pub open spec fn delegated_view(r: DelegatedRole) -> Delegated {
    let DelegatedRole { name, keyids, threshold, paths, terminating, targets: _ } = r;
    Delegated {
        name: name@, keys: spec::RoleKeys { keyids: Seq::new(keyids@.len(), |i: int| keyids@[i]@), threshold: threshold@ as nat }, paths: paths@, terminating,
    }
}

pub open spec fn delegations_view(d: Delegations) -> spec::Delegations {
    let Delegations { keys, roles } = d;
    spec::Delegations { keys: keys@, roles: Seq::new(roles@.len(), |i: int| roles@[i]@) }
}

pub open spec fn targets_view(t: Targets) -> spec::Targets {
    let Targets { version, expires, targets, delegations, rest } = t;
    spec::Targets {
        version: version@ as nat, expires: expires as int, targets: targets@, delegations: if delegations is Some { Some(delegations->Some_0@) } else { None }, rest: rest@,
    }
}

pub proof fn targets_fixed(t: Targets, d: Delegations, r: DelegatedRole, n: TargetName, i: Target, p: PathSet)
    ensures t@ == targets_view(t), d@ == delegations_view(d), r@ == delegated_view(r), n@ == name_view(n), i@ == target_view(i), p@ == paths_view(p),
{
    assert(d@.roles =~= delegations_view(d).roles);
    assert(r@.keys.keyids =~= delegated_view(r).keys.keyids);
    match p {
        PathSet::Paths(_) => { assert(p@->Patterns_0 =~= paths_view(p)->Patterns_0); }
        PathSet::PathHashPrefixes(_) => { assert(p@->HashPrefixes_0 =~= paths_view(p)->HashPrefixes_0); }
    }
}

pub open spec fn signature_view(s: Signature) -> Sig {
    let Signature { keyid, sig } = s;
    Sig { keyid: keyid@, sig: sig@ }
}

pub open spec fn signed_view<T: View>(d: schema::Signed<T>) -> spec::Signed<T::V> {
    let schema::Signed { signed, signatures } = d;
    spec::Signed { signed: signed@, sigs: Seq::new(signatures@.len(), |i: int| signatures@[i]@) }
}

pub proof fn signed_fixed<T: View>(d: schema::Signed<T>, s: Signature)
    ensures d@ == signed_view(d), s@ == signature_view(s),
{
    assert(d@.sigs =~= signed_view(d).sigs);
}

/// A table holds its entries and nothing else.
proof fn table_fixed<K: Same, V: View>(t: VecMap<K, V>)
    ensures t@ == entries_map({ let VecMap { entries } = t; entries@ }),
{
    t.view_is();
}

pub proof fn entries_fixed<K: View, V: View>(l: Seq<(K, V)>, x: (K, V))
    ensures entries_map(Seq::<(K, V)>::empty()) == Map::<K::V, V::V>::empty(), entries_map(l.push(x)) == entries_map(l).insert(x.0@, x.1@),
{
    assert(l.push(x).drop_last() =~= l);
}

/// The tree is the loaded documents, each where its delegation stands.
pub proof fn tree_fixed(t: schema::Signed<Targets>, i: int)
    ensures
        tree(t).doc == t@, t.signed.delegations is None ==> tree(t).kids.len() == 0,
        t.signed.delegations matches Some(d) ==> tree(t).kids.len() == d.roles@.len()
            && (0 <= i < d.roles@.len() ==> tree(t).kids[i] == if d.roles@[i].targets is Some { Some(tree(d.roles@[i].targets->Some_0)) } else { None::<Node> }),
{
    schema::node_shape(t.signed, tree(t));
}

// ---- the datastore and the log ----

/// Which file holds which part of the trusted state.
pub proof fn datastore_fixed(e: Env, d: Map<Name, Bytes>, s: Client)
    ensures
        host::on_disk(e, d, s) == ({
            &&& s.root == if d.contains_key("root.json"@) { root_of(e, d["root.json"@]) } else { None }
            &&& s.timestamp == if d.contains_key("timestamp.json"@) { (e.timestamp_in)(d["timestamp.json"@]) } else { None }
            &&& s.snapshot == if d.contains_key("snapshot.json"@) { (e.snapshot_in)(d["snapshot.json"@]) } else { None }
            &&& s.clock == if d.contains_key("latest_known_time.json"@) { (e.time_in)(d["latest_known_time.json"@]) } else { None }
        }),
        host::on_disk(e, d, host::stored(e, d)), host::stored(e, d).cycle is None, host::stored(e, d).now is None,
{
}

pub proof fn log_fixed<H: Host>(io: Io<H>, old: Io<H>, x: Entry<P>, l: Log, start: Client)
    ensures
        io.s() == replay_from::<P>(io.journal.log@.start(), io.log()), io.log() == io.journal.log@@, io.c() == io.journal.log@.consts(), io.env() == io.host.env(),
        io.acts() == acts_of(io.journal.log@.start(), io.log()),
        io.at(None) ==> fully_closed::<P>(io.log()) && io.journal.input@@ == took(io.log()) && io.journal.output@@ == gave(io.log())
            && io.host.heard() == io.journal.before@ + io.journal.input@@
            && host::on_disk(io.env(), io.host.disk(), io.s()) && io.c().env == io.env() && !io.c().server
            && io.s() == (if io.acts().len() == 0 { io.journal.log@.start() } else { effect(io.acts().last().1, io.acts().last().0) })
            && io.host.requests() == io.journal.asked@ + asks_in(io.acts()) && io.host.written() == io.journal.put@ + puts_in(io.acts()) && io.journal.log@.start().cycle is None,
        io.follows(old) == (log_grows::<P>(old.log(), io.log()) && io.env() == old.env() && io.c() == old.c()
            && io.journal.log@.start() == old.journal.log@.start() && io.journal.before == old.journal.before && io.journal.asked == old.journal.asked && io.journal.put == old.journal.put
            && old.host.heard().is_prefix_of(io.host.heard()) && old.acts().is_prefix_of(io.acts())),
        took(Seq::<Entry<P>>::empty()) == Seq::<Msg>::empty(), gave(Seq::<Entry<P>>::empty()) == Seq::<Msg>::empty(),
        acts_of(start, Seq::<Entry<P>>::empty()) == Seq::<(Label, Client)>::empty(),
        took(l.push(x)) == (if x is Recv { took(l).push(x->Recv_1) } else { took(l) }),
        gave(l.push(x)) == (if x is Send { gave(l).push(x->Send_1) } else { gave(l) }),
        acts_of(start, l.push(x)) == (if x is Close { acts_of(start, l).push((x->Close_0, replay_from::<P>(start, l.push(x).take(last_boundary::<P>(l))))) } else { acts_of(start, l) }),
{
    reveal(Io::at);
    reveal(Io::follows);
    assert(l.push(x).drop_last() =~= l);
}

// ---- the repository ----

/// What a `Repository` holds: the files and the documents that the current cycle verified. The pattern names every field.
pub proof fn repository_fixed<H: Host>(r: Repository<H>, e: Env, s: Client, i: int, name: Name, t: Time)
    requires r.inv(e, s),
    ensures
        s.cycle matches Some(y) && {
            let Repository {
                consistent_snapshot, earliest_expiration, earliest_expiration_role, root, snapshot, timestamp, targets, limits, metadata_base_url, targets_base_url,
                expiration_enforcement, trusted_root_bytes, updated_root_bytes, timestamp_bytes, snapshot_bytes, targets_bytes, delegated_metadata_bytes,
            } = r;
            &&& y.root() == root.signed@ && y.chain.last().doc == root@ && consistent_snapshot == y.root().consistent
            &&& y.chain.len() == updated_root_bytes@.len() + 1 && y.chain[0].bytes == trusted_root_bytes@
            &&& (0 <= i < updated_root_bytes@.len() ==> y.chain[i + 1].bytes == updated_root_bytes@[i].1@
                    && y.chain[i + 1].doc.signed.version == updated_root_bytes@[i].0)
            &&& y.timestamp matches Some(f) && f.bytes == timestamp_bytes@ && f.doc == timestamp@
            &&& y.snapshot matches Some(g) && g.bytes == snapshot_bytes@ && g.doc == snapshot@
            &&& y.targets matches Some(h) && h.bytes == targets_bytes@ && h.doc == targets@
            &&& y.tree == Some(tree(targets)) && y.waiting is None
            &&& y.plan == plan_view(expiration_enforcement, limits, metadata_base_url@, targets_base_url@)
            // For each role in the tree the file that came for it: the one whose targets the tree has, if more than one came.
            &&& (delegated_metadata_bytes@.contains_key(name) ==> hangs_as(tree(targets), y.accepted, name, delegated_metadata_bytes@[name]))
            &&& (y.tree->Some_0.kids.len() >= 0 && hangs(tree(targets), name) ==> delegated_metadata_bytes@.contains_key(name))
            &&& (t < earliest_expiration <==> all_fresh(y, t))
            // Whose date that is.
            &&& H::slashed(metadata_base_url) && H::slashed(targets_base_url)
            &&& {
                let (at, role) = (earliest_expiration as int, earliest_expiration_role);
                let (d0, d1, d2, d3) = (y.root().expires, timestamp@.signed.expires, snapshot@.signed.expires, targets@.signed.expires);
                &&& role is Root ==> at == d0
                &&& role is Timestamp ==> at == d1
                &&& role is Snapshot ==> at == d2
                &&& role is Targets ==> at == d3
                &&& role is DelegatedTargets ==> exists|i: int| 0 <= i < tree(targets).kids.len() && #[trigger] tree(targets).kids[i] is Some && !fresh_tree(tree(targets).kids[i]->Some_0, at)
            }
        },
{
    if hangs(tree(r.targets), name) { let a = delegations::hung(tree(r.targets), s.cycle->Some_0.accepted, name); }
}

pub proof fn stream_fixed<H: Host>(st: TargetStream<H>, s: Client, a: Acts)
    ensures
        st.of(s, a) ==> {
            let TargetStream { stream: held, name, info } = st;
            let TransportStream { stream, size, max_size, digest } = held;
            &&& s.cycle is Some && s.cycle->Some_0.opened.contains((name@, info@)) && max_size == info@.length && size == stream@.len() && size <= max_size
            // The digest goes on with the parts, and is held against the listed hash.
            &&& digest is Some && {
                let DigestAdapter { hash, digest: so_far } = digest->Some_0;
                hash@ == info@.sha256 && so_far@ == stream@
            }
            // What it gives answers a request that the client made for this very target since it last started over.
            &&& H::under_way(stream) && {
                let n = H::request_of(stream);
                0 <= n < a.len() && a[n].0 is Ask && a[n].0->Ask_0 == Want::Target(name@, info@) && forall|i: int| n < i < a.len() ==> !((#[trigger] a[i]).0 is Restart)
            }
        },
        progress(Some(st)) == Some((st.name@, st.info@, st.stream.stream@)), progress::<H>(None) is None,
{
}

// ---- the caller ----

pub proof fn session_fixed<H: Host>(s: Session<H>, k: int)
    ensures
        ({
            let Session { io, repo, streams } = s;
            &&& s.given().out == gave(io.log()) && s.given().acts == io.acts() && s.given().streams.len() == streams@.len()
            &&& s.given().loaded == if repo is Some { io.s().cycle } else { None }
            &&& 0 <= k < streams@.len() ==> s.given().streams[k] == progress(streams@[k])
        }),
        s.inv() ==> s.io.at(None) && (s.repo is Some ==> s.repo->Some_0.inv(s.io.env(), s.io.s())),
        s.inv() && 0 <= k < s.streams@.len() && s.streams@[k] is Some ==> s.streams@[k]->Some_0.of(s.io.s(), s.io.acts()),
        nothing().out.len() == 0, nothing().acts.len() == 0, nothing().streams.len() == 0, nothing().loaded is None,
{
}

/// The target a string names.
pub open spec fn target_of(e: Env, raw: Name) -> TName { TName { raw, resolved: resolve(e, raw)->Some_0 } }

/// `b` begins with `a`.
pub open spec fn longer<A>(a: Seq<A>, b: Seq<A>) -> bool { a.len() <= b.len() && b.take(a.len() as int) == a }

proof fn longer_is<A>(a: Seq<A>, b: Seq<A>)
    ensures longer(a, b) == a.is_prefix_of(b),
{
    assert(b.take(a.len() as int) =~= b.subrange(0, a.len() as int)) by { if a.len() <= b.len() {} }
}

// What the client may do in a call, written out.

/// Actions of an update cycle.
pub open spec fn of_cycle(l: Label) -> bool {
    match l {
        Label::Ask(w, _) | Label::NoFile(w, _, _) | Label::Cut(w, _) | Label::Discard(w, _, _) => w is Root || w is Timestamp || w is Snapshot || w is Targets || w is Role,
        Label::Publish(_) | Label::Clock(_) | Label::Unused(..) | Label::Restart | Label::Begin(..) | Label::NoRoot(..) | Label::Stale(_) | Label::Open(..)
            | Label::NotFound(_) | Label::Missing(_) | Label::Deliver(..) | Label::Save(..) | Label::OlderRoot(..) | Label::Copied(..) | Label::Torn(..) => false,
        _ => true,
    }
}

/// Actions about this target.
pub open spec fn about(name: TName, l: Label) -> bool {
    match l {
        Label::Ask(w, _) | Label::NoFile(w, _, _) | Label::Cut(w, _) | Label::Discard(w, _, _) => w is Target && w->Target_0 == name,
        Label::Clock(_) | Label::Unused(..) | Label::Stale(_) => true,
        Label::Open(n, _) | Label::NotFound(n) | Label::Missing(n) => n == name,
        Label::Save(n, _, _, _, _) => n == name,
        _ => false,
    }
}

/// The reading of the clock belongs to every call but a load.
pub open spec fn clock(l: Label) -> bool { l is Clock || l is Unused || l is Stale }

/// Actions of a call that copies. A target that it is about is one that was asked for.
pub open spec fn copying(x: Asked, l: Label) -> bool {
    clock(l) || x.roots && (l is OlderRoot || about_root(l)) || l is Copied && of_copy(x, l->Copied_0, l->Copied_1) || l is Torn && of_copy(x, l->Torn_0, l->Torn_1) || {
        let name = match l {
            Label::Ask(w, _) | Label::NoFile(w, _, _) | Label::Cut(w, _) | Label::Discard(w, _, _) => if w is Target { w->Target_0 } else { arbitrary() },
            Label::Open(n, _) | Label::NotFound(n) | Label::Missing(n) => n,
            Label::Save(n, _, _, _, _) => n,
            _ => arbitrary(),
        };
        about(name, l) && to_copy(x, name)
    }
}

pub open spec fn of_copy(x: Asked, k: Kind, dir: Place) -> bool { dir == x.metadata && (k is Root ==> x.roots) }

/// The caller wants this target copied: without a list, one that some role of the loaded repository lists; with one, what a name of it stands for.
pub open spec fn to_copy(x: Asked, n: TName) -> bool {
    &&& x.targets is Some
    &&& x.subset is None ==> x.tree is Some && lists(x.tree->Some_0, n)
    &&& x.subset is Some ==> x.subset->Some_0.contains(n.raw) && resolve(x.env, n.raw) is Some && n.resolved == resolve(x.env, n.raw)->Some_0
}

pub proof fn parts_fixed(l: Label, name: TName, a: Acts, b: Acts, p: Part, x: Asked)
    ensures
        belongs(Part::Load, l) == of_cycle(l), belongs(Part::Target(name), l) == about(name, l), belongs(Part::Cache(x), l) == copying(x, l),
        went(a, b, p) == (longer(a, b) && forall|i: int| a.len() <= i < b.len() ==> belongs(p, (#[trigger] b[i]).0)),
{
    longer_is(a, b);
}

/// The settings of a load: the application's, and there are no others.
pub open spec fn plan_view(ee: ExpirationEnforcement, limits: Limits, metadata: Place, targets: Place) -> Plan {
    let Limits { max_root_size, max_targets_size, max_timestamp_size, max_snapshot_size, max_root_updates } = limits;
    Plan {
        enforce: match ee { ExpirationEnforcement::Safe => true, ExpirationEnforcement::Unsafe => false }, metadata, targets,
        max_root: max_root_size as nat, max_timestamp: max_timestamp_size as nat, max_snapshot: max_snapshot_size as nat, max_targets: max_targets_size as nat,
        max_updates: max_root_updates as nat,
    }
}

/// What a loader asks for.
pub open spec fn loader_view<H: Host>(loader: RepositoryLoader<H>) -> (Plan, Bytes) {
    let RepositoryLoader { root, metadata_base_url, targets_base_url, limits, expiration_enforcement } = loader;
    (plan_view(expiration_enforcement, limits, metadata_base_url@, targets_base_url@), root@)
}

/// A load: start over, read the clock, begin with the right root and this plan, and go through the cycle.
pub proof fn loads_fixed(e: Env, a: Acts, b: Acts, plan: Plan, root: Bytes, ee: ExpirationEnforcement, limits: load::Limits, m: Place, t: Place)
    ensures
        one_load(e, a, b, plan, root) == {
            let n = a.len() as int;
            &&& longer(a, b) && b.len() > n && b[n].0 is Restart
            &&& b.len() > n + 1 ==> b[n + 1].0 is Clock || b[n + 1].0 is Unused
            &&& b.len() > n + 2 ==> b[n + 1].0 is Clock && {
                let (l, s) = b[n + 2];
                // The trusted root against the one that the loader has: of two with one version either will do.
                let both = s.root is Some && root_of(e, root) is Some;
                let (own, came) = (s.root->Some_0.signed.version, root_of(e, root)->Some_0.signed.version);
                ||| l is Begin && l->Begin_2 == plan && l->Begin_1 && both && own >= came
                ||| l is Begin && l->Begin_2 == plan && !l->Begin_1 && !(both && own > came) && l->Begin_0.bytes == root
                ||| l is NoRoot && (l->NoRoot_0 == Some(root) || both && own >= came && l->NoRoot_0 is None)
            }
            &&& forall|i: int| n + 3 <= i < b.len() ==> of_cycle((#[trigger] b[i]).0)
        },
        load::planned(ee, limits, m, t) == plan_view(ee, limits, m, t),
{
    longer_is(a, b);
    assert forall|l: Label| belongs(Part::Load, l) == #[trigger] of_cycle(l) by { parts_fixed(l, arbitrary(), a, b, Part::Load, arbitrary()); }
}

/// Looking a target up: the clock is read first if metadata is held to its expiration, and says that it is.
pub proof fn lookups_fixed(e: Env, a: Acts, b: Acts, y: Cycle, z: Cycle, name: TName, i: Info)
    ensures
        ({
            let k = a.len() + if y.plan.enforce { 1int } else { 0 };
            let in_time = y.plan.enforce ==> b[a.len() as int].0 is Clock && all_fresh(y, b[a.len() as int].0->Clock_0);
            &&& opens(a, b, y, name, i) == (longer(a, b) && b.len() >= k + 2 && in_time && b[k].0 == Label::Open(name, i) && b[k + 1].0 is Ask
                    && b[k + 1].0->Ask_0 == Want::Target(name, i))
            &&& misses(a, b, y, name) == (longer(a, b) && b.len() == k + 1 && in_time && b[k].0 == Label::NotFound(name))
        }),
        keeps(y, z) == (z == (Cycle { opened: z.opened, older: z.older, ..y }) && forall|o: (TName, Info)| #[trigger] y.opened.contains(o) ==> z.opened.contains(o)),
{
    longer_is(a, b);
}

/// The file is refused for this reason.
pub open spec fn refused(l: Label, why: Reason) -> bool { l is Discard && l->Discard_2 == why }

// One thing after the other, written out.

/// The targets are copied first, then the metadata, then the roots, each root with the request for it.
pub open spec fn turn(l: Label) -> int {
    if l is OlderRoot || l is Copied && l->Copied_0 is Root || l is Torn && l->Torn_0 is Root || about_root(l) { 2 } else if l is Copied || l is Torn { 1 } else { 0 }
}

pub open spec fn about_root(l: Label) -> bool {
    ||| l is Ask && l->Ask_0 is OlderRoot
    ||| l is NoFile && l->NoFile_0 is OlderRoot
    ||| l is Cut && l->Cut_0 is OlderRoot
    ||| l is Discard && l->Discard_0 is OlderRoot
}

/// `l` is what became of the request for `w`.
pub open spec fn became(w: Want, l: Label) -> bool {
    ||| l is NoFile && l->NoFile_0 == w
    ||| l is Cut && l->Cut_0 == w
    ||| l is Discard && l->Discard_0 == w
    ||| l is Save && Want::Target(l->Save_0, l->Save_1) == w
    ||| l is Deliver && Want::Target(l->Deliver_0, l->Deliver_1) == w
    ||| l is OlderRoot && Want::OlderRoot(l->OlderRoot_0) == w
}

/// Nothing went wrong, and nothing is on its way.
pub open spec fn good(l: Label) -> bool {
    !(l is Ask || l is NoFile || l is Cut || l is Discard || l is Torn || l is Unused || l is Stale || l is NotFound || l is Missing)
}

/// `m` may come right after `l`.
pub open spec fn next_after(l: Label, m: Label) -> bool { turn(l) <= turn(m) && if l is Ask { became(l->Ask_0, m) } else { good(l) } }

pub open spec fn one_by_one(a: Acts, b: Acts, from: int) -> bool {
    &&& longer(a, b) && (b.len() > a.len() ==> turn(b[a.len() as int].0) >= from)
    &&& forall|i: int, j: int| a.len() <= i < j < b.len() && j == i + 1 ==> next_after((#[trigger] b[i]).0, (#[trigger] b[j]).0)
}

proof fn turn_is(a: Acts, b: Acts, from: int)
    ensures in_turn(a, b, from) == one_by_one(a, b, from),
{
    longer_is(a, b);
    assert forall|l: Label| #[trigger] stage(l) == turn(l) && went_well(l) == good(l) by {}
    assert forall|l: Label, w: Want| #[trigger] settles(l, w) == became(w, l) by {}
    if in_turn(a, b, from) {
        assert forall|i: int, j: int| a.len() <= i < j < b.len() && j == i + 1 implies next_after((#[trigger] b[i]).0, (#[trigger] b[j]).0) by {
            assert(stage(b[i].0) <= stage(b[j].0));
            if let Label::Ask(w, _) = b[i].0 { assert(settles(b[j].0, w) == became(w, b[j].0)); }
        }
        if b.len() > a.len() { assert(stage(b[a.len() as int].0) == turn(b[a.len() as int].0)); }
        assert(one_by_one(a, b, from));
    }
    if one_by_one(a, b, from) {
        assert forall|i: int, j: int| a.len() <= i && j == i + 1 && j < b.len() implies stage((#[trigger] b[i]).0) <= stage((#[trigger] b[j]).0)
            && (went_well(b[i].0) || (b[i].0 matches Label::Ask(w, _) && settles(b[j].0, w))) by {
            assert(next_after(b[i].0, b[j].0));
            if let Label::Ask(w, _) = b[i].0 { assert(settles(b[j].0, w) == became(w, b[j].0)); }
        }
        if b.len() > a.len() { assert(stage(b[a.len() as int].0) == turn(b[a.len() as int].0)); }
        assert(in_turn(a, b, from));
    }
}

/// In a call that saves one target: nothing was done before the caller's directory was looked for, and its links are followed for the target.
pub open spec fn saved_first(err: Error, a: Acts, b: Acts) -> bool {
    (err is SaveTargetOutdirCanonicalize ==> b == a) && (err is AbsolutePath ==> b.len() > a.len() && b.last().0 is Ask)
}

pub proof fn turns_fixed(a: Acts, b: Acts, x: (Label, Client), from: int, to: int, err: Error, l: Label, w: Want)
    ensures
        in_turn(a, b, from) == one_by_one(a, b, from),
        done_in_turn(a, b, from, to) == (one_by_one(a, b, from) && (b.len() > a.len() ==> good(b.last().0) && turn(b.last().0) <= to)),
        heard_out(a, b) == (b.len() > a.len() ==> !(b.last().0 is Ask)), drops(err) == super::contracts::let_go(err),
        in_its_time(err, a, b) == super::contracts::timed(err, a, b),
        in_time_to_save(err, a, b) == (super::contracts::timed(err, a, b) && saved_first(err, a, b)),
        failed_in_turn(a, b, err) == (one_by_one(a, b, 0) && (b.len() > a.len() && b.last().0 is Ask ==> super::contracts::let_go(err))),
        asks_in(Seq::<(Label, Client)>::empty()) == Seq::<Place>::empty(),
        asks_in(a.push(x)) == (if x.0 is Ask { asks_in(a).push(x.0->Ask_1) } else { asks_in(a) }),
{
    longer_is(a, b);
    asks_on(a, x);
    assert forall|l: Label| #[trigger] stage(l) == turn(l) && went_well(l) == good(l) by {}
    assert forall|l: Label, w: Want| #[trigger] settles(l, w) == became(w, l) by {}
    turn_is(a, b, from);
    turn_is(a, b, 0);
}

/// What is in the caller's directories after these actions, in the order in which it was put there: a saved target and a copy as a whole, and
/// of a copy that failed there may be a part.
pub proof fn puts_fixed(a: Acts, x: (Label, Client))
    ensures
        puts_in(Seq::<(Label, Client)>::empty()) == Seq::<(Place, Option<Bytes>)>::empty(),
        puts_in(a.push(x)) == (if x.0 is Save { puts_in(a).push((x.0->Save_2.push(x.0->Save_3), Some(x.0->Save_4))) }
            else if x.0 is Copied { puts_in(a).push((x.0->Copied_1.push(x.0->Copied_2), Some(x.0->Copied_3))) }
            else if x.0 is Torn { puts_in(a).push((x.0->Torn_1.push(x.0->Torn_2), None)) } else { puts_in(a) }),
{
    puts_on(a, x);
}

/// A metadata file is on its way: no answer is given then.
pub open spec fn expects(b: Acts) -> bool {
    b.len() > 0 && { let s = effect(b.last().1, b.last().0); s.cycle is Some && s.cycle->Some_0.waiting is Some }
}

/// `w` is the file that the client would ask for next, at this address. A target is that right after it was looked up,
/// and an older root once metadata was copied.
pub open spec fn next_up(e: Env, b: Acts, w: Want, at: Place) -> bool {
    let s = effect(b.last().1, b.last().0);
    b.len() > 0 && s.cycle is Some && s.cycle->Some_0.waiting is None && due(e, s, w) && at == address(e, s.cycle->Some_0, w)
        && (w is Target ==> b.last().0 == Label::Open(w->Target_0, w->Target_1)) && (w is OlderRoot ==> turn(b.last().0) >= 1)
}

/// The file `w`, or its canonical form, was refused because the host could not write this document.
pub open spec fn unwritten(why: Reason) -> bool { why is Host && why->Host_0 is Canonical }

/// The document is the stored timestamp or snapshot, which a new one is held against ...
pub open spec fn stored_doc(s: Client, w: Want, b: Body) -> bool {
    ||| w is Timestamp && s.timestamp is Some && b == Body::Timestamp(s.timestamp->Some_0.signed)
    ||| w is Snapshot && s.snapshot is Some && b == Body::Snapshot(s.snapshot->Some_0.signed)
}

/// ... or what the file itself says; or, when it is an older root, the root that comes after it.
pub open spec fn new_doc(e: Env, w: Want, bytes: Bytes, b: Body) -> bool {
    ||| (w is Root || w is OlderRoot) && root_of(e, bytes) is Some && b == Body::Root(root_of(e, bytes)->Some_0.signed)
    ||| w is OlderRoot && b == Body::Root(w->OlderRoot_0.signed)
    ||| w is Timestamp && (e.timestamp_in)(bytes) is Some && b == Body::Timestamp((e.timestamp_in)(bytes)->Some_0.signed)
    ||| w is Snapshot && (e.snapshot_in)(bytes) is Some && b == Body::Snapshot((e.snapshot_in)(bytes)->Some_0.signed)
    ||| (w is Targets || w is Role) && targets_of(e, bytes) is Some && b == Body::Targets(targets_of(e, bytes)->Some_0.signed)
}

/// What each error says, written out: which call to the client's own machine may fail in this way, or what the client did last in
/// this call. No other error is an answer.
pub open spec fn means(e: Env, err: Error, a: Acts, b: Acts) -> bool {
    let did = a.len() < b.len();
    let (l, s) = b.last();
    let calls = |call: Call| e.fails.contains(call) && !expects(b);
    match err {
        Error::JoinUrl => exists|w: Want, at: Place| #[trigger] next_up(e, b, w, at) && e.fails.contains(Call::Join(at)),
        Error::JsonSerialization => did && l is Discard && unwritten(l->Discard_2) && stored_doc(s, l->Discard_0, l->Discard_2->Host_0->Canonical_0),
        Error::DatastoreOpen => calls(Call::Read),
        Error::DatastoreSerialize => calls(Call::Serialize),
        Error::DatastoreCreate => calls(Call::Write),
        Error::DatastoreRemove => calls(Call::Delete),
        Error::FileWrite => calls(Call::WriteTemp),
        Error::CacheDirectoryCreate | Error::DirCreate => calls(Call::CreateDir),
        Error::AbsolutePath => calls(Call::Canonicalize),
        Error::SaveTargetOutdirCanonicalize => calls(Call::Canonicalize) || calls(Call::Outdir),
        Error::NamedTempFileCreate => calls(Call::Temp),
        Error::NamedTempFilePersist => calls(Call::Persist),
        Error::ParseTrustedMetadata => did && l is NoRoot && l->NoRoot_1 is Malformed,
        Error::VerifyTrustedMetadata => did && l is NoRoot && (l->NoRoot_1 is Signatures || unwritten(l->NoRoot_1)),
        Error::ParseMetadata => did && refused(l, Reason::Malformed),
        Error::VerifyMetadata => did && (refused(l, Reason::Signatures) || l is Discard && unwritten(l->Discard_2) && new_doc(e, l->Discard_0, l->Discard_1, l->Discard_2->Host_0->Canonical_0)),
        Error::MaxUpdatesExceeded => did && l is Enough,
        Error::OlderMetadata => did && refused(l, Reason::Older),
        Error::ExpiredMetadata => did && (l is Frozen || l is Stale || refused(l, Reason::Expired)),
        Error::TimestampMetaLength => did && refused(l, Reason::Entries) && l->Discard_0 is Timestamp,
        Error::MissingSnapshotMeta => did && refused(l, Reason::NoEntry) && l->Discard_0 is Timestamp,
        Error::OlderSnapshotInTimestamp => did && refused(l, Reason::OlderEntry) && l->Discard_0 is Timestamp,
        Error::VersionMismatch => did && refused(l, Reason::Version),
        Error::SnapshotTargetsMetaMissing => did && refused(l, Reason::NoEntry) && l->Discard_0 is Snapshot,
        Error::SnapshotRoleMissing => did && refused(l, Reason::LostEntry) && l->Discard_0 is Snapshot,
        Error::SnapshotRoleRollback => did && refused(l, Reason::OlderEntry) && l->Discard_0 is Snapshot,
        Error::InvalidPath => did && l is Misplaced,
        Error::ReservedRoleName => did && l is Reserved,
        Error::SystemTimeSteppedBackward => did && l is Unused && l->Unused_1 is None,
        Error::Transport(k) => did && l is NoFile && l->NoFile_2 == super::contracts::word(k),
        Error::HashMismatch => did && refused(l, Reason::Hash),
        Error::MaxSizeExceeded => did && l is Cut,
        Error::SaveTargetNotFound => did && l is NotFound,
        Error::CacheTargetMissing => did && l is Missing,
        Error::CacheFileWrite => did && l is Torn,
        Error::InvalidTargetName => did && l is Open && s.cycle is Some
            && !(e.below)(address(e, s.cycle->Some_0, Want::Target(l->Open_0, l->Open_1)), s.cycle->Some_0.plan.targets),
        _ => false,
    }
}

pub proof fn errors_fixed(e: Env, raw: Name, err: Error, a: Acts, b: Acts, plan: Plan)
    ensures
        blames(e, err, a, b) == means(e, err, a, b), of_name(e, raw, err) == super::contracts::name_wrong(e, raw, err),
        host_call(err) is Some == about_machine(err),
        cache::made(e, err) == (e.fails.contains(Call::Canonicalize) || !(err is SaveTargetOutdirCanonicalize)),
        of_saving(err) == (err is SaveTargetNotFound || err is CacheTargetMissing || err is SaveTargetOutdirCanonicalize),
        no_base(e, plan, err) == (err is ParseUrl && (e.fails.contains(Call::Slash(plan.metadata)) || e.fails.contains(Call::Slash(plan.targets)))),
{
    reveal_strlit("/");
    if err is JoinUrl {
        if blames(e, err, a, b) {
            let w = choose|w: Want| no_address(e, b, w);
            assert(next_up(e, b, w, address(e, effect(b.last().1, b.last().0).cycle->Some_0, w)));
        }
        if means(e, err, a, b) {
            let (w, at) = choose|w: Want, at: Place| #[trigger] next_up(e, b, w, at) && e.fails.contains(Call::Join(at));
            assert(no_address(e, b, w));
        }
    }
}

/// A copy of this file with this name in this directory went out between `a` and `b`.
pub open spec fn went_out(a: Seq<Msg>, b: Seq<Msg>, k: Kind, dir: Place, file: Name) -> bool {
    exists|j: int| a.len() <= j < b.len() && (#[trigger] b[j]) is Copy && b[j]->Copy_0 == k && b[j]->Copy_1 == dir && b[j]->Copy_2 == file
}

pub open spec fn saved_out(a: Seq<Msg>, b: Seq<Msg>, name: TName, dir: Place, file: Name) -> bool {
    exists|j: int| a.len() <= j < b.len() && (#[trigger] b[j]) is Saved && b[j]->Saved_0 == name && b[j]->Saved_1 == dir && b[j]->Saved_2 == file
}

/// If these are copies of roots, the second of the version after that of the first, then a client that trusts the first one accepts the second:
/// enough keys of each have signed the second, and it names no key twice.
pub open spec fn leads(e: Env, m: Msg, n: Msg) -> bool {
    m is Copy && n is Copy && m->Copy_0 is Root && n->Copy_0 is Root && n->Copy_0->Root_0 == m->Copy_0->Root_0 + 1 ==> {
        let (old, new) = (root_of(e, m->Copy_3), root_of(e, n->Copy_3));
        let (o, d) = (old->Some_0.signed, new->Some_0);
        &&& old is Some && new is Some && d.signed.version == o.version + 1
        &&& signed_for(e, o, Top::Root, Body::Root(d.signed), d.sigs) && signed_for(e, d.signed, Top::Root, Body::Root(d.signed), d.sigs)
        &&& forall|x: int, y: int| 0 <= x < y < d.sigs.len() ==> (#[trigger] d.sigs[x]).keyid != (#[trigger] d.sigs[y]).keyid
    }
}

/// What was asked for, and what is given then.
pub proof fn copies_fixed(e: Env, y: Cycle, a: Seq<Msg>, b: Seq<Msg>, x: Asked, m: Msg, k: Kind, dir: Place, l: Seq<Name>, name: TName, v: Seq<String>, i: int)
    ensures
        more_out(x, a, b) == (longer(a, b) && forall|j: int| a.len() <= j < b.len() ==> wanted(x, #[trigger] b[j])),
        wanted(x, m) == {
            ||| m is Saved && to_copy(x, m->Saved_0) && m->Saved_1 == x.targets->Some_0 && m->Saved_2 == {
                    let plain = m->Saved_0.resolved;
                    if x.digests { with_digest(x.env, (x.env.sha256)(m->Saved_3), plain) } else { plain }
                }
            ||| m is Absent && to_copy(x, m->Absent_0)
            ||| m is Copy && m->Copy_1 == x.metadata && (m->Copy_0 is Root ==> x.roots)
        },
        copied(e, y, a, b, k, dir) == went_out(a, b, k, dir, copy_name(e, y, k)),
        target_kept(e, y, a, b, name, dir) == (y.tree is Some && lookup(e, y.tree->Some_0, name) is Hit
            && saved_out(a, b, name, dir, target_file(e, y, name, lookup(e, y.tree->Some_0, name)->Hit_0))),
        metadata_kept(e, y, a, b, dir) == (copied(e, y, a, b, Kind::Timestamp, dir) && copied(e, y, a, b, Kind::Snapshot, dir) && copied(e, y, a, b, Kind::Targets, dir)
            && y.tree is Some && forall|r: Name| #[trigger] hangs(y.tree->Some_0, r) ==> copied(e, y, a, b, Kind::Role(r), dir)),
        roots_kept(e, y, a, b, dir) == forall|n: nat| 1 <= n <= y.root().version ==> #[trigger] copied(e, y, a, b, Kind::Root(n), dir),
        targets_kept(e, y, a, b, dir, None) == (y.tree is Some && forall|n: TName| #[trigger] lists(y.tree->Some_0, n) ==> target_kept(e, y, a, b, n, dir)),
        targets_kept(e, y, a, b, dir, Some(l)) == forall|j: int| 0 <= j < l.len() ==> resolve(e, #[trigger] l[j]) is Some && target_kept(e, y, a, b, target_of(e, l[j]), dir),
        cache::given_names(v).len() == v.len(), 0 <= i < v.len() ==> cache::given_names(v)[i] == v[i]@,
        cache::bad_name(e, arbitrary(), None) == false, target_asked(x, name) == to_copy(x, name),
        one_chain(e, a, b) == forall|i: int, j: int| a.len() <= i < b.len() && a.len() <= j < b.len() ==> leads(e, #[trigger] b[i], #[trigger] b[j]),
{
    longer_is(a, b);
    if went_out(a, b, k, dir, copy_name(e, y, k)) {
        let j = choose|j: int| a.len() <= j < b.len() && (#[trigger] b[j]) is Copy && b[j]->Copy_0 == k && b[j]->Copy_1 == dir && b[j]->Copy_2 == copy_name(e, y, k);
        assert(copied(e, y, a, b, k, dir));
    }
    if y.tree is Some && lookup(e, y.tree->Some_0, name) is Hit {
        let file = target_file(e, y, name, lookup(e, y.tree->Some_0, name)->Hit_0);
        if saved_out(a, b, name, dir, file) {
            let j = choose|j: int| a.len() <= j < b.len() && (#[trigger] b[j]) is Saved && b[j]->Saved_0 == name && b[j]->Saved_1 == dir && b[j]->Saved_2 == file;
            assert(target_kept(e, y, a, b, name, dir));
        }
    }
}

// What the answers say.

/// These are the uses of the API, and what each is given. A new one, or one that is given more, is named here before it is accepted.
pub open spec fn use_named<H: Host>(op: Op<H>) -> int {
    match op { Op::Restart => 0, Op::Load(_) => 1, Op::Read(_) => 2, Op::Open(_) => 3, Op::Next(_) => 4, Op::Save(_, _, _) => 5, Op::Cache(_, _, _, _) => 6, Op::CacheMetadata(_, _) => 7 }
}

/// And these are the answers.
pub open spec fn answer_named(d: Done) -> int {
    match d {
        Done::Ready => 0, Done::Loaded => 1, Done::NotLoaded => 2, Done::Failed(_) => 3, Done::Absent => 4, Done::Data(_) => 5, Done::Opened => 6,
        Done::Part(_) => 7, Done::Complete => 8, Done::NoStream => 9, Done::Saved => 10, Done::Cached => 11,
    }
}

/// The repository stays, and so do the streams.
pub open spec fn goes_on(a: Given, b: Given) -> bool { a.loaded is Some && b.loaded is Some && keeps(a.loaded->Some_0, b.loaded->Some_0) && b.streams == a.streams }

/// What is loaded is the cycle that the last action left.
pub open spec fn loaded_now(b: Given) -> bool { b.loaded is Some ==> b.acts.len() > 0 && effect(b.acts.last().1, b.acts.last().0).cycle == b.loaded }

/// What an answer about one target says.
pub proof fn lookups_told<H: Host>(e: Env, raw: String, d: Done, a: Given, b: Given, dir: H::Path, prefix: Prefix)
    ensures
        ({
            let name = target_of(e, raw@);
            let named = resolve(e, raw@) is Some;
            let y = a.loaded->Some_0;
            let l = b.acts.last().0;
            let steps = b.acts.len() - a.acts.len() - if y.plan.enforce { 1int } else { 0 };
            // The place of the file, where it is saved; what is read has none, and is heard out.
            let file = { let i = lookup(e, y.tree->Some_0, name)->Hit_0; if prefix is Digest { with_digest(e, i.sha256, name.resolved) } else { name.resolved } };
            let refused = |digest: bool, saves: bool| {
                ||| d is NotLoaded && a.loaded is None && b == a
                ||| d is Failed && a.loaded is Some && !named && b == a && of_name(e, raw@, d->Failed_0)
                ||| d is Failed && named && !(d->Failed_0 is SaveTargetNotFound) && goes_on(a, b) && b.out == a.out && went(a.acts, b.acts, Part::Target(name))
                        && (blames(e, d->Failed_0, a.acts, b.acts) || saves && super::contracts::no_place::<H>(d->Failed_0, dir, file)) && one_by_one(a.acts, b.acts, 0)
                        && (b.acts.len() > a.acts.len() && b.acts.last().0 is Ask ==> saves && super::contracts::let_go(d->Failed_0))
                        && (d->Failed_0 is CacheTargetMissing ==> digest) && (d->Failed_0 is JoinUrl ==> super::contracts::just_looked_up(a.acts, b.acts))
                        && (about_machine(d->Failed_0) ==> y.plan.enforce && about_clock(d->Failed_0) || saves && about_file(d->Failed_0))
                        && super::contracts::timed(d->Failed_0, a.acts, b.acts) && (saves ==> saved_first(d->Failed_0, a.acts, b.acts))
                ||| d is Absent && !digest && named && goes_on(a, b) && misses(a.acts, b.acts, y, name) && b.out == a.out.push(Msg::Absent(name))
            };
            &&& told(e, Op::<H>::Read(raw), d, a, b) == (loaded_now(b) && (refused(false, false) || d is Data && named && goes_on(a, b) && l is Deliver
                    && l == Label::Deliver(name, l->Deliver_1, d->Data_0@) && opens(a.acts, b.acts, y, name, l->Deliver_1) && steps == 3
                    && b.out == a.out.push(Msg::Target(name, d->Data_0@))))
            &&& told(e, Op::<H>::Open(raw), d, a, b) == (loaded_now(b) && (refused(false, false) || d is Opened && named && a.loaded is Some && b.loaded is Some
                    && keeps(y, b.loaded->Some_0) && b.out == a.out && b.streams.len() > 0 && b.streams.last() is Some
                    && b.streams == a.streams.push(Some((name, b.streams.last()->Some_0.1, Seq::<u8>::empty())))
                    && opens(a.acts, b.acts, y, name, b.streams.last()->Some_0.1) && steps == 2))
            &&& told(e, Op::<H>::Save(raw, dir, prefix), d, a, b) == (loaded_now(b) && (refused(prefix is Digest, true) || d is Saved && named && goes_on(a, b) && l is Save && {
                    let i = l->Save_1;
                    let file = if prefix is Digest { with_digest(e, i.sha256, name.resolved) } else { name.resolved };
                    l == Label::Save(name, i, dir@, file, l->Save_4) && opens(a.acts, b.acts, y, name, i) && steps == 3
                        && b.out == a.out.push(Msg::Saved(name, dir@, file, l->Save_4))
                }))
        }),
{
    assert(a.streams.push(Some((target_of(e, raw@), b.streams.last()->Some_0.1, Seq::<u8>::empty()))).last()
        == Some((target_of(e, raw@), b.streams.last()->Some_0.1, Seq::<u8>::empty())));
    if d is Failed {
        let name = target_of(e, raw@);
        turns_fixed(a.acts, b.acts, arbitrary(), 0, 0, d->Failed_0, arbitrary(), arbitrary());
        super::contracts::places_same::<H>(e, a.loaded->Some_0, d->Failed_0, dir, saved_as(e, name, lookup(e, a.loaded->Some_0.tree->Some_0, name)->Hit_0, prefix), false);
    }
}

/// What the parts of a stream add up to is what is said when it is complete.
pub proof fn parts_told<H: Host>(e: Env, k: usize, d: Done, a: Given, b: Given)
    ensures
        told(e, Op::<H>::Next(k), d, a, b) == (loaded_now(b) && {
            let open = k < a.streams.len() && a.streams[k as int] is Some;
            let (name, i, got) = a.streams[k as int]->Some_0;
            let one = longer(a.acts, b.acts) && b.acts.len() == a.acts.len() + 1;
            let l = b.acts.last().0;
            ||| d is NoStream && !open && b == a
            ||| d is Part && open && d->Part_0@.len() > 0 && b.out == a.out && b.acts == a.acts && b.loaded == a.loaded
                    && b.streams == a.streams.update(k as int, Some((name, i, got + d->Part_0@)))
            ||| d is Complete && open && b.out == a.out.push(Msg::Target(name, got)) && one && l == Label::Deliver(name, i, got) && b.loaded == a.loaded
                    && b.streams == a.streams.update(k as int, None)
            ||| d is Failed && open && b.out == a.out && one && blames(e, d->Failed_0, a.acts, b.acts) && !about_machine(d->Failed_0) && b.loaded == a.loaded && b.streams == a.streams.update(k as int, None)
                    && match l { Label::NoFile(w, _, _) | Label::Cut(w, _) | Label::Discard(w, _, _) => w == Want::Target(name, i), _ => false }
        }),
{
    longer_is(a.acts, b.acts);
}

pub proof fn others_told<H: Host>(e: Env, loader: RepositoryLoader<H>, m: H::Path, t: H::Path, subset: Option<Vec<String>>, roots: bool, d: Done, a: Given, b: Given)
    ensures
        told(e, Op::<H>::Restart, d, a, b) == (d is Ready && b.out == a.out && b.streams == Seq::<Option<(TName, Info, Bytes)>>::empty() && b.loaded is None
            && longer(a.acts, b.acts) && b.acts.len() == a.acts.len() + 1 && b.acts.last().0 is Restart),
        told(e, Op::Load(loader), d, a, b) == (loaded_now(b) && b.out == a.out && b.streams == Seq::<Option<(TName, Info, Bytes)>>::empty()
            && one_load(e, a.acts, b.acts, loader_view(loader).0, loader_view(loader).1)
            && (d is Loaded && b.loaded is Some && b.acts.last().0 is Loaded || d is Failed && b.loaded is None && (about_machine(d->Failed_0) ==> about_clock(d->Failed_0) || d->Failed_0 is DatastoreRemove) && (blames(e, d->Failed_0, a.acts, b.acts) || d->Failed_0 is ParseUrl
                && (e.fails.contains(Call::Slash(loader.metadata_base_url@)) || e.fails.contains(Call::Slash(loader.targets_base_url@)))))),
        ({
            let l = if subset is Some { Some(cache::given_names(subset->Some_0@)) } else { None };
            let (loaded, digests) = (a.loaded->Some_0.tree, a.loaded->Some_0.root().consistent);
            &&& told(e, Op::<H>::Cache(m, t, subset, roots), d, a, b) == copy_told::<H>(e, Asked { env: e, tree: loaded, digests, metadata: m@, targets: Some(t@), subset: l, roots }, m, t, d, a, b)
            &&& told(e, Op::<H>::CacheMetadata(m, roots), d, a, b) == copy_told::<H>(e, Asked { env: e, tree: loaded, digests, metadata: m@, targets: None, subset: None, roots }, m, t, d, a, b)
        }),
{
    longer_is(a.acts, b.acts);
    turns_fixed(a.acts, b.acts, arbitrary(), 0, 2, if d is Failed { d->Failed_0 } else { arbitrary() }, arbitrary(), arbitrary());
    if d is Failed {
        super::contracts::places_same::<H>(e, a.loaded->Some_0, d->Failed_0, m, ""@, roots);
        super::contracts::targets_same::<H>(e, a.loaded->Some_0, d->Failed_0, t);
    }
}

/// The answer to a call that copies: with `Cached`, all that was asked for is there, and no write failed; without it, some error is true.
pub open spec fn copy_told<H: Host>(e: Env, x: Asked, metadata: H::Path, targets: H::Path, d: Done, a: Given, b: Given) -> bool {
    let y = a.loaded->Some_0;
    let some = goes_on(a, b) && went(a.acts, b.acts, Part::Cache(x)) && more_out(x, a.out, b.out) && one_chain(e, a.out, b.out) && one_by_one(a.acts, b.acts, 0);
    loaded_now(b) && {
        ||| d is NotLoaded && a.loaded is None && b == a
        ||| d is Cached && some && metadata_kept(e, y, a.out, b.out, x.metadata) && (x.roots ==> roots_kept(e, y, a.out, b.out, x.metadata))
                && (x.targets is Some ==> targets_kept(e, y, a.out, b.out, x.targets->Some_0, x.subset)) && (b.acts.len() > a.acts.len() ==> good(b.acts.last().0))
        ||| d is Failed && some && cache::made(e, d->Failed_0) && (b.acts.len() > a.acts.len() && b.acts.last().0 is Ask ==> super::contracts::let_go(d->Failed_0)) && {
                ||| blames(e, d->Failed_0, a.acts, b.acts) || super::contracts::one_unsafe(e, x.subset, d->Failed_0)
                ||| x.targets is Some && exists|name: TName| #[trigger] target_asked(x, name)
                        && super::contracts::no_place::<H>(d->Failed_0, targets, target_file(e, y, name, lookup(e, y.tree->Some_0, name)->Hit_0))
                ||| d->Failed_0 is InvalidTargetName && exists|k: Kind, out: H::Path, path: H::Path| H::leads_to(metadata, out)
                        && #[trigger] H::joined(out, copy_name(e, y, k), path) && !(k is Role) && (k is Root ==> x.roots) && !#[trigger] H::inside(path, out)
            } && (d->Failed_0 is JoinUrl && !x.roots ==> super::contracts::just_looked_up(a.acts, b.acts))
                && (about_machine(d->Failed_0) ==> d->Failed_0 is CacheDirectoryCreate || d->Failed_0 is AbsolutePath
                    || x.targets is Some && (about_file(d->Failed_0) || y.plan.enforce && about_clock(d->Failed_0)))
                && super::contracts::timed(d->Failed_0, a.acts, b.acts)
                && (d->Failed_0 is AbsolutePath && x.targets is Some && !(b.acts.len() > a.acts.len() && b.acts.last().0 is Ask) ==> targets_kept(e, y, a.out, b.out, x.targets->Some_0, x.subset))
    }
}

pub proof fn answers_fixed<H: Host>(e: Env, ops: Seq<Op<H>>, dones: Seq<Done>, trace: Seq<Given>, k: int)
    requires answered(e, ops, dones, trace),
    ensures dones.len() == ops.len(), trace.len() == ops.len() + 1, trace[0] == nothing(), 0 <= k < ops.len() ==> told(e, ops[k], dones[k], trace[k], trace[k + 1]),
{
}

// ---- the system ----

/// The roots that ship with the application are those of its loads, no more; expired metadata is accepted only if a load asks.
pub proof fn shipped_fixed<H: Host>(ops: Seq<Op<H>>, x: Bytes)
    ensures
        shipped_in(ops).contains(x) == exists|k: int| 0 <= k < ops.len() && (#[trigger] ops[k]) is Load && ops[k]->Load_0.root@ == x,
        lax_in(ops) == exists|k: int| 0 <= k < ops.len() && (#[trigger] ops[k]) is Load && ops[k]->Load_0.expiration_enforcement is Unsafe,
    decreases ops.len(),
{
    if ops.len() > 0 {
        let (d, n) = (ops.drop_last(), ops.len() - 1);
        shipped_fixed(d, x);
        assert(ops.last() == ops[n]);
        assert forall|k: int| 0 <= k < n implies #[trigger] d[k] == ops[k] by {}
        if shipped_in(d).contains(x) {
            let k = choose|k: int| 0 <= k < d.len() && (#[trigger] d[k]) is Load && d[k]->Load_0.root@ == x;
            assert(ops[k] == d[k]);
        }
        if lax_in(d) {
            let k = choose|k: int| 0 <= k < d.len() && (#[trigger] d[k]) is Load && d[k]->Load_0.expiration_enforcement is Unsafe;
            assert(ops[k] == d[k]);
        }
        if exists|k: int| 0 <= k < ops.len() && (#[trigger] ops[k]) is Load && ops[k]->Load_0.root@ == x {
            let k = choose|k: int| 0 <= k < ops.len() && (#[trigger] ops[k]) is Load && ops[k]->Load_0.root@ == x;
            if k < n { assert(d[k] == ops[k]); }
        }
        if exists|k: int| 0 <= k < ops.len() && (#[trigger] ops[k]) is Load && ops[k]->Load_0.expiration_enforcement is Unsafe {
            let k = choose|k: int| 0 <= k < ops.len() && (#[trigger] ops[k]) is Load && ops[k]->Load_0.expiration_enforcement is Unsafe;
            if k < n { assert(d[k] == ops[k]); }
        }
    }
}

pub proof fn system_fixed<H: Host>(h: H, ops: Seq<Op<H>>, out: Seq<(Msg, Client)>, acts: Acts, x: (Label, Client), i: int)
    ensures
        cfg_of(h, ops).env == h.env(), cfg_of(h, ops).shipped == shipped_in(ops), cfg_of(h, ops).lax == lax_in(ops),
        cfg_of(h, ops).stored == host::stored(h.env(), h.disk()),
        msgs(out).len() == out.len(), 0 <= i < out.len() ==> msgs(out)[i] == out[i].0,
        inputs_in(Seq::<(Label, Client)>::empty()) == Seq::<Msg>::empty(),
        inputs_in(acts.push(x)) == if input(x.0) is Some { inputs_in(acts).push(input(x.0)->Some_0) } else { inputs_in(acts) },
{
    assert(acts.push(x).drop_last() =~= acts);
}

} // verus!
