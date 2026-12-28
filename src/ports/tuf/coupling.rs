//! The client's log beside the code. `Io` is the host together with the log and the record of what crossed: files, failures and
//! readings of the clock taken in, targets and copies given out. Every request, every change of the datastore and every output goes
//! through one of its functions.
use vstd::prelude::*;
use crate::protocol::ghost_log_core::*;
use crate::protocol::ghost_log_local::*;
use crate::protocol::ghost_log_handle::{GLog, apply_all};
use crate::protocol::ghost_log_node::Perm;
use crate::protocol::ghost_log_io::IoRec;
use crate::protocol::Tuf::*;
use crate::protocol::Tuf::client::*;
use super::error::{Error, TransportErrorKind};
use super::given::*;
use super::host::*;
use super::schema::Timestamp;

verus! {

broadcast use {asks_on, puts_on};

pub open spec fn state_of(g: GLog<P>) -> Client { replay_from::<P>(g.start(), g@) }

/// What the log says the client took in, in order.
pub open spec fn took(l: Log) -> Seq<Msg>
    decreases l.len(),
{
    if l.len() == 0 { seq![] } else {
        match l.last() { Entry::Recv(_, m) => took(l.drop_last()).push(m), _ => took(l.drop_last()) }
    }
}

/// What the log says the client did, each action with the state it was taken in.
pub open spec fn acts_of(start: Client, l: Log) -> Acts
    decreases l.len(),
{
    if l.len() == 0 { seq![] } else {
        let d = l.drop_last();
        match l.last() { Entry::Close(x) => acts_of(start, d).push((x, replay_from::<P>(start, l.take(last_boundary::<P>(d))))), _ => acts_of(start, d) }
    }
}

/// The state after these actions.
pub open spec fn after(start: Client, a: Acts) -> Client { if a.len() == 0 { start } else { effect(a.last().1, a.last().0) } }

/// What the log says the client gave out, in order.
pub open spec fn gave(l: Log) -> Seq<Msg>
    decreases l.len(),
{
    if l.len() == 0 { seq![] } else {
        match l.last() { Entry::Send(_, m) => gave(l.drop_last()).push(m), _ => gave(l.drop_last()) }
    }
}

/// The client talks with the other side only, is handed what can come in only, publishes nothing, and every segment has an opener.
pub open spec fn plain(l: Log) -> bool {
    &&& forall|t: int| 0 <= t < l.len() ==> match #[trigger] l[t] {
            Entry::Recv(from, m) => from == 1 && incoming(m), Entry::Send(to, _) => to == 1, Entry::Close(l) => !(l is Publish),
            Entry::Expose(_) | Entry::Confirm(_) => false, _ => true }
    &&& forall|t: int| 0 <= t < l.len() && #[trigger] starts(l, t) ==> is_opener::<P>(l[t])
}

/// A segment begins at `t`.
pub open spec fn starts(l: Log, t: int) -> bool { t == 0 || l[t - 1] is Close }

/// A closed plain log ends with a Close.
proof fn plain_end(l: Log)
    requires plain(l), fully_closed::<P>(l), l.len() > 0,
    ensures l.last() is Close,
{
    assert(l.last() == l[l.len() - 1]);
    lemma_last_boundary_is_boundary::<P>(l.drop_last());
}

proof fn projections(start: Client, l: Log, x: Entry<P>)
    requires fully_closed::<P>(l) || !(x is Close) || last_boundary::<P>(l) <= l.len(),
    ensures
        acts_of(start, l.push(x)) == match x {
            Entry::Close(y) => acts_of(start, l).push((y, replay_from::<P>(start, l.push(x).take(last_boundary::<P>(l))))), _ => acts_of(start, l) },
        took(l.push(x)) == match x { Entry::Recv(_, m) => took(l).push(m), _ => took(l) },
        gave(l.push(x)) == match x { Entry::Send(_, m) => gave(l).push(m), _ => gave(l) },
{
    assert(l.push(x).drop_last() =~= l);
}

/// No segment is open.
pub open spec fn quiet(g: GLog<P>) -> bool { fully_closed::<P>(g@) && g.perm() is None }

pub open spec fn opener(l: Label) -> Entry<P> { match input(l) { Some(m) => Entry::Recv(1, m), None => Entry::Tick } }

pub open spec fn plus<A>(s: Seq<A>, a: Option<A>) -> Seq<A> { match a { Some(x) => s.push(x), None => s } }

/// The segment of `l` is open, certified, and nothing of it is recorded yet.
pub open spec fn granted(g0: GLog<P>, g: GLog<P>, l: Label) -> bool {
    &&& quiet(g0) && g.start() == g0.start() && g.consts() == g0.consts() && g@ == g0@.push(opener(l))
    &&& g.perm() == Some(Perm::<P> { label: l, post: effect(state_of(g0), l), sends: outputs(g0.consts(), l) })
    &&& g.owed() == Some(seq![((), effect(state_of(g0), l))])
}

/// `g` is `g0` with the segment of `l` after it.
pub open spec fn acted(g0: GLog<P>, g: GLog<P>, l: Label) -> bool {
    &&& quiet(g) && g.start() == g0.start() && g.consts() == g0.consts() && log_grows::<P>(g0@, g@)
    &&& state_of(g) == effect(state_of(g0), l)
    &&& took(g@) == plus(took(g0@), input(l)) && gave(g@) == gave(g0@) + outputs(g0.consts(), l)
    &&& acts_of(g.start(), g@) == acts_of(g0.start(), g0@).push((l, state_of(g0)))
    &&& plain(g0@) ==> plain(g@)
}

/// Opens the segment of `l`: from here on the log allows what `l` does.
proof fn grant(tracked g: &mut GLog<P>, l: Label)
    requires quiet(*old(g)), !old(g).consts().server, guard(old(g).consts(), state_of(*old(g)), l),
    ensures granted(*old(g), *g, l),
{
    let s = state_of(*g);
    let post = effect(s, l);
    let sets = seq![((), post)];
    assert(apply_all::<P>(s, sets) == post) by {
        reveal_with_fuel(apply_all, 2);
        assert(sets.drop_first() =~= seq![]);
    }
    let perm = Perm::<P> { label: l, post, sends: outputs(g.consts(), l) };
    assert(P::action_holds(l, s, post, g.consts(), perm.sends)) by { assert(!(l is Publish)); }
    assert(P::label_compatible(l, Some(opener(l))));
    g.open_with(opener(l), perm, sets);
}

/// Closes the segment of `l`.
proof fn settle(tracked g: &mut GLog<P>, g0: GLog<P>, l: Label)
    requires granted(g0, *old(g), l), !g0.consts().server, !(l is Publish),
    ensures acted(g0, *g, l),
{
    let l0 = g0@;
    let l1 = g@;
    let post = effect(state_of(g0), l);
    let sends = outputs(g0.consts(), l);
    let owed = seq![((), post)];
    projections(g0.start(), l0, opener(l));
    lemma_log_grows_push::<P>(l0, opener(l));
    lemma_last_boundary_push_non_close::<P>(l0, opener(l));
    assert(seg_sends::<P>(l1) =~= Seq::<Msg>::empty()) by {
        lemma_sends_between_push_non_send::<P>(l0, opener(l), last_boundary::<P>(l0));
        assert(sends_between::<P>(l0, l0.len() as int, l0.len() as int) =~= seq![]);
    }
    g.set_next((), post);
    let l2 = g@;
    let set = Entry::<P>::Set((), post);
    projections(g0.start(), l1, set);
    lemma_log_grows_push::<P>(l1, set);
    lemma_log_grows_trans::<P>(l0, l1, l2);
    lemma_replay_from_push_set::<P>(g0.start(), l1, (), post);
    lemma_last_boundary_push_non_close::<P>(l1, set);
    lemma_sends_between_push_non_send::<P>(l1, set, last_boundary::<P>(l1));
    assert(owed.drop_first() =~= seq![]);
    if sends.len() > 0 {
        let m = sends[0];
        assert(sends =~= seq![m]);
        assert(sends.take(0) =~= seq![]);
        g.send(1, m);
        let e = Entry::<P>::Send(1, m);
        projections(g0.start(), l2, e);
        lemma_log_grows_push::<P>(l2, e);
        lemma_log_grows_trans::<P>(l0, l2, l2.push(e));
        lemma_replay_from_push_passive::<P>(g0.start(), l2, e);
        lemma_last_boundary_push_non_close::<P>(l2, e);
        lemma_sends_between_push_send::<P>(l2, 1, m, last_boundary::<P>(l2));
        assert(seg_sends::<P>(l2.push(e)) =~= sends);
        assert(gave(l2.push(e)) =~= gave(l0) + sends);
    } else {
        assert(sends =~= seq![]);
        assert(gave(l2) =~= gave(l0) + sends);
    }
    let l3 = g@;
    let close = Entry::<P>::Close(l);
    {
        if plain(l0) {
            if l0.len() > 0 { plain_end(l0); }
            let l4 = l3.push(close);
            let n = l0.len() as int;
            assert(l4[n] == opener(l) && l4[n + 1] == set && l4[l4.len() - 1] == close);
            assert forall|t: int| 0 <= t < l4.len() implies match #[trigger] l4[t] {
                Entry::Recv(from, m) => from == 1 && incoming(m), Entry::Send(to, _) => to == 1, Entry::Close(l) => !(l is Publish),
            Entry::Expose(_) | Entry::Confirm(_) => false, _ => true } by {
                if t < n { assert(l4[t] == l0[t]); } else if t == n + 2 && sends.len() > 0 { assert(l4[t] == Entry::<P>::Send(1, sends[0])); }
            }
            assert forall|t: int| 0 <= t < l4.len() && #[trigger] starts(l4, t) implies is_opener::<P>(l4[t]) by {
                if t < n { assert(starts(l0, t) == (t == 0 || l0[t - 1] is Close)); assert(l4[t] == l0[t]); if t > 0 { assert(l4[t - 1] == l0[t - 1]); } }
                else if t > n { assert(l4[t - 1] is Tick || l4[t - 1] is Recv || l4[t - 1] is Set || l4[t - 1] is Send); }
            }
        }
    }
    assert(l3.push(close).take(l0.len() as int) =~= l0);
    projections(g0.start(), l3, close);
    lemma_log_grows_push::<P>(l3, close);
    lemma_log_grows_trans::<P>(l0, l3, l3.push(close));
    lemma_replay_from_push_passive::<P>(g0.start(), l3, close);
    g.close_done();
}

// ---------------------------------------------------------------
// The host and the log
// ---------------------------------------------------------------

pub struct Journal {
    pub log: Tracked<GLog<P>>,
    /// Everything that came in.
    pub input: Tracked<IoRec<Msg>>,
    /// Every target, copy and answer that went out.
    pub output: Tracked<IoRec<Msg>>,
    /// What had come in before this client began.
    pub before: Ghost<Seq<Msg>>,
    /// What had been asked for before.
    pub asked: Ghost<Seq<Place>>,
    /// The files that had been put into the caller's directories before.
    pub put: Ghost<Seq<Put>>,
}

/// The files that hold the trusted state.
pub open spec fn kept_file(file: Name) -> bool { file == root_json() || file == timestamp_json() || file == snapshot_json() || file == time_json() }

pub struct Io<H: Host> { pub host: H, pub journal: Journal }

proof fn prefix_same<A>(a: Seq<A>)
    ensures a.is_prefix_of(a),
{
    assert(a =~= a.subrange(0, a.len() as int));
}

proof fn prefix_push<A>(a: Seq<A>, x: A)
    ensures a.is_prefix_of(a.push(x)),
{
    assert(a =~= a.push(x).subrange(0, a.len() as int));
}

proof fn prefix_later<A>(a: Seq<A>, b: Seq<A>, c: Seq<A>)
    requires a.is_prefix_of(b), b.is_prefix_of(c),
    ensures a.is_prefix_of(c),
{
    assert(a =~= c.subrange(0, a.len() as int)) by { assert forall|i: int| 0 <= i < a.len() implies a[i] == #[trigger] c[i] by { assert(b[i] == a[i]); } }
}

// What the relations below say to a caller. They are opaque elsewhere.

pub broadcast proof fn later<H: Host>(a: Io<H>, b: Io<H>, c: Io<H>)
    requires #[trigger] b.follows(a), #[trigger] c.follows(b),
    ensures c.follows(a),
{
    reveal(Io::follows);
    lemma_log_grows_trans::<P>(a.log(), b.log(), c.log());
    prefix_later(a.host.heard(), b.host.heard(), c.host.heard());
    prefix_later(a.acts(), b.acts(), c.acts());
}

pub broadcast proof fn went_twice<H: Host>(a: Io<H>, b: Io<H>, c: Io<H>, p: Part)
    requires #[trigger] b.went(a, p), #[trigger] c.went(b, p),
    ensures c.went(a, p),
{
    reveal(Io::went);
    later(a, b, c);
    went_later(a.acts(), b.acts(), c.acts(), p);
}

/// Walking back for older roots is a part of copying them.
pub broadcast proof fn walks_on<H: Host>(a: Io<H>, b: Io<H>, c: Io<H>, x: Asked)
    requires #[trigger] b.went(a, Part::Cache(x)), #[trigger] c.went(b, Part::Older), x.roots,
    ensures c.went(a, Part::Cache(x)),
{
    reveal(Io::went);
    went_older(b.acts(), c.acts(), x);
    went_twice(a, b, c, Part::Cache(x));
}

pub broadcast proof fn went_follows<H: Host>(a: Io<H>, b: Io<H>, p: Part)
    requires #[trigger] b.went(a, p),
    ensures b.follows(a), p is Load ==> gave(b.log()) == gave(a.log()),
{
    reveal(Io::went);
}

/// The actions themselves.
pub broadcast proof fn went_acts<H: Host>(a: Io<H>, b: Io<H>, p: Part)
    requires #[trigger] b.went(a, p),
    ensures went(a.acts(), b.acts(), p),
{
    reveal(Io::went);
}

pub broadcast proof fn follows_keeps<H: Host>(a: Io<H>, b: Io<H>)
    requires #[trigger] b.follows(a),
    ensures b.c() == a.c(), b.env() == a.env(), b.journal.log@.start() == a.journal.log@.start(), b.journal.before == a.journal.before, b.journal.asked == a.journal.asked, b.journal.put == a.journal.put, a.acts().len() <= b.acts().len(),
{
    reveal(Io::follows);
}

pub broadcast proof fn blames_later<H: Host>(a: Io<H>, b: Io<H>, c: Io<H>, err: Error)
    requires #[trigger] b.follows(a), #[trigger] c.blames(b, err),
    ensures c.blames(a, err),
{
    reveal(Io::follows);
    reveal(Io::blames);
}

/// The client waits for no metadata file.
pub open spec fn waits_not(s: Client) -> bool { s.cycle matches Some(y) ==> y.waiting is None }

/// An error about the client's own machine.
pub broadcast proof fn blames_host<H: Host>(a: Io<H>, b: Io<H>, err: Error)
    requires host_call(err) matches Some(call) && b.env().fails.contains(call), b.at(None), waits_not(b.s()),
    ensures #[trigger] b.blames(a, err),
{
    reveal(Io::blames);
    if b.acts().len() > 0 { last_left(b); }
}

/// The caller's directory was not found.
pub proof fn blames_outdir<H: Host>(a: Io<H>, b: Io<H>)
    requires b.env().fails.contains(Call::Canonicalize) || b.env().fails.contains(Call::Outdir), b.at(None), waits_not(b.s()),
    ensures b.blames(a, Error::SaveTargetOutdirCanonicalize),
{
    reveal(Io::blames);
    if b.acts().len() > 0 { last_left(b); }
}

/// The name of the next file makes no address.
pub proof fn blames_join<H: Host>(a: Io<H>, b: Io<H>, w: Want)
    requires
        b.at(None), b.s().cycle matches Some(y) && y.waiting is None && due(b.env(), b.s(), w) && b.env().fails.contains(Call::Join(address(b.env(), y, w))),
        w matches Want::Target(name, i) ==> b.acts().len() > 0 && b.acts().last().0 == Label::Open(name, i), w is OlderRoot ==> stage(b.acts().last().0) >= 1,
    ensures b.blames(a, Error::JoinUrl),
{
    reveal(Io::blames);
    begun_by(b);
    last_left(b);
    assert(no_address(b.env(), b.acts(), w));
}

/// A cycle is begun by an action.
pub proof fn begun_by<H: Host>(a: Io<H>)
    requires a.at(None), a.s().cycle is Some,
    ensures a.acts().len() > 0,
{
    reveal(Io::at);
}

/// An error about what the client did last.
pub broadcast proof fn blames_last<H: Host>(a: Io<H>, b: Io<H>, err: Error)
    requires host_call(err) is None, a.acts().len() < b.acts().len(), says(b.env(), err, b.acts().last().0, b.acts().last().1),
    ensures #[trigger] b.blames(a, err),
{
    reveal(Io::blames);
}

/// What follows a pause belongs where it belonged after the pause.
pub broadcast proof fn idle_first<H: Host>(a: Io<H>, b: Io<H>, c: Io<H>, p: Part)
    requires #[trigger] b.idle(a), c.went(b, p),
    ensures #[trigger] c.went(a, p),
{
    went_twice(a, b, c, p);
}

pub broadcast proof fn idle_then<H: Host>(a: Io<H>, b: Io<H>, c: Io<H>, p: Part)
    requires #[trigger] b.went(a, p), #[trigger] c.idle(b),
    ensures c.went(a, p),
{
    went_twice(a, b, c, p);
}

proof fn idles<H: Host>(a: Io<H>, b: Io<H>)
    requires b.follows(a), b.journal.log == a.journal.log,
    ensures b.idle(a),
{
    reveal(Io::went);
    assert forall|p: Part| #[trigger] b.went(a, p) by { went_same(a.acts(), p); }
}

pub proof fn step_went<H: Host>(a: Io<H>, b: Io<H>, l: Label, p: Part)
    requires b.follows(a), b.acts() == a.acts().push((l, a.s())), belongs(p, l), p is Load ==> gave(b.log()) == gave(a.log()),
    ensures b.went(a, p),
{
    reveal(Io::went);
    went_same(a.acts(), p);
    went_on(a.acts(), a.acts(), (l, a.s()), p);
}

pub proof fn did_went<H: Host>(a: Io<H>, b: Io<H>, l: Label, p: Part)
    requires b.did(a, l), belongs(p, l), p is Load ==> gave(b.log()) == gave(a.log()),
    ensures b.went(a, p),
{
    step_went(a, b, l, p);
}

/// Nothing was done.
pub proof fn none_went<H: Host>(a: Io<H>, b: Io<H>, p: Part)
    requires b.follows(a), b.acts() == a.acts(), p is Load ==> gave(b.log()) == gave(a.log()),
    ensures b.went(a, p),
{
    reveal(Io::went);
    went_same(a.acts(), p);
}

/// The state is what the last action left.
pub proof fn last_left<H: Host>(a: Io<H>)
    requires a.at(None), a.acts().len() > 0,
    ensures a.s() == effect(a.acts().last().1, a.acts().last().0),
{
    reveal(Io::at);
}

pub broadcast proof fn at_says<H: Host>(a: Io<H>, held: Option<Msg>)
    requires #[trigger] a.at(held),
    ensures a.c().env == a.env(), !a.c().server,
{
    reveal(Io::at);
}

/// The files and the state.
pub broadcast proof fn at_disk<H: Host>(a: Io<H>, held: Option<Msg>)
    requires #[trigger] a.at(held),
    ensures on_disk(a.env(), a.host.disk(), a.s()), tidy(a.s()),
{
    reveal(Io::at);
}

pub proof fn follows_self<H: Host>(a: Io<H>)
    ensures a.follows(a), forall|p: Part| #[trigger] a.went(a, p),
{
    reveal(Io::follows);
    reveal(Io::went);
    lemma_log_grows_refl::<P>(a.log());
    prefix_same(a.host.heard());
    prefix_same(a.acts());
}

pub broadcast proof fn same_follows<H: Host>(a: Io<H>, b: Io<H>)
    requires #[trigger] b.same(a),
    ensures
        b.idle(a), forall|held: Option<Msg>| #[trigger] b.at(held) == a.at(held),
{
    reveal(Io::at);
    reveal(Io::follows);
    follows_self(a);
    idles(a, b);
}

/// A call to the host that brings nothing in and writes nothing to the datastore.
pub broadcast proof fn same_at<H: Host>(a: Io<H>, b: Io<H>, held: Option<Msg>)
    requires #[trigger] a.at(held), b.same(a),
    ensures #[trigger] b.at(held),
{
    same_follows(a, b);
}

pub broadcast proof fn same_went<H: Host>(old: Io<H>, a: Io<H>, b: Io<H>, p: Part)
    requires #[trigger] a.went(old, p), b.same(a),
    ensures #[trigger] b.went(old, p),
{
    same_follows(a, b);
    went_twice(old, a, b, p);
}

pub broadcast group host_facts { same_at, same_went }

pub broadcast group io_facts { later, went_twice, went_follows, idle_first, idle_then, follows_keeps, blames_later, blames_host, blames_last, at_says, same_follows }

/// No accepted file names a key ID twice: tough refuses those that do.
pub open spec fn tidy(s: Client) -> bool {
    &&& (s.timestamp matches Some(d) ==> !repeats(d.sigs)) && (s.snapshot matches Some(d) ==> !repeats(d.sigs))
    &&& (s.cycle matches Some(y) ==> (y.timestamp matches Some(f) ==> !repeats(f.doc.sigs)) && (y.snapshot matches Some(f) ==> !repeats(f.doc.sigs)))
}

/// The trusted files stay as they are, and an accepted file is tidy.
pub open spec fn files_stay(s: Client, t: Client) -> bool {
    &&& t.root == s.root && t.timestamp == s.timestamp && t.snapshot == s.snapshot && t.clock == s.clock
    &&& t.cycle matches Some(z) ==> {
        &&& z.timestamp matches Some(f) ==> !repeats(f.doc.sigs) || (s.cycle matches Some(y) && y.timestamp == z.timestamp)
        &&& z.snapshot matches Some(f) ==> !repeats(f.doc.sigs) || (s.cycle matches Some(y) && y.snapshot == z.snapshot)
    }
}

impl<H: Host> Io<H> {
    pub open spec fn env(&self) -> Env { self.host.env() }
    pub open spec fn log(&self) -> Log { self.journal.log@@ }
    pub open spec fn s(&self) -> Client { state_of(self.journal.log@) }
    pub open spec fn c(&self) -> Consts { self.journal.log@.consts() }
    pub open spec fn acts(&self) -> Acts { acts_of(self.journal.log@.start(), self.log()) }

    /// The state invariant: no segment is open, the datastore holds what the log says, everything that crossed is in the
    /// log, and nothing has come in but what the record says. `held` came in and is not dealt with yet.
    #[verifier::opaque]
    pub open spec fn at(&self, held: Option<Msg>) -> bool {
        &&& self.settled()
        &&& self.journal.input@@ == plus(took(self.log()), held)
        &&& self.host.heard() == self.journal.before@ + self.journal.input@@
    }

    pub open spec fn settled(&self) -> bool {
        &&& quiet(self.journal.log@)
        &&& self.c().env == self.env() && !self.c().server && plain(self.log())
        &&& on_disk(self.env(), self.host.disk(), self.s()) && tidy(self.s())
        &&& self.journal.output@@ == gave(self.log())
        &&& self.s() == after(self.journal.log@.start(), self.acts()) && self.journal.log@.start().cycle is None
        // The host was asked for exactly the files that the log asks for: once for each such action.
        &&& self.host.requests() == self.journal.asked@ + asks_in(self.acts())
        // And it put into the caller's directories what the log says, each file once: none is left out, and none was written over unseen.
        &&& self.host.written() == self.journal.put@ + puts_in(self.acts())
    }

    /// The same client, later.
    #[verifier::opaque]
    pub open spec fn follows(&self, old: Io<H>) -> bool {
        &&& self.c() == old.c() && self.journal.log@.start() == old.journal.log@.start() && self.env() == old.env()
        &&& self.journal.before == old.journal.before && self.journal.asked == old.journal.asked && self.journal.put == old.journal.put && old.host.heard().is_prefix_of(self.host.heard())
        &&& log_grows::<P>(old.log(), self.log()) && old.acts().is_prefix_of(self.acts())
    }

    /// `l` happened.
    pub open spec fn did(&self, old: Io<H>, l: Label) -> bool {
        &&& self.follows(old) && self.s() == effect(old.s(), l) && self.acts() == old.acts().push((l, old.s()))
        &&& took(self.log()) == plus(took(old.log()), input(l)) && gave(self.log()) == gave(old.log()) + outputs(old.c(), l)
    }

    /// Nothing happened.
    pub open spec fn same(&self, old: Io<H>) -> bool { 
        self.journal == old.journal && self.env() == old.env() && self.host.disk() == old.host.disk() && self.host.heard() == old.host.heard()
            && self.host.requests() == old.host.requests() && self.host.written() == old.host.written()
    }

    /// The client did nothing since `old`.
    pub open spec fn idle(&self, old: Io<H>) -> bool {
        self.follows(old) && self.journal.log == old.journal.log && forall|p: Part| #[trigger] self.went(old, p)
    }

    /// Everything since `old` belongs to `p`. Loading gives nothing out.
    #[verifier::opaque]
    pub open spec fn went(&self, old: Io<H>, p: Part) -> bool {
        self.follows(old) && went(old.acts(), self.acts(), p) && (p is Load ==> gave(self.log()) == gave(old.log()))
    }

    /// The error tells what happened since `old`.
    #[verifier::opaque]
    pub open spec fn blames(&self, old: Io<H>, err: Error) -> bool { blames(self.env(), err, old.acts(), self.acts()) }

    /// A client that starts with what the datastore holds. `shipped`: the root files that come with the
    /// application; `lax`: whether it ever asks for expired metadata.
    pub fn new(host: H, Ghost(shipped): Ghost<Set<Bytes>>, Ghost(lax): Ghost<bool>) -> (r: Self)
        requires tidy(stored(host.env(), host.disk())),
        ensures
            r.at(None), r.host == host, r.log() == Seq::<Entry<P>>::empty(), r.s() == stored(host.env(), host.disk()),
            r.journal.log@.start() == stored(host.env(), host.disk()), r.journal.before@ == host.heard(), r.journal.asked@ == host.requests(), r.journal.put@ == host.written(), r.acts() == Seq::<(Label, Client)>::empty(), r.c() == (Consts { env: host.env(), server: false, shipped, lax }),
    {
        proof { reveal(Io::at); reveal(Io::follows); reveal(Io::went); }
        let ghost s0 = stored(host.env(), host.disk());
        let ghost c = Consts { env: host.env(), server: false, shipped, lax };
        let tracked g = GLog::<P>::new_from(s0, c);
        proof { GLog::<P>::lemma_spec_of_from(s0, Seq::<Entry<P>>::empty(), c); }
        let tracked input = IoRec::<Msg>::new();
        let tracked output = IoRec::<Msg>::new();
        let ghost before = host.heard();
        let ghost asked = host.requests();
        let ghost put = host.written();
        proof { assert(before =~= before + Seq::<Msg>::empty()); assert(asked =~= asked + Seq::<Place>::empty()); assert(put =~= put + Seq::<Put>::empty()); }
        Io { host, journal: Journal { log: Tracked(g), input: Tracked(input), output: Tracked(output), before: Ghost(before), asked: Ghost(asked), put: Ghost(put) } }
    }

    /// Records an action that changes nothing outside the client.
    pub fn record(&mut self, Ghost(l): Ghost<Label>)
        requires
            old(self).at(input(l)), guard(old(self).c(), old(self).s(), l), outputs(old(self).c(), l) == Seq::<Msg>::empty(), !(l is Ask), put_of(l) is None,
            files_stay(old(self).s(), effect(old(self).s(), l)),
        ensures
            self.at(None), self.did(*old(self), l), self.host == old(self).host, gave(self.log()) == gave(old(self).log()),
            belongs(part(l), l) ==> self.went(*old(self), part(l)), forall|p: Part| belongs(p, l) ==> #[trigger] self.went(*old(self), p),
    {
        proof { reveal(Io::at); reveal(Io::follows); reveal(Io::went); self.note(l); }
    }

    pub proof fn note(tracked &mut self, l: Label)
        requires
            old(self).at(input(l)), guard(old(self).c(), old(self).s(), l), outputs(old(self).c(), l) == Seq::<Msg>::empty(), !(l is Ask), put_of(l) is None,
            files_stay(old(self).s(), effect(old(self).s(), l)),
        ensures
            self.at(None), self.did(*old(self), l), self.host == old(self).host, gave(self.log()) == gave(old(self).log()),
            belongs(part(l), l) ==> self.went(*old(self), part(l)), forall|p: Part| belongs(p, l) ==> #[trigger] self.went(*old(self), p),
    {
        reveal(Io::at); reveal(Io::follows); reveal(Io::went);
        follows_self(*self);
        let g0 = self.journal.log@;
        assert(on_disk(self.env(), self.host.disk(), effect(self.s(), l)) && tidy(effect(self.s(), l)));
        grant(self.journal.log.borrow_mut(), l);
        settle(self.journal.log.borrow_mut(), g0, l);
        prefix_push(acts_of(g0.start(), g0@), (l, state_of(g0)));
        assert(gave(self.log()) =~= gave(g0@));
        assert forall|p: Part| belongs(p, l) implies #[trigger] self.went(*old(self), p) by {
            went_same(old(self).acts(), p);
            went_on(old(self).acts(), old(self).acts(), (l, old(self).s()), p);
        }
    }

    /// Asks for the file at `url`. If the request fails, that is the answer.
    pub fn fetch(&mut self, url: &H::Url, Ghost(w): Ghost<Want>) -> (r: core::result::Result<H::Stream, TransportErrorKind>)
        requires old(self).at(None), guard(old(self).c(), old(self).s(), Label::Ask(w, url@)), H::as_joined(*url),
        ensures
            self.at(None), self.follows(*old(self)), gave(self.log()) == gave(old(self).log()),
            ({
                let (ask, s1) = (Label::Ask(w, url@), effect(old(self).s(), Label::Ask(w, url@)));
                match r {
                    Ok(stream) => stream@ == Seq::<u8>::empty() && self.did(*old(self), ask) && self.s() == s1
                        && H::under_way(stream) && asked_at(self.acts(), H::request_of(stream), w),
                    Err(k) => self.s() == effect(s1, Label::NoFile(w, false, trouble(k)))
                        && self.acts() == old(self).acts().push((ask, old(self).s())).push((Label::NoFile(w, false, trouble(k)), s1)),
                }
            }),
    {
        let ghost l = Label::Ask(w, url@);
        let ghost g0 = self.journal.log@;
        proof { reveal(Io::at); reveal(Io::follows); reveal(Io::went); follows_self(*self); grant(self.journal.log.borrow_mut(), l); }
        let r = self.host.fetch(url, Tracked(self.journal.log.borrow()));
        proof {
            projections(g0.start(), g0@, opener(l));
            settle(self.journal.log.borrow_mut(), g0, l);
            assert(self.host.requests() =~= self.journal.asked@ + asks_in(acts_of(g0.start(), g0@)).push(url@));
            prefix_push(acts_of(g0.start(), g0@), (l, state_of(g0)));
            assert(gave(self.log()) =~= gave(g0@));
        }
        match r {
            Ok(stream) => Ok(stream),
            Err(k) => {
                let ghost m = Msg::Failed(false, trouble(k));
                proof {
                    prefix_push(old(self).host.heard(), m);
                    prefix_same(self.acts());
                    lemma_log_grows_refl::<P>(self.log());
                }
                let ghost mid = *self;
                self.receive(Ghost(m));
                self.record(Ghost(Label::NoFile(w, false, trouble(k))));
                proof { lemma_log_grows_trans::<P>(g0@, mid.log(), self.log()); prefix_later(old(self).acts(), mid.acts(), self.acts()); }
                Err(k)
            }
        }
    }

    /// The next part of a download. Its end is the arrival of the file.
    pub fn next(&mut self, stream: &mut H::Stream, Ghost(want): Ghost<Want>) -> (r: Option<core::result::Result<Vec<u8>, TransportErrorKind>>)
        requires
            old(self).at(None), old(self).s().cycle matches Some(y) && asked(y, want) && old(stream)@.len() <= limit(y, want),
            H::under_way(*old(stream)), asked_at(old(self).acts(), H::request_of(*old(stream)), want),
        ensures
            self.idle(*old(self)), H::request_of(*stream) == H::request_of(*old(stream)), r matches Some(Ok(_)) ==> H::under_way(*stream),
            match r {
                Some(Ok(b)) => stream@ == old(stream)@ + b@ && b@.len() > 0 && self.at(None),
                Some(Err(k)) => self.at(Some(Msg::Failed(true, trouble(k)))),
                None => stream@ == old(stream)@ && self.at(Some(Msg::Data(stream@))),
            },
    {
        proof { reveal(Io::at); reveal(Io::follows); reveal(Io::went); follows_self(*self); }
        let r = self.host.next(stream, Ghost(want), Tracked(self.journal.log.borrow()));
        match &r {
            Some(Ok(_)) => {}
            Some(Err(k)) => { self.receive(Ghost(Msg::Failed(true, trouble(*k)))); }
            None => { self.receive(Ghost(Msg::Data(stream@))); }
        }
        proof { idles(*old(self), *self); }
        r
    }

    /// Takes no more of a download.
    pub fn stop(&mut self, stream: &mut H::Stream, Ghost(want): Ghost<Want>)
        requires
            old(self).at(None), old(self).s().cycle matches Some(y) && asked(y, want), H::under_way(*old(stream)),
            asked_at(old(self).acts(), H::request_of(*old(stream)), want),
        ensures
            self.idle(*old(self)),
            stream@ == old(stream)@, self.at(Some(Msg::Part(stream@))),
    {
        proof { reveal(Io::at); reveal(Io::follows); reveal(Io::went); follows_self(*self); }
        self.host.stop(stream, Ghost(want), Tracked(self.journal.log.borrow()));
        self.receive(Ghost(Msg::Part(stream@)));
        proof { idles(*old(self), *self); }
    }

    /// Reads the clock.
    pub fn now(&mut self) -> (r: Timestamp)
        requires old(self).at(None),
        ensures
            self.at(Some(Msg::Now(r as int))), self.idle(*old(self)), self.host.disk() == old(self).host.disk(),
    {
        proof { reveal(Io::at); reveal(Io::follows); reveal(Io::went); follows_self(*self); }
        let r = self.host.now();
        self.receive(Ghost(Msg::Now(r as int)));
        proof { idles(*old(self), *self); }
        r
    }

    fn receive(&mut self, Ghost(m): Ghost<Msg>)
        requires
            old(self).settled(), old(self).journal.input@@ == took(old(self).log()),
            old(self).host.heard() == (old(self).journal.before@ + took(old(self).log())).push(m),
        ensures
            self.at(Some(m)), self.host == old(self).host, self.journal.log == old(self).journal.log,
            self.journal.output == old(self).journal.output, self.journal.before == old(self).journal.before, self.journal.asked == old(self).journal.asked, self.journal.put == old(self).journal.put,
            old(self).host.heard() == (old(self).journal.before@ + took(old(self).log())).push(m),
            (old(self).journal.before@ + took(old(self).log())).is_prefix_of(self.host.heard()),
    {
        proof {
            reveal(Io::at); reveal(Io::follows); reveal(Io::went);
            let input = took(self.log());
            prefix_push(self.journal.before@ + input, m);
            self.journal.input.borrow_mut().cross(seq![m]);
            assert(self.journal.input@@ =~= input.push(m));
            assert(self.host.heard() =~= self.journal.before@ + input.push(m));
        }
    }

    /// The file that came in is refused, and `err` says why.
    pub fn refuse(&mut self, Ghost(w): Ghost<Want>, Ghost(bytes): Ghost<Bytes>, Ghost(why): Ghost<Reason>, err: Error) -> (r: Error)
        requires
            old(self).at(Some(Msg::Data(bytes))), old(self).s().cycle matches Some(y) && asked(y, w),
            faulty(old(self).env(), old(self).s(), w, bytes, why), tells(old(self).env(), err, Label::Discard(w, bytes, why), old(self).s()),
            w is Target ==> waits_not(old(self).s()),
        ensures
            r == err, self.at(None), self.did(*old(self), Label::Discard(w, bytes, why)), gave(self.log()) == gave(old(self).log()),
            self.blames(*old(self), err), self.went(*old(self), part_of(w)),
            self.s() == without(old(self).s(), w),
    {
        proof { reveal(Io::at); reveal(Io::blames); }
        self.record(Ghost(Label::Discard(w, bytes, why)));
        err
    }

    /// Writes a file that is not part of the trusted state: an accepted targets file.
    pub fn store_other(&mut self, file: &str, bytes: Vec<u8>) -> (r: core::result::Result<(), ()>)
        requires
            old(self).at(None), !kept_file(file@),
            targets_of(old(self).env(), bytes@) matches Some(d) && accepted_file(old(self).env(), old(self).s(), file@, d),
        ensures self.at(None), self.idle(*old(self)), r is Err ==> self.env().fails.contains(Call::Write),
    {
        proof {
            reveal(Io::at); reveal(Io::follows); reveal(Io::went);
            follows_self(*self);
            assert(stored(self.env(), self.host.disk().insert(file@, bytes@)) == stored(self.env(), self.host.disk()));
        }
        let r = self.host.replace(file, bytes, Tracked(self.journal.log.borrow()));
        proof { idles(*old(self), *self); }
        r
    }

    /// Writes a trusted file; `l` is the action that makes it trusted. What `l` consumes is still held if it did not happen.
    pub fn store(&mut self, file: &str, bytes: Vec<u8>, Ghost(l): Ghost<Label>) -> (r: core::result::Result<(), ()>)
        requires
            old(self).at(input(l)), guard(old(self).c(), old(self).s(), l), outputs(old(self).c(), l) == Seq::<Msg>::empty(), kept_file(file@), !(l is Ask), put_of(l) is None,
            on_disk(old(self).env(), old(self).host.disk().insert(file@, bytes@), effect(old(self).s(), l)), tidy(effect(old(self).s(), l)),
        ensures
            self.follows(*old(self)), r is Ok ==> self.did(*old(self), l) && self.at(None), r is Err ==> self.env().fails.contains(Call::Write),
            self.did(*old(self), l) && self.at(None) || self.same(*old(self)) && self.at(input(l)), gave(self.log()) == gave(old(self).log()),
    {
        proof { reveal(Io::at); reveal(Io::follows); reveal(Io::went); }
        let ghost disk0 = self.host.disk();
        let ghost g0 = self.journal.log@;
        let tracked point = self.journal.log.borrow().checkpoint();
        proof { grant(self.journal.log.borrow_mut(), l); }
        let r = self.host.replace(file, bytes, Tracked(self.journal.log.borrow()));
        proof { self.close_or_undo(point, g0, disk0, l, r is Ok); follows_self(*old(self)); prefix_push(old(self).acts(), (l, old(self).s())); }
        r
    }

    /// Deletes a trusted file.
    pub fn unstore(&mut self, file: &str, Ghost(l): Ghost<Label>) -> (r: core::result::Result<(), ()>)
        requires
            old(self).at(None), guard(old(self).c(), old(self).s(), l), outputs(old(self).c(), l) == Seq::<Msg>::empty(), input(l) is None, !(l is Ask), put_of(l) is None,
            on_disk(old(self).env(), old(self).host.disk().remove(file@), effect(old(self).s(), l)), tidy(effect(old(self).s(), l)),
        ensures
            self.at(None), self.follows(*old(self)), r is Ok ==> self.did(*old(self), l), r is Err ==> self.env().fails.contains(Call::Delete),
            self.did(*old(self), l) || self.same(*old(self)), gave(self.log()) == gave(old(self).log()),
    {
        proof { reveal(Io::at); reveal(Io::follows); reveal(Io::went); }
        let ghost disk0 = self.host.disk();
        let ghost g0 = self.journal.log@;
        let tracked point = self.journal.log.borrow().checkpoint();
        proof { grant(self.journal.log.borrow_mut(), l); }
        let r = self.host.remove(file, Tracked(self.journal.log.borrow()));
        proof { self.close_or_undo(point, g0, disk0, l, r is Ok); follows_self(*old(self)); prefix_push(old(self).acts(), (l, old(self).s())); }
        r
    }

    /// After a write: the action happened if the file changed. If it did not, the open segment is taken back.
    proof fn close_or_undo(tracked &mut self, tracked point: crate::protocol::ghost_log_handle::Checkpoint<P>, g0: GLog<P>, disk0: Map<Name, Bytes>, l: Label, done: bool)
        requires
            granted(g0, old(self).journal.log@, l), point.handle() == g0, !g0.consts().server, guard(g0.consts(), state_of(g0), l),
            outputs(g0.consts(), l) == Seq::<Msg>::empty(),
            old(self).c().env == old(self).env(), plain(g0@),
            on_disk(old(self).env(), disk0, state_of(g0)), tidy(state_of(g0)), tidy(effect(state_of(g0), l)),
            old(self).journal.input@@ == plus(took(g0@), input(l)), old(self).journal.output@@ == gave(g0@),
            old(self).host.heard() == old(self).journal.before@ + old(self).journal.input@@, state_of(g0) == after(g0.start(), acts_of(g0.start(), g0@)),
            old(self).host.requests() == old(self).journal.asked@ + asks_in(acts_of(g0.start(), g0@)), g0.start().cycle is None, !(l is Ask),
            old(self).host.written() == old(self).journal.put@ + puts_in(acts_of(g0.start(), g0@)), put_of(l) is None,
            done ==> on_disk(old(self).env(), old(self).host.disk(), effect(state_of(g0), l)),
            old(self).host.disk() == disk0 || on_disk(old(self).env(), old(self).host.disk(), effect(state_of(g0), l)),
        ensures
            self.host == old(self).host, self.journal.before == old(self).journal.before, self.journal.asked == old(self).journal.asked, self.journal.put == old(self).journal.put,
            self.journal.input == old(self).journal.input, self.journal.output == old(self).journal.output,
            done || self.host.disk() != disk0 ==> acted(g0, self.journal.log@, l) && self.at(None), gave(self.log()) == gave(g0@),
            !done && self.host.disk() == disk0 ==> self.journal.log@ == g0 && self.at(input(l)),
    {
        reveal(Io::at); reveal(Io::follows); reveal(Io::went);
        if done || self.host.disk() != disk0 {
            settle(self.journal.log.borrow_mut(), g0, l);
            assert(gave(self.log()) =~= gave(g0@));
        } else {
            assert(g0@.is_prefix_of(self.log())) by { assert(g0@ =~= self.log().subrange(0, g0@.len() as int)); }
            self.journal.log.borrow_mut().rollback(point);
        }
    }

    /// Hands an answer to the caller: a target it has read, or that there is none.
    pub fn answer(&mut self, Ghost(l): Ghost<Label>, Ghost(m): Ghost<Msg>)
        requires
            old(self).at(input(l)), guard(old(self).c(), old(self).s(), l), outputs(old(self).c(), l) == seq![m], put_of(l) is None,
            effect(old(self).s(), l) == old(self).s(),
        ensures self.at(None), self.did(*old(self), l), self.host == old(self).host,
    {
        proof {
            reveal(Io::at); reveal(Io::follows); reveal(Io::went);
            follows_self(*self);
            let g0 = self.journal.log@;
            grant(self.journal.log.borrow_mut(), l);
            settle(self.journal.log.borrow_mut(), g0, l);
            prefix_push(acts_of(g0.start(), g0@), (l, state_of(g0)));
            self.journal.output.borrow_mut().cross(seq![m]);
        }
    }

    /// Takes the open segment back.
    proof fn undo(tracked &mut self, tracked point: crate::protocol::ghost_log_handle::Checkpoint<P>, g0: GLog<P>, l: Label)
        requires granted(g0, old(self).journal.log@, l), point.handle() == g0,
        ensures
            self.host == old(self).host, self.journal.log@ == g0, self.journal.before == old(self).journal.before, self.journal.asked == old(self).journal.asked, self.journal.put == old(self).journal.put,
            self.journal.input == old(self).journal.input, self.journal.output == old(self).journal.output,
    {
        assert(g0@.is_prefix_of(self.log())) by { assert(g0@ =~= self.log().subrange(0, g0@.len() as int)); }
        self.journal.log.borrow_mut().rollback(point);
    }

    /// Puts a target that came in at its place in the caller's directory `way.out`.
    pub fn persist(&mut self, temp: H::Temp, path: &H::Path, Ghost(way): Ghost<Way<H::Path>>, Ghost(name): Ghost<TName>, Ghost(i): Ghost<Info>, Ghost(file): Ghost<Name>)
        -> (r: core::result::Result<(), ()>)
        requires
            old(self).at(Some(Msg::Data(temp@))), guard(old(self).c(), old(self).s(), Label::Save(name, i, way.out@, file, temp@)), waits_not(old(self).s()),
            path@ == way.out@.push(file), H::joined(way.out, file, *path), H::parent_of(*path, way.parent), H::leads_to(way.parent, way.real),
            H::leads_to(way.out, way.real_out), H::inside(way.real, way.real_out), H::is_there(way.real_out), H::named(way.out), H::lies_in(temp, way.real),
        ensures
            self.at(None), self.follows(*old(self)), self.s() == old(self).s(),
            match r {
                Ok(_) => self.did(*old(self), Label::Save(name, i, way.out@, file, temp@)),
                Err(_) => gave(self.log()) == gave(old(self).log()) && self.env().fails.contains(Call::Persist)
                    && self.acts() == old(self).acts().push((Label::Discard(Want::Target(name, i), temp@, Reason::Host(Call::Persist)), old(self).s())),
            },
    {
        let ghost bytes = temp@;
        let ghost dir = way.out@;
        let ghost l = Label::Save(name, i, dir, file, bytes);
        let ghost g0 = self.journal.log@;
        let tracked point = self.journal.log.borrow().checkpoint();
        proof { reveal(Io::at); reveal(Io::follows); reveal(Io::went); follows_self(*self); grant(self.journal.log.borrow_mut(), l); }
        let r = self.host.persist(temp, path, Ghost(way), Tracked(self.journal.log.borrow()));
        if r.is_ok() {
            proof {
                settle(self.journal.log.borrow_mut(), g0, l);
                prefix_push(acts_of(g0.start(), g0@), (l, state_of(g0)));
                self.journal.output.borrow_mut().cross(seq![Msg::Saved(name, dir, file, bytes)]);
                assert(self.host.written() =~= self.journal.put@ + puts_in(self.acts()));
            }
        } else {
            proof { self.undo(point, g0, l); }
            let _ = self.refuse(Ghost(Want::Target(name, i)), Ghost(bytes), Ghost(Reason::Host(Call::Persist)), Error::NamedTempFilePersist);
        }
        r
    }

    /// Writes a copy of a metadata file into the caller's directory `dir`.
    pub fn write_out(&mut self, path: &H::Path, bytes: &Vec<u8>, Ghost(k): Ghost<Kind>, Ghost(at): Ghost<H::Path>, Ghost(file): Ghost<Name>)
        -> (r: core::result::Result<(), ()>)
        requires old(self).at(None), guard(old(self).c(), old(self).s(), Label::Copied(k, at@, file, bytes@)), path@ == at@.push(file), H::joined(at, file, *path), H::is_there(at), H::named(at),
        ensures
            self.at(None), self.follows(*old(self)), self.s() == old(self).s(),
            match r {
                Ok(_) => self.did(*old(self), Label::Copied(k, at@, file, bytes@)),
                Err(_) => self.did(*old(self), Label::Torn(k, at@, file)) && gave(self.log()) == gave(old(self).log()),
            },
    {
        let ghost dir = at@;
        let ghost l = Label::Copied(k, dir, file, bytes@);
        let ghost g0 = self.journal.log@;
        let tracked point = self.journal.log.borrow().checkpoint();
        proof { reveal(Io::at); reveal(Io::follows); reveal(Io::went); follows_self(*self); grant(self.journal.log.borrow_mut(), l); }
        let r = self.host.write_file(path, bytes, Ghost(at), Tracked(self.journal.log.borrow()));
        if r.is_ok() {
            proof {
                settle(self.journal.log.borrow_mut(), g0, l);
                prefix_push(acts_of(g0.start(), g0@), (l, state_of(g0)));
                self.journal.output.borrow_mut().cross(seq![Msg::Copy(k, dir, file, bytes@)]);
                assert(self.host.written() =~= self.journal.put@ + puts_in(self.acts()));
            }
        } else {
            proof {
                let t = Label::Torn(k, dir, file);
                self.undo(point, g0, l);
                let (c, s) = (self.journal.log@.consts(), state_of(self.journal.log@));
                assert(copy_ok(c.env, s, k, file, bytes@));
                assert(guard(c, s, t) == (c.env.fails.contains(Call::WriteFile) && exists|b: Bytes| copy_ok(c.env, s, t->Torn_0, t->Torn_2, b)));
                grant(self.journal.log.borrow_mut(), t);
                settle(self.journal.log.borrow_mut(), g0, t);
                prefix_push(acts_of(g0.start(), g0@), (t, state_of(g0)));
                assert(gave(self.log()) =~= gave(g0@));
                assert(self.host.written() =~= self.journal.put@ + puts_in(self.acts()));
            }
        }
        r
    }
}

} // verus!
