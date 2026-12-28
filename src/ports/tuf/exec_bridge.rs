//! The top theorem. The client's log and the log of a publisher that handed out exactly what the client took in, files and times
//! are the two nodes of a run; the framework's run theorem makes a behavior of the system of them, and that is safe.
use vstd::prelude::*;
use crate::protocol::ghost_log_core::*;
use crate::protocol::ghost_log_local::*;
use crate::protocol::ghost_log_handle::GLog;
use crate::protocol::ghost_log_node::Perm;
use crate::protocol::ghost_log_compose::*;
use crate::protocol::ghost_log_exec as gx;
use crate::protocol::ghost_log_exec::{ExecBridge, NodeRun, theorem_exec_run};
use crate::protocol::ghost_log_run::RunProtocol;
use crate::protocol::Tuf::*;
use crate::protocol::Tuf::client::*;
use crate::protocol::Tuf::dist::*;
use crate::protocol::Tuf::safety::*;
use super::client::*;
use super::coupling::*;
use super::given::{Acts, asks_in, puts_in};
use super::host::*;

verus! {

/// The log sends `m` to node `to`.
pub open spec fn put(l: Log, to: int, m: Msg) -> bool { exists|t: int| 0 <= t < l.len() && #[trigger] l[t] == Entry::<P>::Send(to, m) }

/// `x` is the receipt of a file that came in.
pub open spec fn came_in(l: Log, x: Entry<P>) -> bool { exists|u: int| 0 <= u < took(l).len() && x == Entry::<P>::Recv(1, #[trigger] took(l)[u]) }

/// A publisher that hands out these files and times, one after the other.
proof fn publisher(inputs: Seq<Msg>, c: Consts) -> (tracked g: GLog<P>)
    requires c.server,
    ensures
        quiet(g), g.start() == blank(), g.consts() == c, state_of(g) == blank(),
        forall|u: int| 0 <= u < inputs.len() ==> put(g@, 0, #[trigger] inputs[u]),
        forall|t: int| 0 <= t < g@.len() ==> !((#[trigger] g@[t]) is Recv), one_way(g@, true),
    decreases inputs.len(),
{
    if inputs.len() == 0 {
        GLog::<P>::lemma_spec_of_from(blank(), Seq::<Entry<P>>::empty(), c);
        GLog::<P>::new_from(blank(), c)
    } else {
        let rest = inputs.drop_last();
        let m = inputs.last();
        let tracked mut g = publisher(rest, c);
        let l0 = g@;
        let label = Label::Publish(inputs.last());
        let sends = seq![m];
        g.open_with(Entry::<P>::Tick, Perm::<P> { label, post: blank(), sends }, seq![]);
        let l1 = g@;
        lemma_last_boundary_push_non_close::<P>(l0, Entry::<P>::Tick);
        lemma_sends_between_push_non_send::<P>(l0, Entry::<P>::Tick, last_boundary::<P>(l0));
        assert(sends_between::<P>(l0, l0.len() as int, l0.len() as int) =~= seq![]);
        assert(sends.take(0) =~= seq![]);
        g.send(0, m);
        let l2 = g@;
        lemma_last_boundary_push_non_close::<P>(l1, Entry::<P>::Send(0, m));
        lemma_sends_between_push_send::<P>(l1, 0, m, last_boundary::<P>(l1));
        assert(seg_sends::<P>(l2) =~= sends);
        g.close_done();
        let l3 = g@;
        lemma_replay_from_push_passive::<P>(blank(), l0, Entry::<P>::Tick);
        lemma_replay_from_push_passive::<P>(blank(), l1, Entry::<P>::Send(0, m));
        lemma_replay_from_push_passive::<P>(blank(), l2, Entry::<P>::Close(label));
        assert forall|u: int| 0 <= u < inputs.len() implies put(l3, 0, #[trigger] inputs[u]) by {
            if u < rest.len() {
                assert(rest[u] == inputs[u]);
                let t = choose|t: int| 0 <= t < l0.len() && #[trigger] l0[t] == Entry::<P>::Send(0, rest[u]);
                assert(l3[t] == l0[t]);
            } else {
                assert(l3[l1.len() as int] == Entry::<P>::Send(0, m));
            }
        }
        assert forall|t: int| 0 <= t < l3.len() implies !((#[trigger] l3[t]) is Recv) by {
            if t < l0.len() { assert(l3[t] == l0[t]); }
        }
        assert forall|t: int| 0 <= t < l3.len() implies match #[trigger] l3[t] {
            Entry::Send(to, _) => to == 0, Entry::Close(label) => label is Publish, _ => true } by {
            if t < l0.len() { assert(l3[t] == l0[t]); }
        }
        g
    }
}

/// The publisher sends to the client and publishes only; the client sends to the publisher and never publishes.
pub open spec fn one_way(l: Log, publisher: bool) -> bool {
    forall|t: int| 0 <= t < l.len() ==> match #[trigger] l[t] {
        Entry::Send(to, _) => to == if publisher { 0int } else { 1int }, Entry::Close(label) => (label is Publish) == publisher, _ => true }
}

proof fn quiet_cert(tracked g: &GLog<P>, publisher: bool)
    requires quiet(*g), one_way(g@, publisher),
    ensures node_cert_from::<P>(g.start(), g@, g.consts()),
{
    g.lemma_ok();
    let l = g@;
    assert forall|i: int, j: int| #![auto] adjacent_boundaries::<P>(l, i, j) implies segment_routed::<P>(l, i, j) by {
        assert(l[j - 1] is Close);
    }
}

proof fn plain_prefix(l: Log)
    requires plain(l), l.len() > 0,
    ensures plain(l.drop_last()),
{
    let d = l.drop_last();
    assert forall|t: int| 0 <= t < d.len() && #[trigger] starts(d, t) implies is_opener::<P>(d[t]) by {
        assert(d[t] == l[t] && (t > 0 ==> d[t - 1] == l[t - 1]));
        assert(starts(l, t));
    }
    assert forall|t: int| 0 <= t < d.len() implies #[trigger] d[t] == l[t] by {}
}

/// What went out is in the log, and what the log takes in had come in.
proof fn crossed_in_log(l: Log)
    requires plain(l),
    ensures
        forall|u: int| 0 <= u < gave(l).len() ==> put(l, 1, #[trigger] gave(l)[u]),
        forall|t: int| 0 <= t < l.len() && (#[trigger] l[t]) is Recv ==> came_in(l, l[t]),
        forall|u: int| 0 <= u < took(l).len() ==> incoming(#[trigger] took(l)[u]),
    decreases l.len(),
{
    if l.len() > 0 {
        let d = l.drop_last();
        plain_prefix(l);
        crossed_in_log(d);
        let last = l.len() - 1;
        assert(l.last() == l[last]);
        assert forall|u: int| 0 <= u < gave(l).len() implies put(l, 1, #[trigger] gave(l)[u]) by {
            if u < gave(d).len() {
                assert(gave(l)[u] == gave(d)[u]);
                put_stays(d, l, 1, gave(d)[u]);
            } else { assert(l[last] == Entry::<P>::Send(1, gave(l)[u])); }
        }
        assert forall|u: int| 0 <= u < took(l).len() implies incoming(#[trigger] took(l)[u]) by {
            if u < took(d).len() { assert(took(l)[u] == took(d)[u]); } else { assert(l[last] is Recv); }
        }
        assert forall|t: int| 0 <= t < l.len() && (#[trigger] l[t]) is Recv implies came_in(l, l[t]) by {
            if t < last {
                assert(d[t] == l[t]);
                let u = choose|u: int| 0 <= u < took(d).len() && d[t] == Entry::<P>::Recv(1, #[trigger] took(d)[u]);
                assert(took(l)[u] == took(d)[u]);
            } else {
                assert(took(l)[took(l).len() - 1] == l[t]->Recv_1);
            }
        }
    }
}

proof fn put_stays(d: Log, l: Log, to: int, m: Msg)
    requires put(d, to, m), d == l.drop_last(), l.len() > 0,
    ensures put(l, to, m),
{
    let t = choose|t: int| 0 <= t < d.len() && #[trigger] d[t] == Entry::<P>::Send(to, m);
    assert(l[t] == d[t]);
}

/// The run of one node as one call.
pub open spec fn one_call(l: Log, sent: Seq<Msg>, recvd: Seq<Msg>, at: int) -> NodeRun<P, Msg> {
    NodeRun { logs: seq![seq![], l], sent: seq![seq![], sent], recvd: seq![seq![], recvd], ts: seq![at], te: seq![at] }
}

pub open spec fn both(client: Log, server: Log, inputs: Seq<Msg>, given: Seq<Msg>) -> Seq<NodeRun<P, Msg>> {
    seq![one_call(client, given, inputs, 1), one_call(server, inputs, seq![], 0)]
}

proof fn node_fine(cfg: Cfg, i: int, l: Log, sent: Seq<Msg>, recvd: Seq<Msg>, at: int)
    requires
        forall|u: int| 0 <= u < sent.len() ==> Wire.recorded(cfg, i, l, #[trigger] sent[u]),
        gx::recvs_read::<P, Wire>(Wire, cfg, i, l, recvd),
    ensures gx::node_ok::<P, Wire>(Wire, cfg, i, one_call(l, sent, recvd, at)), gx::timing_ok(one_call(l, sent, recvd, at)),
{
    let r = one_call(l, sent, recvd, at);
    let none = Seq::<Msg>::empty();
    let empty = Seq::<Entry<P>>::empty();
    assert(gx::ncalls(r) == 1);
    assert forall|c: int| 0 <= c < 1 implies #[trigger] gx::call_ok(r, c) by {
        assert(l.take(0) =~= empty);
        assert(empty.is_prefix_of(l)) by { assert(l.subrange(0, 0) =~= empty); }
        assert(sent.take(0) =~= none);
        assert(recvd.take(0) =~= none);
    }
    assert forall|c: int| 0 <= c <= 1 implies #[trigger] gx::bound_ok::<P, Wire>(Wire, cfg, i, r, c) by {
        if c == 0 { assert(r.logs[0] == empty); assert(r.sent[0] == none); } else { assert(r.logs[1] == l); assert(r.sent[1] == sent); assert(r.recvd[1] == recvd); }
    }
}

/// The world after `k` steps has handed out what the client's log gives out up to there, and has done what the log does; and what
/// was done accounts for what came in.
#[verifier::spinoff_prover]
proof fn world_so_far(cfg: Cfg, logs: Seq<Log>, s: Seq<int>, k: int)
    requires certs_ok::<P>(cfg, logs), sched_ok::<P>(cfg, logs, s), causal::<P>(cfg, logs, s), 0 <= k <= s.len(), plain(logs[0]),
    ensures ({
        let w = ds_at::<P>(cfg, logs, s, k);
        let l = logs[0].take(seg_lo::<P>(logs[0], count(s, 0, k)));
        msgs(w.out) =~= gave(l) && w.acts =~= acts_of(cfg.stored, l) && inputs_in(w.acts) =~= took(l)
    }),
    decreases k,
{
    hide(guard);
    hide(effect);
    let l = logs[0];
    theorem_compose::<P>(cfg, logs, s);
    lemma_boundaries_basic::<P>(l);
    if k == 0 {
        assert(l.take(0) =~= seq![]);
    } else {
        world_so_far(cfg, logs, s, k - 1);
        let w0 = ds_at::<P>(cfg, logs, s, k - 1);
        let w = ds_at::<P>(cfg, logs, s, k);
        let i = s[k - 1];
        assert(0 <= i < 2);
        if i == 0 {
            let c = count(s, 0, k - 1);
            lemma_count_nonneg(s, 0, k - 1);
            assert(count(s, 0, k) == c + 1);
            assert(node_cert_from::<P>(P::init_of(cfg, 0), logs[0], P::consts(cfg, 0)));
            lemma_seg_facts::<P>(cfg.stored, l, client_consts(cfg), c);
            let (lo, hi) = (seg_lo::<P>(l, c), seg_hi::<P>(l, c));
            let label = seg_label::<P>(l, c);
            gave_segment(l, lo, hi);
            let new = handed(label, client_consts(cfg), w0.client);
            assert(msgs(new) =~= outputs(client_consts(cfg), label));
            assert(msgs(w.out) =~= msgs(w0.out) + msgs(new));
            took_segment(cfg, l, c);
            assert(ds_props::<P>(cfg, logs, s, k - 1, w0));
            assert(P::node_of(w0, 0) == w0.client && P::init_of(cfg, 0) == cfg.stored);
            lemma_boundaries_adjacent::<P>(l, c);
            acts_segment(cfg.stored, l, lo, hi);
            assert(w.acts == w0.acts.push((label, w0.client)));
            assert(w.acts.drop_last() =~= w0.acts);
        } else {
            assert(count(s, 0, k) == count(s, 0, k - 1));
        }
    }
}

pub open spec fn msgs(out: Seq<(Msg, Client)>) -> Seq<Msg> { out.map_values(|x: (Msg, Client)| x.0) }

/// What the actions took in, in order.
pub open spec fn inputs_in(acts: Acts) -> Seq<Msg>
    decreases acts.len(),
{
    if acts.len() == 0 { seq![] } else { plus(inputs_in(acts.drop_last()), input(acts.last().0)) }
}

/// Up to its Close, a segment is no action.
proof fn acts_inside(start: Client, l: Log, lo: int, t: int)
    requires 0 <= lo <= t <= l.len(), is_boundary::<P>(l, lo), plain(l), forall|k: int| lo <= k < t ==> !is_close::<P>(#[trigger] l[k]),
    ensures last_boundary::<P>(l.take(t)) == lo, acts_of(start, l.take(t)) == acts_of(start, l.take(lo)),
    decreases t - lo,
{
    if t == lo {
        if lo > 0 { assert(!is_mark::<P>(l[lo - 1])); assert(l.take(lo).last() == l[lo - 1]); }
    } else {
        acts_inside(start, l, lo, t - 1);
        assert(!is_mark::<P>(l[t - 1]) && !is_close::<P>(l[t - 1]));
        assert(l.take(t) =~= l.take(t - 1).push(l[t - 1]));
        lemma_last_boundary_push_non_close::<P>(l.take(t - 1), l[t - 1]);
        assert(l.take(t).drop_last() =~= l.take(t - 1));
    }
}

/// A segment is one action, taken in the state before it.
proof fn acts_segment(start: Client, l: Log, lo: int, hi: int)
    requires adjacent_boundaries::<P>(l, lo, hi), plain(l), 0 <= lo,
    ensures acts_of(start, l.take(hi)) == acts_of(start, l.take(lo)).push((close_label::<P>(l[hi - 1]), replay_from::<P>(start, l.take(lo)))),
{
    acts_inside(start, l, lo, hi - 1);
    assert(l.take(hi).drop_last() =~= l.take(hi - 1));
    assert(l.take(hi).last() == l[hi - 1]);
    assert(l.take(hi).take(lo) =~= l.take(lo));
}

proof fn gave_segment(l: Log, lo: int, hi: int)
    requires 0 <= lo <= hi <= l.len(),
    ensures gave(l.take(hi)) =~= gave(l.take(lo)) + sends_between::<P>(l, lo, hi),
    decreases hi - lo,
{
    if lo < hi {
        gave_segment(l, lo, hi - 1);
        assert(l.take(hi).drop_last() =~= l.take(hi - 1));
        assert(l.take(hi).last() == l[hi - 1]);
    }
}

/// A segment takes in what its label consumes: its opener is its first entry and its only receipt.
proof fn took_segment(cfg: Cfg, l: Log, k: int)
    requires node_cert_from::<P>(cfg.stored, l, client_consts(cfg)), 0 <= k < nsegs::<P>(l), plain(l),
    ensures took(l.take(seg_hi::<P>(l, k))) =~= took(l.take(seg_lo::<P>(l, k)))
        + (match input(seg_label::<P>(l, k)) { Some(m) => seq![m], None => Seq::<Msg>::empty() }),
{
    hide(guard);
    hide(effect);
    lemma_seg_facts::<P>(cfg.stored, l, client_consts(cfg), k);
    lemma_boundaries_adjacent::<P>(l, k);
    let (lo, hi) = (seg_lo::<P>(l, k), seg_hi::<P>(l, k));
    let q = gx::trig_pos::<P>(l, k);
    gx::lemma_opener_pos::<P>(l, hi - 1);
    assert(is_opener::<P>(l[lo])) by { assert(starts(l, lo)) by { if lo > 0 { assert(is_boundary::<P>(l, lo)); assert(!is_mark::<P>(l[lo - 1])); } } }
    assert forall|t: int| lo < t < hi implies !is_opener::<P>(#[trigger] l[t]) by {
        if is_opener::<P>(l[t]) { assert(is_boundary::<P>(l, t)); assert(!is_mark::<P>(l[t - 1])); assert(is_close::<P>(l[t - 1])); }
    }
    first_opener(l, lo, hi - 1);
    assert(q == lo);
    took_one(l, lo, hi);
}

proof fn first_opener(l: Log, lo: int, upto: int)
    requires 0 <= lo < upto <= l.len(), is_opener::<P>(l[lo]), forall|t: int| lo < t < upto ==> !is_opener::<P>(#[trigger] l[t]),
    ensures gx::opener_pos::<P>(l, upto) == lo,
    decreases upto - lo,
{
    if upto - 1 > lo { first_opener(l, lo, upto - 1); }
}

proof fn took_one(l: Log, lo: int, hi: int)
    requires 0 <= lo < hi <= l.len(), forall|t: int| lo < t < hi ==> !is_opener::<P>(#[trigger] l[t]),
    ensures took(l.take(hi)) =~= took(l.take(lo)) + (match l[lo] { Entry::Recv(_, m) => seq![m], _ => Seq::<Msg>::empty() }),
    decreases hi - lo,
{
    assert(l.take(hi).drop_last() =~= l.take(hi - 1));
    assert(l.take(hi).last() == l[hi - 1]);
    if hi - 1 > lo { took_one(l, lo, hi - 1); }
}

// ---------------------------------------------------------------
// The theorem
// ---------------------------------------------------------------

/// The system the program ran in: its environment, its shipped roots and what its datastore held.
pub open spec fn cfg_of<H: Host>(host: H, ops: Seq<Op<H>>) -> Cfg {
    Cfg { env: host.env(), shipped: shipped_in(ops), lax: lax_in(ops), stored: stored(host.env(), host.disk()) }
}

/// What the theorem says of a program `ops` on `host`, of the session it leaves, the answers it got and the world it ran in.
pub open spec fn result<H: Host>(host: H, ops: Seq<Op<H>>, session: Session<H>, dones: Seq<Done>, trace: Seq<Given>, b: Seq<World>) -> bool {
    let cfg = cfg_of(host, ops);
    // The run is a behavior of the system, and so T1 to T6 hold of it.
    &&& behavior(cfg, b) && safe(cfg, b)
    // What the client trusts at the end is what the datastore holds.
    &&& on_disk(host.env(), session.io.host.disk(), b.last().client) && session.io.host.env() == host.env()
    // Everything that came in, and nothing else, was used or refused, in the order of arrival: files, parts of files, failures
    // of downloads and readings of the clock.
    &&& inputs_in(b.last().acts) == session.io.journal.input@@
    &&& session.io.host.heard() == host.heard() + session.io.journal.input@@
    // The host was asked for the files that the client of the behavior asks for, each time that it asks, and for no other.
    &&& session.io.host.requests() == host.requests() + asks_in(b.last().acts)
    // Into the caller's directories went the files that the client of the behavior puts there, each as often as it does, and no other.
    &&& session.io.host.written() == host.written() + puts_in(b.last().acts)
    // What went out is what the client of the behavior handed out.
    &&& msgs(b.last().out) == session.io.journal.output@@
    // Every call was made, in order, and answered truly.
    &&& answered(host.env(), ops, dones, trace)
    &&& trace.last().out == session.io.journal.output@@
    // The actions that the answers speak of are those of the behavior.
    &&& trace.last().acts == b.last().acts
}

/// The segments of the two logs in an order that respects who sent what to whom. In that order they are a behavior of the system.
proof fn in_order(cfg: Cfg, runs: Seq<NodeRun<P, Msg>>) -> (s: Seq<int>)
    requires
        P::cfg_ok(cfg), certs_ok::<P>(cfg, gx::finals(runs)), gx::exec_ok::<P, Wire>(Wire, cfg, runs),
        cfg.stored.root matches Some(r) ==> own_ids(cfg.env, r.signed.keys),
    ensures
        sched_ok::<P>(cfg, gx::finals(runs), s), causal::<P>(cfg, gx::finals(runs), s),
        count(s, 0, s.len() as int) == nsegs::<P>(gx::finals(runs)[0]), behavior(cfg, behavior_of::<P>(cfg, gx::finals(runs), s)),
{
    hide(gx::exec_ok);
    hide(certs_ok);
    hide(sched_ok);
    hide(causal);
    hide(world_next);
    theorem_exec_run::<P, Wire>(Wire, cfg, runs)
}

/// The client of the last world is what its log says.
proof fn ends_as_the_log(cfg: Cfg, logs: Seq<Log>, s: Seq<int>)
    requires
        certs_ok::<P>(cfg, logs), sched_ok::<P>(cfg, logs, s), causal::<P>(cfg, logs, s), plain(logs[0]),
        count(s, 0, s.len() as int) == nsegs::<P>(logs[0]),
    ensures ds_at::<P>(cfg, logs, s, s.len() as int).client == replay_from::<P>(cfg.stored, logs[0]),
{
    hide(certs_ok);
    hide(sched_ok);
    hide(causal);
    hide(world_next);
    hide(replay_from);
    hide(ds_at);
    theorem_compose::<P>(cfg, logs, s);
    let w = ds_at::<P>(cfg, logs, s, s.len() as int);
    assert(ds_props::<P>(cfg, logs, s, s.len() as int, w));
    assert(P::node_of(w, 0) == w.client && P::init_of(cfg, 0) == cfg.stored);
    at_the_end(cfg, logs, s);
}

/// The order takes every segment of the client's log.
proof fn at_the_end(cfg: Cfg, logs: Seq<Log>, s: Seq<int>)
    requires certs_ok::<P>(cfg, logs), plain(logs[0]), count(s, 0, s.len() as int) == nsegs::<P>(logs[0]),
    ensures logs[0].take(seg_lo::<P>(logs[0], count(s, 0, s.len() as int))) == logs[0],
{
    hide(guard);
    hide(effect);
    let l = logs[0];
    lemma_boundaries_basic::<P>(l);
    let end = seg_lo::<P>(l, count(s, 0, s.len() as int));
    assert(node_cert_from::<P>(P::init_of(cfg, 0), logs[0], P::consts(cfg, 0)));
    assert(end == l.len()) by { if end < l.len() { assert(is_mark::<P>(l[end])); } }
    assert(l.take(end) =~= l);
}

/// The run of the program is a behavior of the system: it ends with what the client's log says, and hands out and takes in what
/// that log does.
proof fn compose<H: Host>(host: H, ops: Seq<Op<H>>, tracked session: &Session<H>) -> (b: Seq<World>)
    requires
        session.inv(), session.io.journal.log@.start() == stored(host.env(), host.disk()), session.io.env() == host.env(),
        session.io.c() == client_consts(cfg_of(host, ops)),
    ensures
        behavior(cfg_of(host, ops), b), b.last().client == session.io.s(),
        msgs(b.last().out) == gave(session.io.log()), b.last().acts == session.io.acts(), inputs_in(b.last().acts) == took(session.io.log()),
{
    hide(guard);
    hide(effect);
    hide(behavior);
    reveal(Io::at);
    let cfg = cfg_of(host, ops);
    let l = session.io.log();
    let inputs = took(l);
    let given = gave(l);
    let tracked server = publisher(inputs, server_consts(cfg));
    let m = server@;
    quiet_cert(session.io.journal.log.borrow(), false);
    quiet_cert(&server, true);
    crossed_in_log(l);
    let runs = both(l, m, inputs, given);
    let logs = gx::finals(runs);
    assert(logs[0] == l && logs[1] == m);
    assert(certs_ok::<P>(cfg, logs)) by {
        assert forall|i: int| 0 <= i < 2 implies node_cert_from::<P>(P::init_of(cfg, i), #[trigger] logs[i], P::consts(cfg, i)) by { if i != 0 { assert(i == 1); } }
    }
    assert(gx::recvs_read::<P, Wire>(Wire, cfg, 0, l, inputs)) by {
        assert forall|q: int| 0 <= q < l.len() && Wire.is_rcv(#[trigger] l[q]) implies
            exists|t: int| 0 <= t < inputs.len() && Wire.reads(cfg, 0, l[q], #[trigger] inputs[t]) by {
            assert(came_in(l, l[q]));
            let u = choose|u: int| 0 <= u < inputs.len() && l[q] == Entry::<P>::Recv(1, #[trigger] inputs[u]);
            assert(Wire.reads(cfg, 0, l[q], inputs[u]));
        }
    }
    assert forall|u: int| 0 <= u < given.len() implies Wire.recorded(cfg, 0, l, #[trigger] given[u]) by { assert(put(l, 1, given[u])); }
    node_fine(cfg, 0, l, given, inputs, 1);
    assert forall|u: int| 0 <= u < inputs.len() implies Wire.recorded(cfg, 1, m, #[trigger] inputs[u]) by { assert(put(m, 0, inputs[u])); }
    node_fine(cfg, 1, m, inputs, seq![], 0);
    assert(gx::net_ok::<P, Wire>(Wire, cfg, runs)) by {
        assert forall|i: int, c: int, t: int| 0 <= i < runs.len() && #[trigger] gx::handed_in(runs[i], c, t) implies
            Wire.dst(cfg, runs[i].recvd[c + 1][t]) == i
            && exists|j: int, c2: int, u: int| 0 <= j < runs.len() && #[trigger] gx::handed_out(runs[j], c2, u)
                && runs[j].sent[c2 + 1][u] == runs[i].recvd[c + 1][t] && runs[j].te[c2] < runs[i].ts[c] by {
            assert(c == 0);
            if i == 0 {
                assert(gx::handed_out(runs[1], 0, t));
                assert(runs[1].sent[1][t] == runs[0].recvd[1][t]);
            } else { assert(i == 1); assert(runs[1].recvd[1].len() == 0); }
        }
    }
    assert(gx::exec_ok::<P, Wire>(Wire, cfg, runs)) by {
        assert forall|i: int| 0 <= i < 2 implies gx::node_ok::<P, Wire>(Wire, cfg, i, #[trigger] runs[i]) by { if i != 0 { assert(i == 1); } }
        assert forall|i: int| 0 <= i < 2 implies gx::timing_ok(#[trigger] runs[i]) by { if i != 0 { assert(i == 1); } }
    }
    // What the datastore holds is a root only with the right key IDs (`root_of`).
    assert(cfg.stored.root matches Some(r) ==> own_ids(cfg.env, r.signed.keys));
    let s = in_order(cfg, runs);
    ends_as_the_log(cfg, logs, s);
    world_so_far(cfg, logs, s, s.len() as int);
    at_the_end(cfg, logs, s);
    let b = behavior_of::<P>(cfg, logs, s);
    assert(b.last() == ds_at::<P>(cfg, logs, s, s.len() as int));
    b
}

/// Any program that uses the port, on any host that keeps its contract. The contract has two premises: nobody else writes
/// to the datastore, and it holds at the start what a client left there or nothing. `names_dirs` says which directories the host lets
/// the port write in: those that the program names.
pub fn theorem_exec_tuf<H: Host>(host: H, ops: &Vec<Op<H>>) -> (r: (Session<H>, Vec<Done>, Ghost<Seq<Given>>, Ghost<Seq<World>>))
    requires tidy(stored(host.env(), host.disk())), forall|k: int| 0 <= k < ops@.len() ==> names_dirs(#[trigger] ops@[k]),
    ensures result(host, ops@, r.0, r.1@, r.2@, r.3@),
{
    hide(safe);
    hide(behavior);
    hide(answered);
    hide(guard);
    hide(effect);
    let ghost before = host;
    let (session, dones, trace) = run(host, ops);
    let ghost mut b: Seq<World>;
    proof {
        reveal(Io::at);
        b = compose(before, ops@, &session);
        theorem_safe(cfg_of(before, ops@), b);
    }
    (session, dones, trace, Ghost(b))
}

} // verus!
