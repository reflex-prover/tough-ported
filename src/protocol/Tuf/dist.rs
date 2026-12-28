//! The system: the client, and everything else. Node 1 stands for the repository, its mirrors, the network and whoever
//! sits on it, and for the client's clock: it publishes any bytes and any time, and the client may be handed anything
//! published, in any order, any number of times. Signing keys are not modelled: a statement about signatures is about whose keys verified.
use vstd::prelude::*;
use crate::protocol::ghost_log_core::{Entry, LogProtocol, is_mark};
use crate::protocol::ghost_log_compose::{ComposeProtocol, nsegs, seg_lo, seg_hi, seg_sent, seg_trig, seg_label, seg_pre_from,
    lemma_seg_facts, lemma_boundaries_adjacent};
use crate::protocol::ghost_log_run::RunProtocol;
use crate::protocol::ghost_log_exec as gx;
use crate::protocol::ghost_log_exec::ExecBridge;
use super::*;
use super::client::*;

verus! {

pub struct Cfg {
    pub env: Env,
    /// The files the application ships as trusted roots.
    pub shipped: Set<Bytes>,
    /// The application asks for expired metadata to be accepted, in some cycle.
    pub lax: bool,
    /// What the client's storage holds when the run begins.
    pub stored: Client,
}

pub struct World {
    pub client: Client,
    pub other: Client,
    /// Everything ever published.
    pub net: Set<Msg>,
    /// Everything the client has handed out, each with the client's state at that moment.
    pub out: Seq<(Msg, Client)>,
    /// Everything the client did, each action with its state at that moment.
    pub acts: Seq<(Label, Client)>,
}

pub open spec fn client_consts(cfg: Cfg) -> Consts { Consts { env: cfg.env, server: false, shipped: cfg.shipped, lax: cfg.lax } }
pub open spec fn server_consts(cfg: Cfg) -> Consts { Consts { env: cfg.env, server: true, shipped: cfg.shipped, lax: cfg.lax } }

pub open spec fn handed(l: Label, c: Consts, s: Client) -> Seq<(Msg, Client)> {
    Seq::new(outputs(c, l).len(), |x: int| (outputs(c, l)[x], s))
}

/// The client takes action `l`; what it consumes was published.
pub open spec fn client_step(cfg: Cfg, w: World, l: Label, w_: World) -> bool {
    &&& step(client_consts(cfg), w.client, l, w_.client)
    &&& (input(l) matches Some(m) ==> w.net.contains(m))
    &&& w_.other == w.other && w_.net == w.net
    &&& w_.out == w.out + handed(l, client_consts(cfg), w.client)
    &&& w_.acts == w.acts.push((l, w.client))
}

pub open spec fn publish_step(w: World, m: Msg, w_: World) -> bool { w_ == (World { net: w.net.insert(m), ..w }) }

pub open spec fn world_next(cfg: Cfg, w: World, w_: World) -> bool {
    ||| exists|l: Label| #[trigger] client_step(cfg, w, l, w_)
    ||| exists|m: Msg| #[trigger] publish_step(w, m, w_)
}

pub open spec fn world_init(cfg: Cfg) -> World {
    World { client: cfg.stored, other: blank(), net: set![], out: seq![], acts: seq![] }
}

/// What segment `k` consumes.
pub open spec fn consumed_of(log: Log, k: int) -> Option<Msg> {
    match seg_trig::<P>(log, k) { Some(Entry::Recv(_, m)) => Some(m), _ => None }
}

pub open spec fn data_of(sent: Seq<Msg>) -> Set<Msg> { if sent.len() > 0 { set![sent[0]] } else { set![] } }

impl ComposeProtocol for P {
    type Cfg = Cfg;
    type DState = World;

    open spec fn n(cfg: Cfg) -> int { 2 }
    /// Nothing volatile survives into a run.
    open spec fn cfg_ok(cfg: Cfg) -> bool { cfg.stored.cycle is None && cfg.stored.now is None }
    open spec fn consts(cfg: Cfg, i: int) -> Consts { if i == 0 { client_consts(cfg) } else { server_consts(cfg) } }
    open spec fn init_of(cfg: Cfg, i: int) -> Client { if i == 0 { cfg.stored } else { blank() } }
    open spec fn node_of(w: World, i: int) -> Client { if i == 0 { w.client } else { w.other } }
    open spec fn dinit(cfg: Cfg) -> World { world_init(cfg) }
    open spec fn dstep(cfg: Cfg, w: World, i: int, log: Log, k: int) -> World {
        if i == 0 {
            World {
                client: effect(w.client, seg_label::<P>(log, k)),
                out: w.out + handed(seg_label::<P>(log, k), client_consts(cfg), w.client),
                acts: w.acts.push((seg_label::<P>(log, k), w.client)), ..w
            }
        } else {
            World { net: w.net + data_of(seg_sent::<P>(log, k)), ..w }
        }
    }
    open spec fn dnext(cfg: Cfg, w: World, w_: World) -> bool { world_next(cfg, w, w_) }
    open spec fn dinv(cfg: Cfg, w: World) -> bool { true }
    open spec fn admits(cfg: Cfg, w: World, i: int, log: Log, k: int) -> bool {
        consumed_of(log, k) matches Some(m) ==> w.net.contains(m)
    }

    proof fn lemma_init(cfg: Cfg) {}

    proof fn lemma_step(cfg: Cfg, w: World, i: int, log: Log, k: int) {
        lemma_seg_facts::<P>(Self::init_of(cfg, i), log, Self::consts(cfg, i), k);
        let l = seg_label::<P>(log, k);
        let w_ = Self::dstep(cfg, w, i, log, k);
        if i == 0 {
            assert(client_step(cfg, w, l, w_));
        } else {
            let m = l->Publish_0;
            assert(seg_sent::<P>(log, k) == seq![m]);
            assert(w_.net =~= w.net.insert(m));
            assert(publish_step(w, m, w_));
        }
    }
}

impl RunProtocol for P {
    type Pkt = Msg;

    open spec fn consumed(cfg: Cfg, i: int, log: Log, k: int) -> Option<Msg> { consumed_of(log, k) }
    open spec fn emits(cfg: Cfg, j: int, log: Log, k: int, p: Msg) -> bool { j == 1 && data_of(seg_sent::<P>(log, k)).contains(p) }
    open spec fn in_net(cfg: Cfg, w: World, p: Msg) -> bool { w.net.contains(p) }
    open spec fn node_scope(cfg: Cfg, i: int, log: Log) -> bool { true }

    proof fn lemma_emits_in_net(cfg: Cfg, w: World, j: int, log: Log, k: int, p: Msg) {}
    proof fn lemma_in_net_kept(cfg: Cfg, w: World, j: int, log: Log, k: int, p: Msg) {}
    proof fn lemma_admits(cfg: Cfg, w: World, i: int, log: Log, k: int) {}
}

/// What crosses between a node and its host: the messages of the specification. Files, failures and times go to the client.
pub struct Wire;

impl ExecBridge<P> for Wire {
    type Wire = Msg;

    open spec fn reads(&self, cfg: Cfg, i: int, e: Entry<P>, w: Msg) -> bool { e == Entry::<P>::Recv(1, w) }
    open spec fn recorded(&self, cfg: Cfg, j: int, l: Log, w: Msg) -> bool {
        exists|t: int| 0 <= t < l.len() && #[trigger] l[t] == Entry::<P>::Send(1 - j, w)
    }
    open spec fn dst(&self, cfg: Cfg, w: Msg) -> int { if incoming(w) { 0 } else { 1 } }
    open spec fn is_rcv(&self, e: Entry<P>) -> bool { e is Recv }
    open spec fn rcv_pos(&self, cfg: Cfg, log: Log, k: int) -> int { gx::trig_pos::<P>(log, k) }
    open spec fn at_close(&self) -> bool { false }

    proof fn lemma_consumed_pos(&self, cfg: Cfg, i: int, log: Log, k: int) {
        lemma_boundaries_adjacent::<P>(log, k);
        gx::lemma_opener_pos::<P>(log, seg_hi::<P>(log, k) - 1);
    }

    proof fn lemma_bridge(&self, cfg: Cfg, i: int, li: Log, k: int, j: int, lj: Log, h: int, w: Msg) {
        lemma_boundaries_adjacent::<P>(li, k);
        gx::lemma_opener_pos::<P>(li, seg_hi::<P>(li, k) - 1);
        assert(w == consumed_of(li, k)->Some_0);
        let lh = lj.take(h);
        let t = choose|t: int| 0 <= t < lh.len() && #[trigger] lh[t] == Entry::<P>::Send(1 - j, w);
        assert(lj[t] == lh[t]);
        let k1 = gx::lemma_seg_containing::<P>(lj, t);
        lemma_boundaries_adjacent::<P>(lj, k1);
        gx::lemma_send_between::<P>(lj, seg_lo::<P>(lj, k1), seg_hi::<P>(lj, k1), t);
        // Only the other side publishes, and it sends one message at a time.
        lemma_seg_facts::<P>(node_init(cfg, j), lj, node_consts(cfg, j), k1);
        let l = seg_label::<P>(lj, k1);
        let sent = seg_sent::<P>(lj, k1);
        assert(sent.contains(w));
        assert(sent == outputs(node_consts(cfg, j), l));
        assert(l is Publish);
        assert(sent[0] == w);
        assert(P::emits(cfg, j, lj, k1, w));
        assert(0 <= k1 < nsegs::<P>(lj) && seg_lo::<P>(lj, k1) <= t < seg_hi::<P>(lj, k1) && t < h
            && !is_mark::<P>(lj[t]) && P::emits(cfg, j, lj, k1, P::consumed(cfg, i, li, k)->Some_0));
    }
}

pub open spec fn node_init(cfg: Cfg, i: int) -> Client { <P as ComposeProtocol>::init_of(cfg, i) }
pub open spec fn node_consts(cfg: Cfg, i: int) -> Consts { <P as ComposeProtocol>::consts(cfg, i) }

} // verus!
