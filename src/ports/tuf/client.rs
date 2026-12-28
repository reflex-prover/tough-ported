//! An application that uses the port: it may call every entry point, in any order and any number of times, and read
//! several targets side by side. A restart keeps nothing but the datastore.
use vstd::prelude::*;
use crate::protocol::ghost_log_core::log_grows;
use crate::protocol::ghost_log_io::{recvd_gains, sent_gains};
use crate::protocol::Tuf::*;
use crate::protocol::Tuf::client::*;
use crate::protocol::Tuf::search::{Found, lookup};
use super::cache::*;
use super::coupling::*;
use super::error::{Error, Result};
use super::given::*;
use super::host::*;
use super::io::*;
use super::repository::*;
use super::schema::TargetName;

verus! {

broadcast use {io_facts, host_facts, at_disk, went_acts};

/// One use of the API.
pub enum Op<H: Host> {
    /// The process ends, and a new one starts on the same datastore.
    Restart,
    /// `RepositoryLoader::load`
    Load(RepositoryLoader<H>),
    /// `Repository::read_target`, and the target read to its end.
    Read(String),
    /// `Repository::read_target`: the stream gets the next number.
    Open(String),
    /// The next part from the stream with this number.
    Next(usize),
    /// `Repository::save_target`
    Save(String, H::Path, Prefix),
    /// `Repository::cache`
    Cache(H::Path, H::Path, Option<Vec<String>>, bool),
    /// `Repository::cache_metadata`
    CacheMetadata(H::Path, bool),
}

/// What the caller is told.
pub enum Done {
    Ready,
    Loaded,
    /// There is no repository: none was loaded, or the last load failed.
    NotLoaded,
    Failed(Error),
    /// The repository has no such target.
    Absent,
    /// The whole target.
    Data(Vec<u8>),
    Opened,
    Part(Vec<u8>),
    /// The parts up to here are the whole target.
    Complete,
    /// There is no such stream, or it has ended.
    NoStream,
    Saved,
    Cached,
}

/// What the client has done and given so far.
pub struct Given {
    /// Every target, copy and answer that went out.
    pub out: Seq<Msg>,
    /// Every action of the client, with the state it was taken in.
    pub acts: Acts,
    /// Every stream that is still open: its target and what it has given.
    pub streams: Seq<Option<(TName, Info, Bytes)>>,
    /// The cycle of the repository that is loaded.
    pub loaded: Option<Cycle>,
}

pub open spec fn nothing() -> Given { Given { out: seq![], acts: seq![], streams: seq![], loaded: None } }

/// What is loaded is what the client's last action left.
pub open spec fn fits(b: Given) -> bool {
    b.loaded matches Some(y) ==> b.acts.len() > 0 && effect(b.acts.last().1, b.acts.last().0).cycle == Some(y)
}

pub open spec fn name_of(e: Env, raw: Name) -> TName { TName { raw, resolved: resolve(e, raw)->Some_0 } }

/// The same repository is loaded before and after, and the streams go on.
pub open spec fn holds_on(a: Given, b: Given) -> bool { a.loaded matches Some(y) && b.loaded matches Some(z) && keeps(y, z) && b.streams == a.streams }

/// One action more.
pub open spec fn one_more(a: Acts, b: Acts) -> bool { a.is_prefix_of(b) && b.len() == a.len() + 1 }

/// The answer when there is no such target, or it could not be read. With `digest`, the name of the file has the digest of the
/// target, and that there is none is an error (`source: code`). `placed`: the error says what is wrong with the place of the file.
pub open spec fn no_target(e: Env, raw: Name, digest: bool, placed: spec_fn(Error) -> bool, d: Done, a: Given, b: Given) -> bool {
    let name = name_of(e, raw);
    match d {
        Done::NotLoaded => a.loaded is None && b == a,
        // Nothing is done about a name that is no name of a target. Else the error is what went wrong.
        Done::Failed(err) => if resolve(e, raw) is None { a.loaded is Some && of_name(e, raw, err) && b == a } else {
            (err is CacheTargetMissing ==> digest) && !(err is SaveTargetNotFound) && holds_on(a, b) && b.out == a.out && went(a.acts, b.acts, Part::Target(name)) && failed_in_turn(a.acts, b.acts, err)
                && (blames(e, err, a.acts, b.acts) || placed(err)) && (err is JoinUrl ==> just_opened(a.acts, b.acts))
        },
        Done::Absent => !digest && resolve(e, raw) is Some && holds_on(a, b) && b.out == a.out.push(Msg::Absent(name)) && misses(a.acts, b.acts, a.loaded->Some_0, name),
        _ => false,
    }
}

/// The target was looked up and asked for, and `more` actions were taken after that.
pub open spec fn got(e: Env, raw: Name, i: Info, a: Given, b: Given, more: int) -> bool {
    let y = a.loaded->Some_0;
    resolve(e, raw) is Some && a.loaded is Some && opens(a.acts, b.acts, y, name_of(e, raw), i) && b.acts.len() == a.acts.len() + lead(y) + 2 + more
}

/// The answer to a call that only reads: the file goes nowhere, and a download is not dropped.
pub open spec fn not_read(e: Env, raw: Name, d: Done, a: Given, b: Given) -> bool {
    no_target(e, raw, false, |err: Error| false, d, a, b) && (d matches Done::Failed(err) ==> heard_out(a.acts, b.acts) && of_lookup(a.loaded->Some_0, err))
}

/// What is wrong with the place of the target in the caller's directory.
pub open spec fn place_wrong<H: Host>(e: Env, raw: Name, dir: H::Path, prefix: Prefix, a: Given) -> spec_fn(Error) -> bool {
    |err: Error| misplaced::<H>(err, dir, saved_as(e, name_of(e, raw), lookup(e, a.loaded->Some_0.tree->Some_0, name_of(e, raw))->Hit_0, prefix))
}

/// The answer to a call that copies into these directories. When it says that all is there, the files were written in their order, and
/// no write failed.
pub open spec fn copied_so<H: Host>(e: Env, d: Done, x: Asked, metadata: H::Path, targets: Option<H::Path>, a: Given, b: Given) -> bool {
    match d {
        Done::NotLoaded => a.loaded is None && b == a,
        Done::Cached => holds_on(a, b) && went(a.acts, b.acts, Part::Cache(x)) && more_out(x, a.out, b.out) && one_chain(e, a.out, b.out) && {
            let y = a.loaded->Some_0;
            &&& metadata_kept(e, y, a.out, b.out, x.metadata) && (x.roots ==> roots_kept(e, y, a.out, b.out, x.metadata))
            &&& x.targets matches Some(dir) ==> targets_kept(e, y, a.out, b.out, dir, x.subset)
            &&& done_in_turn(a.acts, b.acts, 0, 2)
        },
        Done::Failed(err) => holds_on(a, b) && went(a.acts, b.acts, Part::Cache(x)) && more_out(x, a.out, b.out) && one_chain(e, a.out, b.out)
            && made(e, err) && failed_in_turn(a.acts, b.acts, err) && in_its_time(err, a.acts, b.acts) && {
                ||| blames(e, err, a.acts, b.acts) || bad_name(e, err, x.subset)
                ||| targets matches Some(dir) && target_misplaced::<H>(e, a.loaded->Some_0, x, err, dir)
                ||| copy_misplaced::<H>(e, a.loaded->Some_0, err, metadata, x.roots)
            } && (err is JoinUrl ==> x.roots || just_opened(a.acts, b.acts))
                && (of_copying(err) || x.targets is Some && of_file(a.loaded->Some_0, err))
                && (err is AbsolutePath && heard_out(a.acts, b.acts) ==> (x.targets matches Some(dir) ==> targets_kept(e, a.loaded->Some_0, a.out, b.out, dir, x.subset))),
        _ => false,
    }
}

/// `d` is a true answer to `op`: it says what the client did between `a` and `b`, what it gave, and what failed.
pub open spec fn told<H: Host>(e: Env, op: Op<H>, d: Done, a: Given, b: Given) -> bool {
    &&& fits(b)
    &&& match op {
        Op::Restart => d is Ready && b == (Given { out: a.out, acts: b.acts, streams: seq![], loaded: None }) && one_more(a.acts, b.acts) && b.acts.last().0 is Restart,
        Op::Load(loader) => b.out == a.out && b.streams == Seq::<Option<(TName, Info, Bytes)>>::empty()
            && one_load(e, a.acts, b.acts, loader.plan(), loader.root@) && match d {
                Done::Loaded => b.loaded is Some && b.acts.last().0 is Loaded,
                Done::Failed(err) => b.loaded is None && of_store(err) && (blames(e, err, a.acts, b.acts) || no_base(e, loader.plan(), err)),
                _ => false,
            },
        Op::Read(raw) => match d {
            Done::Data(v) => holds_on(a, b) && (b.acts.last().0 matches Label::Deliver(n, i, bytes) && n == name_of(e, raw@) && bytes == v@
                && got(e, raw@, i, a, b, 1) && b.out == a.out.push(Msg::Target(n, bytes))),
            _ => not_read(e, raw@, d, a, b),
        },
        Op::Open(raw) => match d {
            Done::Opened => a.loaded is Some && b.loaded is Some && keeps(a.loaded->Some_0, b.loaded->Some_0) && b.out == a.out
                && b.streams.len() == a.streams.len() + 1 && (b.streams.last() matches Some(st) && st.0 == name_of(e, raw@) && got(e, raw@, st.1, a, b, 0)
                    && b.streams == a.streams.push(Some((st.0, st.1, seq![])))),
            _ => not_read(e, raw@, d, a, b),
        },
        Op::Next(k) => match d {
            Done::NoStream => !(k < a.streams.len() && a.streams[k as int] is Some) && b == a,
            _ => k < a.streams.len() && (a.streams[k as int] matches Some(st) && match d {
                Done::Part(v) => v@.len() > 0 && b == (Given { streams: a.streams.update(k as int, Some((st.0, st.1, st.2 + v@))), ..a }),
                Done::Complete => b == (Given { out: a.out.push(Msg::Target(st.0, st.2)), acts: b.acts, streams: a.streams.update(k as int, None), loaded: a.loaded })
                    && one_more(a.acts, b.acts) && b.acts.last().0 == Label::Deliver(st.0, st.1, st.2),
                Done::Failed(err) => b == (Given { acts: b.acts, streams: a.streams.update(k as int, None), ..a })
                    && one_more(a.acts, b.acts) && answers(b.acts.last().0, Want::Target(st.0, st.1)) && blames(e, err, a.acts, b.acts) && host_call(err) is None,
                _ => false,
            }),
        },
        Op::Save(raw, outdir, prefix) => match d {
            Done::Saved => holds_on(a, b) && (b.acts.last().0 matches Label::Save(n, i, dir, file, bytes) && n == name_of(e, raw@) && dir == outdir@
                && file == saved_as(e, n, i, prefix) && got(e, raw@, i, a, b, 1) && b.out == a.out.push(Msg::Saved(n, dir, file, bytes))),
            _ => no_target(e, raw@, prefix is Digest, place_wrong::<H>(e, raw@, outdir, prefix, a), d, a, b) && (d matches Done::Failed(err) ==> of_file(a.loaded->Some_0, err) && in_time_to_save(err, a.acts, b.acts)),
        },
        Op::Cache(metadata, targets, subset, roots) => copied_so::<H>(e, d, asked_of(e, op, a), metadata, Some(targets), a, b),
        Op::CacheMetadata(metadata, roots) => copied_so::<H>(e, d, asked_of(e, op, a), metadata, None, a, b),
    }
}

/// What a call that copies asks for: of the repository that is loaded.
pub open spec fn asked_of<H: Host>(e: Env, op: Op<H>, a: Given) -> Asked {
    let (tree, digests) = (a.loaded->Some_0.tree, a.loaded->Some_0.root().consistent);
    match op {
        Op::Cache(metadata, targets, subset, roots) => Asked { env: e, tree, digests, metadata: metadata@, targets: Some(targets@), subset: subset_of(subset), roots },
        Op::CacheMetadata(metadata, roots) => Asked { env: e, tree, digests, metadata: metadata@, targets: None, subset: None, roots },
        _ => arbitrary(),
    }
}

pub open spec fn subset_of(v: Option<Vec<String>>) -> Option<Seq<Name>> { match v { Some(l) => Some(given_names(l@)), None => None } }

/// A longer log records everything that the shorter one does, and more after it.
proof fn records_grow(a: Log, b: Log)
    requires log_grows::<P>(a, b),
    ensures
        gave(b) == gave(a) + gave(b).skip(gave(a).len() as int), gave(a).len() <= gave(b).len(),
        took(b) == took(a) + took(b).skip(took(a).len() as int), took(a).len() <= took(b).len(),
    decreases b.len(),
{
    if a.len() == b.len() {
        assert(a =~= b);
    } else {
        let c = b.drop_last();
        assert(a.is_prefix_of(c)) by { assert(a =~= c.subrange(0, a.len() as int)); }
        records_grow(a, c);
    }
    assert(gave(b) =~= gave(a) + gave(b).skip(gave(a).len() as int));
    assert(took(b) =~= took(a) + took(b).skip(took(a).len() as int));
}

pub struct Session<H: Host> {
    pub io: Io<H>,
    pub repo: Option<Repository<H>>,
    pub streams: Vec<Option<TargetStream<H>>>,
}

pub open spec fn progress<H: Host>(st: Option<TargetStream<H>>) -> Option<(TName, Info, Bytes)> {
    match st { Some(st) => Some((st.name@, st.info@, st.stream.stream@)), None => None }
}

impl<H: Host> Session<H> {
    /// The state of the specification, field by field, with its source.
    pub open spec fn state(&self) -> Client {
        Client {
            now: self.io.s().now, // [replay]
            root: file_says(self.io.host.disk(), root_json(), roots(self.io.env())), // [code]
            timestamp: file_says(self.io.host.disk(), timestamp_json(), self.io.env().timestamp_in), // [code]
            snapshot: file_says(self.io.host.disk(), snapshot_json(), self.io.env().snapshot_in), // [code]
            clock: file_says(self.io.host.disk(), time_json(), self.io.env().time_in), // [code]
            cycle: self.io.s().cycle, // [replay]
        }
    }

    /// How the code stands to the log.
    /// - `now`: when: a reading of the clock is stored and nothing has relied on it; relation: it is the time that the datastore holds
    ///   (`clock`). The port has it in a local variable of `load` or `in_time`.
    /// - `cycle`: when: a repository is loaded; relation: every file and document that the repository holds is the cycle's
    ///   (`Repository::inv`), and every open stream is of a target that the cycle has opened, and answers a request of it (`TargetStream::of`).
    pub open spec fn state_match(&self) -> bool {
        &&& self.io.s() == self.state()
        &&& (self.repo matches Some(repo) ==> repo.inv(self.io.env(), self.io.s()) && self.io.acts().len() > 0)
        &&& forall|k: int| 0 <= k < self.streams@.len() ==> ((#[trigger] self.streams@[k]) matches Some(st) ==> st.of(self.io.s(), self.io.acts()))
    }

    pub open spec fn inv(&self) -> bool { self.io.at(None) && self.state_match() }

    pub open spec fn given(&self) -> Given {
        Given {
            out: gave(self.io.log()), acts: self.io.acts(), streams: self.streams@.map_values(|st: Option<TargetStream<H>>| progress(st)),
            loaded: if self.repo is Some { self.io.s().cycle } else { None },
        }
    }

    /// What is given fits the last action.
    proof fn fitting(&self)
        requires self.inv(),
        ensures fits(self.given()),
    {
        if self.io.acts().len() > 0 { last_left(self.io); }
    }

    /// Starts on what the datastore holds. `shipped`: the root files that the application's loaders carry; `lax`: whether one
    /// of them accepts expired metadata.
    pub fn new(host: H, Ghost(shipped): Ghost<Set<Bytes>>, Ghost(lax): Ghost<bool>) -> (r: Self)
        requires tidy(stored(host.env(), host.disk())),
        ensures
            r.inv(), r.given() == nothing(), r.io.host == host, r.io.log() == Seq::<crate::protocol::ghost_log_core::Entry<P>>::empty(),
            r.io.journal.log@.start() == stored(host.env(), host.disk()), r.io.journal.before@ == host.heard(), r.io.journal.asked@ == host.requests(), r.io.journal.put@ == host.written(), r.io.c() == (Consts { env: host.env(), server: false, shipped, lax }),
    {
        let r = Session { io: Io::new(host, Ghost(shipped), Ghost(lax)), repo: None, streams: Vec::new() };
        proof { assert(r.given().streams =~= seq![]); }
        r
    }

    /// The streams go on after a call that keeps the cycle.
    proof fn streams_stay(streams: Seq<Option<TargetStream<H>>>, s: Client, t: Client, a: Acts, b: Acts)
        requires
            s.cycle is Some, t.cycle is Some, keeps(s.cycle->Some_0, t.cycle->Some_0), a.is_prefix_of(b),
            forall|i: int| a.len() <= i < b.len() ==> !((#[trigger] b[i]).0 is Restart),
            forall|k: int| 0 <= k < streams.len() ==> ((#[trigger] streams[k]) matches Some(st) ==> st.of(s, a)),
        ensures forall|k: int| 0 <= k < streams.len() ==> ((#[trigger] streams[k]) matches Some(st) ==> st.of(t, b)),
    {
        assert forall|k: int| 0 <= k < streams.len() implies ((#[trigger] streams[k]) matches Some(st) ==> st.of(t, b)) by {
            if let Some(st) = streams[k] {
                let n = H::request_of(st.stream.stream);
                assert(b[n] == a[n]);
                assert forall|i: int| n < i < b.len() implies !((#[trigger] b[i]).0 is Restart) by { if i < a.len() { assert(a[i] == b[i]); } }
            }
        }
    }

    /// One use of the API.
    pub fn step(&mut self, op: &Op<H>) -> (d: Done)
        requires old(self).inv(), *op matches Op::Load(loader) ==> allowed(old(self).io.c(), loader), names_dirs(*op),
        ensures
            self.inv(), self.io.follows(old(self).io), told(self.io.env(), *op, d, old(self).given(), self.given()),
            sent_gains(old(self).io.journal.output@@, self.io.journal.output@@, self.given().out.skip(old(self).given().out.len() as int)),
            recvd_gains(old(self).io.journal.input@@, self.io.journal.input@@, took(self.io.log()).skip(took(old(self).io.log()).len() as int)),
    {
        let d = self.dispatch(op);
        proof { reveal(Io::at); reveal(Io::follows); records_grow(old(self).io.log(), self.io.log()); }
        d
    }

    fn dispatch(&mut self, op: &Op<H>) -> (d: Done)
        requires old(self).inv(), *op matches Op::Load(loader) ==> allowed(old(self).io.c(), loader), names_dirs(*op),
        ensures self.inv(), self.io.follows(old(self).io), told(self.io.env(), *op, d, old(self).given(), self.given()),
    {
        match op {
            Op::Restart => self.restart(),
            Op::Load(loader) => self.load(loader),
            Op::Read(raw) => self.read(raw),
            Op::Open(raw) => self.open(raw),
            Op::Next(k) => self.next(*k),
            Op::Save(raw, outdir, prefix) => self.save(raw, outdir, *prefix),
            Op::Cache(metadata_outdir, targets_outdir, targets_subset, cache_root_chain) => self.cache(metadata_outdir, targets_outdir, targets_subset, *cache_root_chain),
            Op::CacheMetadata(metadata_outdir, cache_root_chain) => self.cache_metadata(metadata_outdir, *cache_root_chain),
        }
    }

    fn restart(&mut self) -> (d: Done)
        requires old(self).inv(),
        ensures self.inv(), self.io.follows(old(self).io), told(self.io.env(), Op::<H>::Restart, d, old(self).given(), self.given()),
    {
        self.repo = None;
        self.streams = Vec::new();
        self.io.record(Ghost(Label::Restart));
        proof { reveal(Io::follows); self.fitting(); assert(self.given().streams =~= seq![]); }
        Done::Ready
    }

    fn load(&mut self, loader: &RepositoryLoader<H>) -> (d: Done)
        requires old(self).inv(), allowed(old(self).io.c(), *loader),
        ensures self.inv(), self.io.follows(old(self).io), told(self.io.env(), Op::<H>::Load(*loader), d, old(self).given(), self.given()),
    {
        self.repo = None;
        self.streams = Vec::new();
        let r = Repository::load(loader, &mut self.io);
        proof { reveal(Io::blames); assert(self.given().streams =~= seq![]); }
        match r {
            Ok(repo) => { self.repo = Some(repo); proof { self.fitting(); } Done::Loaded }
            Err(e) => Done::Failed(e),
        }
    }

    fn save(&mut self, raw: &String, outdir: &H::Path, prefix: Prefix) -> (d: Done)
        requires old(self).inv(), H::named(*outdir),
        ensures self.inv(), self.io.follows(old(self).io), told(self.io.env(), Op::<H>::Save(*raw, *outdir, prefix), d, old(self).given(), self.given()),
    {
        proof { follows_self(self.io); self.fitting(); reveal(Io::blames); }
        let repo = match &self.repo { Some(r) => r, None => return Done::NotLoaded };
        let name = match TargetName::new(&self.io.host, raw.clone()) { Ok(n) => n, Err(e) => return Done::Failed(e) };
        let ghost (s, acts0) = (self.io.s(), self.io.acts());
        let r = repo.save_target(&mut self.io, &name, outdir, prefix);
        proof { no_restart(acts0, self.io.acts(), Part::Target(name@)); Self::streams_stay(self.streams@, s, self.io.s(), acts0, self.io.acts()); self.fitting(); }
        match r { Ok(()) => Done::Saved, Err(Error::SaveTargetNotFound) => Done::Absent, Err(e) => Done::Failed(e) }
    }

    fn cache(&mut self, metadata_outdir: &H::Path, targets_outdir: &H::Path, targets_subset: &Option<Vec<String>>, cache_root_chain: bool) -> (d: Done)
        requires old(self).inv(), H::named(*metadata_outdir), H::named(*targets_outdir),
        ensures
            self.inv(), self.io.follows(old(self).io),
            told(self.io.env(), Op::<H>::Cache(*metadata_outdir, *targets_outdir, *targets_subset, cache_root_chain), d, old(self).given(), self.given()),
    {
        proof { follows_self(self.io); self.fitting(); reveal(Io::blames); }
        let repo = match &self.repo { Some(r) => r, None => return Done::NotLoaded };
        let ghost (s, acts0) = (self.io.s(), self.io.acts());
        let ghost q = asked_of(self.io.env(), Op::<H>::Cache(*metadata_outdir, *targets_outdir, *targets_subset, cache_root_chain), self.given());
        let r = repo.cache(&mut self.io, metadata_outdir, targets_outdir, match targets_subset { Some(l) => Some(l), None => None }, cache_root_chain);
        proof { no_restart(acts0, self.io.acts(), Part::Cache(q)); Self::streams_stay(self.streams@, s, self.io.s(), acts0, self.io.acts()); self.fitting(); }
        match r { Ok(()) => Done::Cached, Err(e) => Done::Failed(e) }
    }

    fn cache_metadata(&mut self, metadata_outdir: &H::Path, cache_root_chain: bool) -> (d: Done)
        requires old(self).inv(), H::named(*metadata_outdir),
        ensures
            self.inv(), self.io.follows(old(self).io),
            told(self.io.env(), Op::<H>::CacheMetadata(*metadata_outdir, cache_root_chain), d, old(self).given(), self.given()),
    {
        proof { follows_self(self.io); self.fitting(); reveal(Io::blames); }
        let repo = match &self.repo { Some(r) => r, None => return Done::NotLoaded };
        let ghost (s, acts0) = (self.io.s(), self.io.acts());
        let ghost q = asked_of(self.io.env(), Op::<H>::CacheMetadata(*metadata_outdir, cache_root_chain), self.given());
        let r = repo.cache_metadata(&mut self.io, metadata_outdir, cache_root_chain);
        proof { no_restart(acts0, self.io.acts(), Part::Cache(q)); Self::streams_stay(self.streams@, s, self.io.s(), acts0, self.io.acts()); self.fitting(); }
        match r { Ok(()) => Done::Cached, Err(e) => Done::Failed(e) }
    }

    fn read(&mut self, raw: &String) -> (d: Done)
        requires old(self).inv(),
        ensures self.inv(), self.io.follows(old(self).io), told(self.io.env(), Op::<H>::Read(*raw), d, old(self).given(), self.given()),
    {
        proof { follows_self(self.io); self.fitting(); reveal(Io::blames); }
        let repo = match &self.repo { Some(r) => r, None => return Done::NotLoaded };
        let name = match TargetName::new(&self.io.host, raw.clone()) { Ok(n) => n, Err(e) => return Done::Failed(e) };
        let ghost (s, acts0) = (self.io.s(), self.io.acts());
        let r = repo.read_target(&mut self.io, &name);
        proof { no_restart(acts0, self.io.acts(), Part::Target(name@)); Self::streams_stay(self.streams@, s, self.io.s(), acts0, self.io.acts()); self.fitting(); }
        match r {
            Ok(Some(stream)) => {
                let ghost io1 = self.io;
                let ghost info = stream.info@;
                let data = stream.into_vec(&mut self.io);
                proof {
                    Self::streams_stay(self.streams@, io1.s(), self.io.s(), io1.acts(), self.io.acts());
                    opens_in_turn(acts0, io1.acts(), s.cycle->Some_0, name@, info);
                    assert(self.io.acts() == io1.acts().push(self.io.acts().last()));
                    assert(in_turn(acts0, io1.acts().push(self.io.acts().last()), 0));
                }
                match data {
                    Ok(data) => { proof { self.fitting(); more_after(old(self).io.acts(), io1.acts(), self.io.acts()); } Done::Data(data) }
                    Err(e) => { proof { self.fitting(); assert(self.io.went(old(self).io, Part::Target(name@))); } Done::Failed(e) }
                }
            }
            Ok(None) => Done::Absent,
            Err(e) => Done::Failed(e),
        }
    }

    fn open(&mut self, raw: &String) -> (d: Done)
        requires old(self).inv(),
        ensures self.inv(), self.io.follows(old(self).io), told(self.io.env(), Op::<H>::Open(*raw), d, old(self).given(), self.given()),
    {
        proof { follows_self(self.io); self.fitting(); reveal(Io::blames); }
        let repo = match &self.repo { Some(r) => r, None => return Done::NotLoaded };
        let name = match TargetName::new(&self.io.host, raw.clone()) { Ok(n) => n, Err(e) => return Done::Failed(e) };
        let ghost (s, acts0) = (self.io.s(), self.io.acts());
        let ghost before = self.given().streams;
        let r = repo.read_target(&mut self.io, &name);
        proof { no_restart(acts0, self.io.acts(), Part::Target(name@)); Self::streams_stay(self.streams@, s, self.io.s(), acts0, self.io.acts()); self.fitting(); }
        match r {
            Ok(Some(stream)) => {
                self.streams.push(Some(stream));
                proof { self.fitting(); assert(self.given().streams =~= before.push(Some((name@, stream.info@, seq![])))); }
                Done::Opened
            }
            Ok(None) => Done::Absent,
            Err(e) => Done::Failed(e),
        }
    }

    fn next(&mut self, k: usize) -> (d: Done)
        requires old(self).inv(),
        ensures self.inv(), self.io.follows(old(self).io), told(self.io.env(), Op::<H>::Next(k), d, old(self).given(), self.given()),
    {
        proof { follows_self(self.io); self.fitting(); reveal(Io::blames); reveal(Io::follows); }
        let ghost before = self.given().streams;
        let ghost (s0, acts0) = (self.io.s(), self.io.acts());
        if k >= self.streams.len() { return Done::NoStream; }
        let mut taken: Option<TargetStream<H>> = None;
        core::mem::swap(&mut taken, &mut self.streams[k]);
        let mut stream = match taken {
            Some(st) => st,
            None => { proof { assert(self.streams@ =~= old(self).streams@); } return Done::NoStream; }
        };
        let r = stream.next(&mut self.io);
        proof {
            assert(self.streams@ =~= old(self).streams@.update(k as int, None));
            Self::streams_stay(self.streams@, s0, self.io.s(), acts0, self.io.acts());
        }
        match r {
            Some(Ok(bytes)) => {
                self.streams[k] = Some(stream);
                proof {
                    let st = before[k as int]->Some_0;
                    assert(self.given().streams =~= before.update(k as int, Some((st.0, st.1, st.2 + bytes@))));
                }
                Done::Part(bytes)
            }
            Some(Err(e)) => { proof { self.fitting(); assert(self.given().streams =~= before.update(k as int, None)); } Done::Failed(e) }
            None => { proof { self.fitting(); assert(self.given().streams =~= before.update(k as int, None)); } Done::Complete }
        }
    }
}

proof fn more_after(a: Acts, b: Acts, c: Acts)
    requires a.is_prefix_of(b), b.is_prefix_of(c),
    ensures a.is_prefix_of(c), forall|i: int| 0 <= i < b.len() ==> #[trigger] c[i] == b[i],
{
    assert(a =~= c.subrange(0, a.len() as int));
}

/// The directories in the call are the caller's.
pub open spec fn names_dirs<H: Host>(op: Op<H>) -> bool {
    match op {
        Op::Save(_, dir, _) => H::named(dir),
        Op::Cache(metadata, targets, _, _) => H::named(metadata) && H::named(targets),
        Op::CacheMetadata(metadata, _) => H::named(metadata),
        _ => true,
    }
}

/// The root files that the loads of a program carry.
pub open spec fn shipped_in<H: Host>(ops: Seq<Op<H>>) -> Set<Bytes>
    decreases ops.len(),
{
    if ops.len() == 0 { set![] } else {
        match ops.last() { Op::Load(loader) => shipped_in(ops.drop_last()).insert(loader.root@), _ => shipped_in(ops.drop_last()) }
    }
}

/// Some load of the program accepts expired metadata.
pub open spec fn lax_in<H: Host>(ops: Seq<Op<H>>) -> bool
    decreases ops.len(),
{
    ops.len() > 0 && (lax_in(ops.drop_last()) || (ops.last() matches Op::Load(loader) && loader.expiration_enforcement is Unsafe))
}

/// The application comes with this loader.
pub open spec fn allowed<H: Host>(c: Consts, loader: RepositoryLoader<H>) -> bool {
    c.shipped.contains(loader.root@) && (loader.expiration_enforcement is Safe || c.lax)
}

/// The constants of the program's log.
pub open spec fn consts_in<H: Host>(e: Env, ops: Seq<Op<H>>) -> Consts { Consts { env: e, server: false, shipped: shipped_in(ops), lax: lax_in(ops) } }

proof fn shipped_has<H: Host>(ops: Seq<Op<H>>, k: int)
    requires 0 <= k < ops.len(),
    ensures ops[k] matches Op::Load(loader) ==> shipped_in(ops).contains(loader.root@) && (loader.expiration_enforcement is Unsafe ==> lax_in(ops)),
    decreases ops.len(),
{
    if k < ops.len() - 1 { shipped_has(ops.drop_last(), k); assert(ops.drop_last()[k] == ops[k]); }
}

/// Every use of the API has an answer, in order, and each answer is true.
pub open spec fn answered<H: Host>(e: Env, ops: Seq<Op<H>>, dones: Seq<Done>, trace: Seq<Given>) -> bool {
    &&& dones.len() == ops.len() && trace.len() == ops.len() + 1 && trace[0] == nothing()
    &&& forall|k: int| 0 <= k < ops.len() ==> told(e, #[trigger] ops[k], dones[k], trace[k], trace[k + 1])
}

/// Runs the program.
pub fn run<H: Host>(host: H, ops: &Vec<Op<H>>) -> (r: (Session<H>, Vec<Done>, Ghost<Seq<Given>>))
    requires tidy(stored(host.env(), host.disk())), forall|k: int| 0 <= k < ops@.len() ==> names_dirs(#[trigger] ops@[k]),
    ensures
        r.0.inv(), r.0.io.journal.log@.start() == stored(host.env(), host.disk()), r.0.io.journal.before@ == host.heard(), r.0.io.journal.asked@ == host.requests(), r.0.io.journal.put@ == host.written(),
        r.0.io.c() == consts_in(host.env(), ops@),
        answered(host.env(), ops@, r.1@, r.2@), r.2@.last() == r.0.given(),
{
    let ghost e = host.env();
    let mut session = Session::new(host, Ghost(shipped_in(ops@)), Ghost(lax_in(ops@)));
    let ghost first = session.io;
    let mut dones: Vec<Done> = Vec::new();
    let ghost mut trace: Seq<Given> = seq![nothing()];
    let mut i = 0;
    while i < ops.len()
        invariant
            0 <= i <= ops@.len(), session.inv(), e == session.io.env(),
            forall|k: int| 0 <= k < ops@.len() ==> names_dirs(#[trigger] ops@[k]),
            session.io.c() == consts_in(e, ops@),
            session.io.journal.log@.start() == first.journal.log@.start(), session.io.journal.before == first.journal.before, session.io.journal.asked == first.journal.asked, session.io.journal.put == first.journal.put,
            dones@.len() == i, trace.len() == i + 1, trace[0] == nothing(), trace.last() == session.given(),
            forall|k: int| 0 <= k < i ==> told(e, #[trigger] ops@[k], dones@[k], trace[k], trace[k + 1]),
        decreases ops@.len() - i,
    {
        proof { shipped_has(ops@, i as int); }
        let ghost before = trace;
        let d = session.step(&ops[i]);
        dones.push(d);
        proof {
            trace = trace.push(session.given());
            assert forall|k: int| 0 <= k < i + 1 implies told(e, #[trigger] ops@[k], dones@[k], trace[k], trace[k + 1]) by {
                if k < i { assert(trace[k] == before[k] && trace[k + 1] == before[k + 1]); }
            }
        }
        i += 1;
    }
    (session, dones, Ghost(trace))
}

} // verus!
