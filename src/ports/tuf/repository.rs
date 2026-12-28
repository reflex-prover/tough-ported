//! Port of tough/src/lib.rs, the part an application uses: loading a repository, reading and saving a target.
//!
//! [port, T5] upstream's `Repository` holds its transport and its datastore; here they are the host's, inside `Io`.
use vstd::prelude::*;
use crate::protocol::Tuf as spec;
use crate::protocol::Tuf::*;
use crate::protocol::Tuf::client::*;
use crate::protocol::Tuf::search::*;
use super::coupling::*;
use super::delegations::*;
use super::error::{Error, Result};
use super::given::*;
use super::host::*;
use super::io::*;
use super::load::*;
use super::map::{VecMap, same_bytes};
use super::schema::{self, RoleType, Signed, Target, TargetName, TimestampRole, tree};
use super::text::{concat, insert_digest};

verus! {

broadcast use {io_facts, host_facts, went_acts};

/// The settings with which to load a [`Repository`].
pub struct RepositoryLoader<H: Host> {
    pub root: Vec<u8>,
    pub metadata_base_url: H::Url,
    pub targets_base_url: H::Url,
    pub limits: Limits,
    pub expiration_enforcement: ExpirationEnforcement,
}

impl<H: Host> RepositoryLoader<H> {
    /// What this loader asks for.
    pub open spec fn plan(&self) -> Plan { planned(self.expiration_enforcement, self.limits, self.metadata_base_url@, self.targets_base_url@) }
}

/// `guard` of the actions without a condition.
proof fn reveal_guard(c: Consts, s: Client)
    ensures guard(c, s, Label::Restart),
{
}

/// A TUF repository.
pub struct Repository<H: Host> {
    pub consistent_snapshot: bool,
    pub earliest_expiration: schema::Timestamp,
    pub earliest_expiration_role: RoleType,
    pub root: Signed<schema::Root>,
    pub snapshot: Signed<schema::Snapshot>,
    pub timestamp: Signed<TimestampRole>,
    pub targets: Signed<schema::Targets>,
    pub limits: Limits,
    pub metadata_base_url: H::Url,
    pub targets_base_url: H::Url,
    pub expiration_enforcement: ExpirationEnforcement,
    pub trusted_root_bytes: Vec<u8>,
    pub updated_root_bytes: Vec<(u64, Vec<u8>)>,
    pub timestamp_bytes: Vec<u8>,
    pub snapshot_bytes: Vec<u8>,
    pub targets_bytes: Vec<u8>,
    pub delegated_metadata_bytes: VecMap<String, Vec<u8>>,
}

/// Checks to see if the `Url` has a trailing slash and adds one if not.
// [port, T2] [port, T4]
fn parse_url<H: Host>(host: &H, url: &H::Url) -> (r: Result<H::Url>)
    ensures match r { Ok(u) => u@ == url@ && H::slashed(u), Err(e) => e is ParseUrl && host.env().fails.contains(Call::Slash(url@)) },
{
    if host.url_ends_with_slash(url) { Ok(host.url_clone(url)) } else {
        match host.url_push_slash(url) { Some(u) => Ok(u), None => Err(Error::ParseUrl) }
    }
}

/// A target on its way: "Consumers of this library must not use data from the stream if it returns an error."
pub struct TargetStream<H: Host> {
    pub stream: TransportStream<H>,
    pub name: Ghost<TName>,
    pub info: Ghost<Info>,
}

impl<H: Host> TargetStream<H> {
    /// The stream is of a target that was looked up in this cycle, and is held to its listed hash and length. It is the answer to a request
    /// that the client made in this cycle, and it has not ended.
    pub open spec fn of(&self, s: Client, a: Acts) -> bool {
        &&& self.stream.live() && hash_of(self.stream.digest) == Some(self.info@.sha256) && self.stream.max_size == self.info@.length
        &&& s.cycle matches Some(y) && y.opened.contains((self.name@, self.info@)) && y.waiting is None
        &&& self.stream.awaited(a, self.want())
    }

    pub open spec fn want(&self) -> Want { Want::Target(self.name@, self.info@) }

    /// The next part. `None`: the target is complete, and is the listed one.
    // [port, T5]
    pub fn next(&mut self, io: &mut Io<H>) -> (r: Option<Result<Vec<u8>>>)
        requires old(self).of(old(io).s(), old(io).acts()), old(io).at(None),
        ensures
            io.at(None), io.follows(*old(io)), io.s() == old(io).s(), self.name == old(self).name, self.info == old(self).info,
            match r {
                Some(Ok(b)) => self.of(io.s(), io.acts()) && self.stream.stream@ == old(self).stream.stream@ + b@ && b@.len() > 0
                    && self.stream.max_size == old(self).stream.max_size && io.idle(*old(io)),
                Some(Err(e)) => io.gave_up(*old(io), self.want(), e),
                None => self.stream.stream@ == old(self).stream.stream@ && delivered(*io, *old(io), self.name@, self.info@, self.stream.stream@),
            },
    {
        let r = self.stream.poll_next(io, Ghost(self.want()));
        if r.is_none() { deliver(io, Ghost(self.name@), Ghost(self.info@), Ghost(self.stream.stream@)); }
        r
    }

    /// `IntoVec::into_vec`: the whole target, or an error.
    // [port, T5]
    pub fn into_vec(self, io: &mut Io<H>) -> (r: Result<Vec<u8>>)
        requires self.of(old(io).s(), old(io).acts()), self.stream.stream@ == Seq::<u8>::empty(), old(io).at(None),
        ensures
            io.at(None), io.follows(*old(io)), io.s() == old(io).s(),
            match r { Ok(v) => delivered(*io, *old(io), self.name@, self.info@, v@), Err(e) => io.gave_up(*old(io), self.want(), e) },
    {
        let v = self.stream.into_vec(io, Ghost(self.want()))?;
        deliver(io, Ghost(self.name@), Ghost(self.info@), Ghost(v@));
        Ok(v)
    }

    /// The end of upstream's `save_target`: the target is written to a temporary file, and this is put in its place.
    // [port, T3] [port, T4] [port, T5]
    fn into_file(self, io: &mut Io<H>, f: H::Temp, path: &H::Path, Ghost(way): Ghost<Way<H::Path>>, Ghost(file): Ghost<Name>) -> (r: Result<()>)
        requires
            self.of(old(io).s(), old(io).acts()), self.stream.stream@ == Seq::<u8>::empty(), old(io).at(None),
            f@ == Seq::<u8>::empty(), saved_name(old(io).env(), self.name@, self.info@, file), path@ == way.out@.push(file), H::joined(way.out, file, *path), H::parent_of(*path, way.parent),
            H::leads_to(way.parent, way.real), H::leads_to(way.out, way.real_out), H::inside(way.real, way.real_out), H::is_there(way.real_out),
            H::named(way.out), H::lies_in(f, way.real),
        ensures
            io.at(None), io.went(*old(io), Part::Target(self.name@)), io.s() == old(io).s(), put_down(*io, *old(io), self.name@, self.info@, way.out@, file, r),
    {
        let ghost part = Part::Target(self.name@);
        let ghost (want, name, info) = (self.want(), self.name@, self.info@);
        let f = match self.stream.into_temp(io, f, Ghost(want), Ghost(way.real)) { Ok(f) => f, Err(e) => return Err(e) };
        let ghost bytes = f@;
        let ghost io1 = *io;
        proof { assert(io1.went(*old(io), part)); }
        match io.persist(f, path, Ghost(way), Ghost(name), Ghost(info), Ghost(file)) {
            Ok(_) => {
                proof {
                    assert(gave(io.log()) =~= gave(old(io).log()).push(Msg::Saved(name, way.out@, file, bytes)));
                    step_went(io1, *io, Label::Save(name, info, way.out@, file, bytes), part);
                }
                Ok(())
            }
            Err(_) => {
                proof { step_went(io1, *io, Label::Discard(want, bytes, Reason::Host(Call::Persist)), part); }
                Err(Error::NamedTempFilePersist)
            }
        }
    }
}

/// What came of a download that was to be saved: the file is in its place, or the error says why not.
pub open spec fn put_down<H: Host>(io: Io<H>, old: Io<H>, name: TName, i: Info, dir: Place, file: Name, r: Result<()>) -> bool {
    let l = io.acts().last();
    &&& io.acts() == old.acts().push(l) && settles(l.0, Want::Target(name, i)) || r == Err::<(), Error>(Error::FileWrite) && io.acts() == old.acts()
    &&& match r {
        Ok(_) => l.0 matches Label::Save(n, j, d, x, bytes) && n == name && j == i && d == dir && x == file && (io.env().sha256)(bytes) == i.sha256
            && gave(io.log()) == gave(old.log()).push(Msg::Saved(name, dir, file, bytes)) && io.acts() == old.acts().push(l),
        Err(e) => gave(io.log()) == gave(old.log()) && io.blames(old, e) && (of_download(e) || e is FileWrite || e is NamedTempFilePersist) && (e is FileWrite ==> io.acts() == old.acts()),
    }
}

/// The client handed out the target, and did nothing else.
pub open spec fn delivered<H: Host>(io: Io<H>, old: Io<H>, name: TName, i: Info, bytes: Bytes) -> bool {
    &&& target_ok(io.env(), i, bytes)
    &&& io.acts() == old.acts().push((Label::Deliver(name, i, bytes), old.s())) && gave(io.log()) == gave(old.log()).push(Msg::Target(name, bytes))
}

/// Records that the caller has the whole target.
// [port, T5]
fn deliver<H: Host>(io: &mut Io<H>, Ghost(name): Ghost<TName>, Ghost(i): Ghost<Info>, Ghost(bytes): Ghost<Bytes>)
    requires old(io).at(Some(Msg::Data(bytes))), old(io).s().cycle matches Some(y) && y.opened.contains((name, i)), target_ok(old(io).env(), i, bytes),
    ensures io.at(None), io.follows(*old(io)), io.s() == old(io).s(), delivered(*io, *old(io), name, i, bytes),
{
    let ghost l = Label::Deliver(name, i, bytes);
    io.answer(Ghost(l), Ghost(Msg::Target(name, bytes)));
    proof { assert(gave(io.log()) =~= gave(old(io).log()).push(Msg::Target(name, bytes))); }
}

impl<H: Host> Repository<H> {
    /// What the repository holds is what the current cycle verified.
    pub open spec fn inv(&self, e: Env, s: Client) -> bool {
        &&& s.cycle matches Some(y)
        &&& root_files(e, y, self.trusted_root_bytes@, self.updated_root_bytes@)
        &&& y.chain.last().doc == self.root@ && self.consistent_snapshot == self.root.signed.consistent_snapshot
        &&& y.timestamp == Some(File { bytes: self.timestamp_bytes@, doc: self.timestamp@ })
        &&& y.snapshot == Some(File { bytes: self.snapshot_bytes@, doc: self.snapshot@ })
        &&& y.targets == Some(File { bytes: self.targets_bytes@, doc: self.targets@ })
        &&& y.tree == Some(tree(self.targets)) && y.waiting is None
        &&& y.plan == planned(self.expiration_enforcement, self.limits, self.metadata_base_url@, self.targets_base_url@)
        &&& role_bytes(e, self.delegated_metadata_bytes@, y.accepted, y.snapshot->Some_0.doc.signed.meta) && grown(tree(self.targets), y.accepted)
        &&& role_files(tree(self.targets), y.accepted, self.delegated_metadata_bytes@)
        &&& self.snapshot@.signed.meta.contains_key(targets_json()) && H::slashed(self.metadata_base_url) && H::slashed(self.targets_base_url)
        &&& ends_first(self.earliest_expiration_role, self.earliest_expiration as int, y)
        &&& forall|t: Time| t < self.earliest_expiration <==> #[trigger] all_fresh(y, t)
    }

    /// Looking at the clock, looking up a target and copying roots leave the repository as it is.
    pub proof fn inv_kept(&self, e: Env, s: Client, t: Client)
        requires self.inv(e, s), t.cycle is Some, keeps(s.cycle->Some_0, t.cycle->Some_0),
        ensures self.inv(e, t),
    {
        let (y, z) = (s.cycle->Some_0, t.cycle->Some_0);
        assert forall|u: Time| u < self.earliest_expiration implies #[trigger] all_fresh(z, u) by { assert(all_fresh(y, u)); }
        assert forall|u: Time| #[trigger] all_fresh(z, u) implies u < self.earliest_expiration by { assert(all_fresh(y, u)); }
    }

    /// Load and verify TUF repository metadata using a [`RepositoryLoader`] for the settings.
    #[verifier::spinoff_prover]
    // [port, T2] [port, T4] [port, T5]
    pub fn load(loader: &RepositoryLoader<H>, io: &mut Io<H>) -> (r: Result<Self>)
        requires old(io).at(None), old(io).c().shipped.contains(loader.root@), loader.expiration_enforcement is Safe || old(io).c().lax,
        ensures
            io.at(None), io.follows(*old(io)), gave(io.log()) == gave(old(io).log()),
            one_load(io.env(), old(io).acts(), io.acts(), loader.plan(), loader.root@),
            match r { Ok(repo) => repo.inv(io.env(), io.s()) && io.acts().last().0 is Loaded, Err(e) => (io.blames(*old(io), e) || no_base(io.env(), loader.plan(), e)) && of_store(e) },
    {
        hide(guard);
        proof { follows_self(*io); reveal_guard(io.c(), io.s()); }
        let ghost (e, a, plan, root0) = (io.env(), io.acts(), loader.plan(), loader.root@);
        let ghost (x, none) = ((Label::Restart, io.s()), (Label::Clock(0), io.s()));
        // The cycle of an earlier load ends here.
        io.record(Ghost(Label::Restart));
        proof { load_is(e, a, x, none, io.acts(), plan, root0); }
        let limits = loader.limits;
        let expiration_enforcement = loader.expiration_enforcement;
        let metadata_base_url = parse_url(&io.host, &loader.metadata_base_url)?;
        let targets_base_url = parse_url(&io.host, &loader.targets_base_url)?;
        let ghost s1 = io.s();
        let update_start = io.system_time();
        let ghost y = if io.acts() == a.push(x) { none } else { io.acts().last() };
        proof { load_is(e, a, x, y, io.acts(), plan, root0); }
        let update_start = update_start?;
        let ghost b = io.acts();

        // 0. Load the trusted root metadata file + 1. Update the root metadata file
        let root = load_root(io, &loader.root, limits.max_root_size, limits.max_root_updates, &metadata_base_url, expiration_enforcement, update_start, Ghost(plan));
        let ghost io2 = *io;
        proof { load_is(e, a, x, y, io.acts(), plan, root0); }
        let (root, trusted_root_bytes, updated_root_bytes) = root?;

        // 2. Download the timestamp metadata file
        let timestamp = load_timestamp(io, &root, limits.max_timestamp_size, &metadata_base_url, expiration_enforcement, update_start);
        proof { cycle_on(e, b, io2.acts(), io.acts(), plan, root0); load_is(e, a, x, y, io.acts(), plan, root0); }
        let (timestamp, timestamp_bytes) = timestamp?;

        // 3. Download the snapshot metadata file
        let snapshot = load_snapshot(io, &root, &timestamp, limits.max_snapshot_size, &metadata_base_url, expiration_enforcement, update_start);
        proof { cycle_on(e, b, io2.acts(), io.acts(), plan, root0); load_is(e, a, x, y, io.acts(), plan, root0); }
        let (snapshot, snapshot_bytes) = snapshot?;

        // 4. Download the targets metadata file
        let targets = load_targets(io, &root, &snapshot, limits.max_targets_size, &metadata_base_url, expiration_enforcement, update_start);
        proof { cycle_on(e, b, io2.acts(), io.acts(), plan, root0); load_is(e, a, x, y, io.acts(), plan, root0); }
        let (targets, targets_bytes, delegated_metadata_bytes) = targets?;

        let (earliest_expiration, earliest_expiration_role) = earliest(&root, &timestamp, &snapshot, &targets);
        proof {
            let y = io.s().cycle->Some_0;
            assert forall|t: Time| t < earliest_expiration implies #[trigger] all_fresh(y, t) by { assert(fresh_tree(tree(targets), t)); }
            assert forall|t: Time| #[trigger] all_fresh(y, t) implies t < earliest_expiration by { assert(fresh_tree(tree(targets), t)); }
        }

        Ok(Repository {
            consistent_snapshot: root.signed.consistent_snapshot, earliest_expiration, earliest_expiration_role, root, snapshot, timestamp, targets,
            limits, metadata_base_url, targets_base_url, expiration_enforcement, trusted_root_bytes, updated_root_bytes, timestamp_bytes,
            snapshot_bytes, targets_bytes, delegated_metadata_bytes,
        })
    }

    /// [port, T3] the beginning of `read_target`: an error if the metadata has expired.
    #[verifier::spinoff_prover]
    // [port, T3] [port, T4] [port, T5]
    fn in_time(&self, io: &mut Io<H>, Ghost(name): Ghost<TName>) -> (r: Result<()>)
        requires old(io).at(None), self.inv(old(io).env(), old(io).s()),
        ensures
            io.at(None), io.went(*old(io), Part::Target(name)), self.inv(io.env(), io.s()), io.s().cycle == old(io).s().cycle, gave(io.log()) == gave(old(io).log()),
            match r {
                Err(e) => io.blames(*old(io), e) && of_lookup(old(io).s().cycle->Some_0, e) && !(e is JoinUrl) && !of_saving(e) && failed_in_turn(old(io).acts(), io.acts(), e)
                    && heard_out(old(io).acts(), io.acts()),
                // At a reading of the clock made just now, if metadata is held to its expiration.
                Ok(_) => done_in_turn(old(io).acts(), io.acts(), 0, 0) && io.acts().len() == old(io).acts().len() + lead(old(io).s().cycle->Some_0)
                    && (old(io).s().cycle->Some_0.plan.enforce ==> (io.acts().last().0 matches Label::Clock(t) && io.s().now == Some(t) && all_fresh(io.s().cycle->Some_0, t))),
            },
    {
        proof { follows_self(*io); }
        let ghost (a, y) = (io.acts(), io.s().cycle->Some_0);
        let ghost part = Part::Target(name);
        proof { turn_same(a, 0, 0); }
        // Check for repository metadata expiration.
        if self.expiration_enforcement.is_safe() {
            let ghost s0 = io.s();
            let now = io.system_time();
            proof { self.inv_kept(io.env(), s0, io.s()); if io.acts() != a { turn_on(a, a, io.acts().last(), 0, 0); } }
            let now = now?;
            if now >= self.earliest_expiration {
                let ghost s1 = io.s();
                let ghost io1 = *io;
                proof { assert(io.went(*old(io), part)); assert(!all_fresh(s1.cycle->Some_0, now as int)); }
                io.record(Ghost(Label::Stale(now as int)));
                proof { step_went(io1, *io, Label::Stale(now as int), part); self.inv_kept(io.env(), s1, io.s()); turn_on(a, io1.acts(), io.acts().last(), 0, 0); }
                return Err(Error::ExpiredMetadata);
            }
            proof { assert(all_fresh(y, now as int)); assert(io.went(*old(io), part)); }
        }
        Ok(())
    }

    /// Fetches a target from the repository.
    ///
    /// If the repository metadata is expired or there is an issue making the request, `Err` is
    /// returned.
    ///
    /// If the requested target is not listed in the repository metadata, `Ok(None)` is returned.
    ///
    /// Otherwise, a stream is returned, which provides access to the target contents before its
    /// checksum is validated.
    #[verifier::spinoff_prover]
    // [port, T2] [port, T3] [port, T4] [port, T5]
    pub fn read_target(&self, io: &mut Io<H>, name: &TargetName) -> (r: Result<Option<TargetStream<H>>>)
        requires old(io).at(None), self.inv(old(io).env(), old(io).s()),
        ensures
            io.at(None), io.went(*old(io), Part::Target(name@)), self.inv(io.env(), io.s()), io.s().cycle is Some,
            keeps(old(io).s().cycle->Some_0, io.s().cycle->Some_0),
            match r {
                Err(e) => io.blames(*old(io), e) && of_lookup(old(io).s().cycle->Some_0, e) && (e is JoinUrl ==> just_opened(old(io).acts(), io.acts())) && !of_saving(e) && failed_in_turn(old(io).acts(), io.acts(), e) && heard_out(old(io).acts(), io.acts())
                    && gave(io.log()) == gave(old(io).log()),
                Ok(Some(st)) => gave(io.log()) == gave(old(io).log()) && st.of(io.s(), io.acts()) && st.stream.stream@ == Seq::<u8>::empty() && st.name@ == name@
                    && lookup(io.env(), tree(self.targets), name@) == Found::Hit(st.info@)
                    && opens(old(io).acts(), io.acts(), old(io).s().cycle->Some_0, name@, st.info@)
                    && io.acts().len() == old(io).acts().len() + lead(old(io).s().cycle->Some_0) + 2,
                Ok(None) => !(lookup(io.env(), tree(self.targets), name@) is Hit) && misses(old(io).acts(), io.acts(), old(io).s().cycle->Some_0, name@)
                    && gave(io.log()) == gave(old(io).log()).push(Msg::Absent(name@)),
            },
    {
        hide(with_digest); hide(in_turn);
        proof { follows_self(*io); }
        let ghost n = tree(self.targets);
        let ghost (a, y) = (io.acts(), io.s().cycle->Some_0);
        let ghost part = Part::Target(name@);
        proof { turn_same(a, 0, 0); }
        self.in_time(io, Ghost(name@))?;
        let ghost io1 = *io;
        proof { assert(io1.went(*old(io), part) && a.is_prefix_of(io1.acts()) && io1.acts().len() == a.len() + lead(y)) by { went_follows(*old(io), io1, part); } }

        // 5.7.1. Verify the desired target against its targets metadata.
        //
        // If there is no targets metadata about this target, abort the update cycle and
        //   report that there is no such target.
        //
        // Otherwise, download the target (up to the number of bytes specified in the targets
        //   metadata), and verify that its hashes match the targets metadata.
        if let Ok(target) = self.targets.signed.find_target(&io.host, name, false, Ghost(n)) {
            let ghost s0 = io.s();
            io.record(Ghost(Label::Open(name@, target@)));
            proof { self.inv_kept(io.env(), s0, io.s()); turn_on(a, io1.acts(), io.acts().last(), 0, 0); }
            let ghost opened = io.acts();
            let (sha256, file) = self.target_digest_and_filename(&io.host, target, name, Ghost(io.s().cycle->Some_0));
            let stream = self.fetch_target(io, target, &sha256, file.as_str(), Ghost(name@));
            proof { if stream is Err { turn_later(a, opened, io.acts(), 0, 0, 0); } }
            let stream = stream?;
            proof { assert(io.went(*old(io), part)); went_follows(*old(io), *io, part); }
            Ok(Some(TargetStream { stream, name: Ghost(name@), info: Ghost(target@) }))
        } else {
            let ghost before = gave(io.log());
            io.answer(Ghost(Label::NotFound(name@)), Ghost(Msg::Absent(name@)));
            proof {
                assert(gave(io.log()) =~= before.push(Msg::Absent(name@)));
                step_went(io1, *io, Label::NotFound(name@), part);
                assert(io.went(*old(io), part));
                went_follows(*old(io), *io, part);
            }
            Ok(None)
        }
    }

    /// Fetches a target from the repository and saves it to `outdir`. Attempts to do this as safely
    /// as possible by using `path_clean` to eliminate `../` path traversals from the the target's
    /// name. Ensures that the resulting filepath is in `outdir` or a child of `outdir`.
    ///
    /// # Preconditions and Behavior
    ///
    /// - `outdir` must exist. For safety we want to canonicalize the path before we join to it.
    /// - intermediate directories will be created in `outdir` with `create_dir_all`
    /// - Will error if the result of path resolution results in a filepath outside of `outdir` or
    ///   outside of a delegated target's correct path of delegation.
    #[verifier::spinoff_prover]
    // [port, T2] [port, T4] [port, T5] [port, T7]
    pub fn save_target(&self, io: &mut Io<H>, name: &TargetName, outdir: &H::Path, prepend: Prefix) -> (r: Result<()>)
        requires H::named(*outdir), old(io).at(None), self.inv(old(io).env(), old(io).s()),
        ensures
            io.at(None), io.went(*old(io), Part::Target(name@)), self.inv(io.env(), io.s()), io.s().cycle is Some,
            keeps(old(io).s().cycle->Some_0, io.s().cycle->Some_0),
            match r {
                // That there is no such target is said in one way for each kind of file name.
                Err(e) => (io.blames(*old(io), e) || misplaced::<H>(e, *outdir, saved_as(io.env(), name@, lookup(io.env(), tree(self.targets), name@)->Hit_0, prepend)))
                    && of_file(old(io).s().cycle->Some_0, e) && (e is JoinUrl ==> just_opened(old(io).acts(), io.acts()))
                    && failed_in_turn(old(io).acts(), io.acts(), e) && in_time_to_save(e, old(io).acts(), io.acts()) && (e is SaveTargetNotFound ==> prepend is None) && (e is CacheTargetMissing ==> prepend is Digest)
                    && (e is SaveTargetOutdirCanonicalize && H::is_there(*outdir) ==> io.env().fails.contains(Call::Canonicalize)) && if e is SaveTargetNotFound {
                    misses(old(io).acts(), io.acts(), old(io).s().cycle->Some_0, name@) && gave(io.log()) == gave(old(io).log()).push(Msg::Absent(name@))
                } else { gave(io.log()) == gave(old(io).log()) },
                Ok(_) => saved(*old(io), *io, name@, outdir@, prepend),
            },
    {
        let ghost part = Part::Target(name@);
        proof { follows_self(*io); assert(io.went(*old(io), part)); turn_same(io.acts(), 0, 0); }
        let ghost n = tree(self.targets);
        let ghost given = *outdir;
        let ghost a = io.acts();
        // Ensure the outdir exists then canonicalize the path.
        let ghost dir = outdir@;
        let outdir = match io.host.canonicalize(outdir) { Ok(p) => p, Err(_) => { proof { blames_outdir(*old(io), *io); } return Err(Error::SaveTargetOutdirCanonicalize) } };
        if !io.host.is_dir(&outdir) { proof { assert(H::leads_to(given, outdir) && H::no_dir(outdir)); } return Err(Error::SaveTargetOutdir); }
        let ghost io1 = *io;
        proof { assert(io.went(*old(io), part)); }

        let filename = match self.output_filename(&io.host, name, prepend) {
            Ok(f) => f,
            Err(_) => { io.record(Ghost(Label::Missing(name@))); proof { step_went(io1, *io, Label::Missing(name@), part); turn_on(a, a, io.acts().last(), 0, 0); } return Err(Error::CacheTargetMissing); }
        };
        let ghost file = filename@;

        let resolved_filepath = io.host.path_join(&outdir, filename.as_str());
        proof {
            assert(file == saved_as(io.env(), name@, lookup(io.env(), n, name@)->Hit_0, prepend));
            assert(put_at::<H>(given, file, outdir, resolved_filepath));
        }

        // Find out what directory we will be writing the target file to.
        let filepath_dir = match io.host.path_parent(&resolved_filepath) { Some(p) => p, None => return Err(Error::SaveTargetNoParent) };

        // Make sure the filepath we are writing to is in or below outdir.
        if !io.host.path_starts_with(&filepath_dir, &outdir) { proof { assert(H::parent_of(resolved_filepath, filepath_dir)); } return Err(Error::SaveTargetUnsafePath); }

        // Fetch and write the target using a temporary file for an atomic file creation.
        proof { assert(io.went(*old(io), part) && io.acts() == old(io).acts() && gave(io.log()) == gave(old(io).log())); }
        let stream = match self.read_target(io, name)? {
            Some(s) => s,
            None => { proof { misses_in_turn(a, io.acts(), old(io).s().cycle->Some_0, name@); } return Err(Error::SaveTargetNotFound); }
        };
        let ghost s = io.s();
        proof { assert(io.went(*old(io), part)); }
        let ghost io2 = *io;
        let ghost acts2 = io.acts();
        let ghost info = stream.info;
        proof { opens_in_turn(a, acts2, old(io).s().cycle->Some_0, name@, info@); }
        if let Err(_) = io.host.create_dir_all(&filepath_dir, Ghost(outdir)) { return Err(Error::DirCreate); }
        let real_filepath_dir = match io.host.canonicalize(&filepath_dir) { Ok(p) => p, Err(_) => return Err(Error::AbsolutePath) };
        let real_outdir = match io.host.canonicalize(&outdir) { Ok(p) => p, Err(_) => return Err(Error::AbsolutePath) };
        if !io.host.path_starts_with(&real_filepath_dir, &real_outdir) {
            proof { assert(H::parent_of(resolved_filepath, filepath_dir)); assert(leads_out::<H>(filepath_dir, outdir)); }
            return Err(Error::SaveTargetUnsafePath);
        }

        // Create a new temporary file.
        let f = match io.host.temp_in(&real_filepath_dir, Ghost(real_outdir)) { Ok(f) => f, Err(_) => return Err(Error::NamedTempFileCreate) };

        // Write input stream to file, and persist it at the target location.
        let ghost io3 = *io;
        let ghost way = Way { parent: filepath_dir, real: real_filepath_dir, out: outdir, real_out: real_outdir };
        proof { assert(io3.went(*old(io), part)); assert(saved_name(io.env(), name@, info@, file)); }
        let r = stream.into_file(io, f, &resolved_filepath, Ghost(way), Ghost(file));
        proof {
            assert(io.went(io3, part));
            if io.acts() != acts2 { assert(io.acts() == acts2.push(io.acts().last())); assert(in_turn(a, acts2.push(io.acts().last()), 0)); }
        }
        r
    }

    /// The name of the file that `save_target` writes. With the digest in it, there must be such a target.
    // [port, T3] [port, T7] [fix F10]
    fn output_filename(&self, host: &H, name: &TargetName, prepend: Prefix) -> (r: core::result::Result<String, ()>)
        ensures
            match r {
                Ok(f) => f@ == saved_as(host.env(), name@, lookup(host.env(), tree(self.targets), name@)->Hit_0, prepend)
                    && (prepend is Digest ==> lookup(host.env(), tree(self.targets), name@) is Hit),
                Err(_) => prepend is Digest && !(lookup(host.env(), tree(self.targets), name@) is Hit),
            },
    {
        proof { reveal_strlit(""); assert(""@ + name@.resolved =~= name@.resolved); }
        match prepend {
            Prefix::Digest => {
                let target = match self.targets.signed.find_target(host, name, false, Ghost(tree(self.targets))) { Ok(t) => t, Err(_) => return Err(()) };
                // [fix F10] upstream: the digest stands before the whole path
                Ok(insert_digest(host.hex(&target.hashes.sha256).as_str(), name.resolved(), Ghost(host.env()), Ghost(target.hashes.sha256@)))
            }
            Prefix::None => Ok(concat("", name.resolved())),
        }
    }

    /// Prepends the target digest to the name if using consistent snapshots. Returns both the
    /// digest and the filename. (cache.rs)
    // [port, T7] [fix F10]
    fn target_digest_and_filename(&self, host: &H, target: &Target, name: &TargetName, Ghost(y): Ghost<Cycle>) -> (r: (Vec<u8>, String))
        requires y.root().consistent == self.consistent_snapshot,
        ensures r.0@ == target@.sha256, r.1@ == target_file(host.env(), y, name@, target@),
    {
        proof { reveal_strlit(""); assert(""@ + name@.resolved =~= name@.resolved); }
        let sha256 = target.hashes.sha256.clone();
        // [fix F10] upstream: the digest stands before the whole path
        let file = if self.consistent_snapshot { insert_digest(host.hex(&sha256).as_str(), name.resolved(), Ghost(host.env()), Ghost(sha256@)) } else { concat("", name.resolved()) };
        (sha256, file)
    }

    /// Fetches the signed target using `Transport`. Aborts with error if the fetched target is
    /// larger than its signed size. (cache.rs)
    // [port, T2] [port, T4] [port, T5]
    fn fetch_target(&self, io: &mut Io<H>, target: &Target, digest: &Vec<u8>, filename: &str, Ghost(name): Ghost<TName>) -> (r: Result<TransportStream<H>>)
        requires
            old(io).at(None), self.inv(old(io).env(), old(io).s()), old(io).s().cycle->Some_0.opened.contains((name, target@)),
            digest@ == target@.sha256, filename@ == target_file(old(io).env(), old(io).s().cycle->Some_0, name, target@),
            // It was looked up just now.
            old(io).acts().len() > 0, old(io).acts().last().0 == Label::Open(name, target@),
        ensures
            io.at(None), io.went(*old(io), Part::Target(name)), io.s() == old(io).s(), gave(io.log()) == gave(old(io).log()),
            match r {
                Err(e) => host_call(e) is None && (e is JoinUrl ==> io.acts() == old(io).acts()) && failed_in_turn(old(io).acts(), io.acts(), e) && heard_out(old(io).acts(), io.acts()) && !of_saving(e) && io.blames(*old(io), e)
                    || e is InvalidTargetName && io.idle(*old(io)) && failed_in_turn(old(io).acts(), io.acts(), e) && !(io.env().below)(address(io.env(), io.s().cycle->Some_0, Want::Target(name, target@)), self.targets_base_url@),
                Ok(s) => s.live() && s.awaited(io.acts(), Want::Target(name, target@)) && s.stream@ == Seq::<u8>::empty() && s.max_size == target.length && hash_of(s.digest) == Some(digest@)
                    && io.acts().len() == old(io).acts().len() + 1
                    && (io.acts().last().0 matches Label::Ask(w, _) && w == Want::Target(name, target@)),
            },
    {
        let ghost want = Want::Target(name, target@);
        proof { follows_self(*io); turn_same(io.acts(), 0, 0); }
        let url = match io.host.url_join(&self.targets_base_url, filename) { Some(u) => u, None => { proof { blames_join(*old(io), *io, want); } return Err(Error::JoinUrl); } };
        // [port, T3] `targets_base_url` ends with a slash since `parse_url`
        if !io.host.url_starts_with(&url, &self.targets_base_url) { return Err(Error::InvalidTargetName); }
        let r = fetch_sha256(io, &url, target.length, digest, Ghost(want));
        proof {
            if r is Err {
                let (a, ask) = (old(io).acts(), (Label::Ask(want, url@), old(io).s()));
                turn_on(a, a, ask, 0, 0);
                turn_on(a, a.push(ask), io.acts().last(), 0, 0);
            }
        }
        r
    }
}

/// The target is looked up, comes in, and is put in its place; nothing else is done.
pub open spec fn saved<H: Host>(old: Io<H>, io: Io<H>, name: TName, dir: Place, prepend: Prefix) -> bool {
    let y = old.s().cycle->Some_0;
    &&& y.tree matches Some(n) && lookup(io.env(), n, name) matches Found::Hit(i) && opens(old.acts(), io.acts(), y, name, i)
        && io.acts().len() == old.acts().len() + lead(y) + 3
        && (io.acts().last().0 matches Label::Save(n2, i2, d, file, bytes) && n2 == name && i2 == i && d == dir && file == saved_as(io.env(), name, i, prepend)
            && (io.env().sha256)(bytes) == i.sha256 && gave(io.log()) == gave(old.log()).push(Msg::Saved(name, dir, file, bytes)))
}

/// Below the targets file is a delegated role that is no longer fresh at `at`.
pub open spec fn role_ends(n: Node, at: Time) -> bool {
    exists|i: int| 0 <= i < n.kids.len() && #[trigger] n.kids[i] is Some && !fresh_tree(n.kids[i]->Some_0, at)
}

/// `at` is the date of this file, or of a delegated role: nothing expires before `at`, so a role that is not fresh then ends then.
pub open spec fn ends_first(role: RoleType, at: Time, y: Cycle) -> bool {
    y.timestamp matches Some(ts) && y.snapshot matches Some(sn) && y.targets matches Some(t) && match role {
        RoleType::Root => at == y.root().expires,
        RoleType::Timestamp => at == ts.doc.signed.expires,
        RoleType::Snapshot => at == sn.doc.signed.expires,
        RoleType::Targets => at == t.doc.signed.expires,
        RoleType::DelegatedTargets => y.tree matches Some(n) && role_ends(n, at),
    }
}

/// The earliest date of the metadata, and whose it is.
// [port, T7]
fn earliest(root: &Signed<schema::Root>, timestamp: &Signed<TimestampRole>, snapshot: &Signed<schema::Snapshot>, targets: &Signed<schema::Targets>)
    -> (r: (schema::Timestamp, RoleType))
    ensures
        match r.1 {
            RoleType::Root => r.0 == root@.signed.expires, RoleType::Timestamp => r.0 == timestamp@.signed.expires, RoleType::Snapshot => r.0 == snapshot@.signed.expires,
            RoleType::Targets => r.0 == targets@.signed.expires,
            RoleType::DelegatedTargets => role_ends(tree(*targets), r.0 as int),
        },
        forall|t: Time| t < r.0 <==> t < root@.signed.expires && t < timestamp@.signed.expires && t < snapshot@.signed.expires
            && #[trigger] fresh_tree(tree(*targets), t),
{
    // [fix F8]: the delegated roles count too; upstream takes the dates of the four top-level files only
    let below = targets.signed.earliest_expiration(Ghost(tree(*targets)));
    let (mut at, mut role) = (root.signed.expires, RoleType::Root);
    if timestamp.signed.expires < at { at = timestamp.signed.expires; role = RoleType::Timestamp; }
    if snapshot.signed.expires < at { at = snapshot.signed.expires; role = RoleType::Snapshot; }
    if targets.signed.expires < at { at = targets.signed.expires; role = RoleType::Targets; }
    if below < at { at = below; role = RoleType::DelegatedTargets; }
    proof {
        let n = tree(*targets);
        assert(n.doc == targets@);
        assert(!fresh_tree(n, below as int));
    }
    (at, role)
}

} // verus!
