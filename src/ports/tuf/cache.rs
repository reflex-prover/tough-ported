//! Port of tough/src/cache.rs: copying a repository, or a part of it, into directories of the caller.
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
use super::map::Same;
use super::repository::*;
use super::schema::de::root_from_slice;
use super::schema::verify::unverified;
use super::schema::{self, Signed, TargetName, has_role, has_target, tree};
use super::text::{concat, file_name, to_decimal};

verus! {

broadcast use {io_facts, host_facts, out_same, out_on, out_later, copied_on, no_roots_on, walks_on};

/// The older roots of one walk back, newest first: file names, contents and where the cycle has them.
pub open spec fn walked(y: Cycle, v: Seq<(u64, Vec<u8>)>, from: int) -> bool {
    &&& 0 <= from && y.older.len() == from + v.len()
    &&& forall|i: int| 0 <= i < v.len() ==> (#[trigger] v[i]).0 == y.older[from + i].doc.signed.version && v[i].1@ == y.older[from + i].bytes
}

/// The names that the caller gives.
pub open spec fn given_names(v: Seq<String>) -> Seq<Name> { v.map_values(|s: String| s@) }

pub open spec fn given_subset(v: Option<&Vec<String>>) -> Option<Seq<Name>> { match v { Some(l) => Some(given_names(l@)), None => None } }

pub open spec fn asked_in(env: Env, y: Cycle, metadata: Place, targets: Place, subset: Option<&Vec<String>>, roots: bool) -> Asked {
    Asked { env, tree: y.tree, digests: y.root().consistent, metadata, targets: Some(targets), subset: given_subset(subset), roots }
}

/// Each older root leads to the one that was found before it, and the first to the root that the cycle began with.
pub open spec fn leads_up(e: Env, v: Seq<(u64, Vec<u8>)>, first: Bytes) -> bool {
    forall|i: int| 0 <= i < v.len() ==> next_roots(e, (#[trigger] v[i]).1@, if i == 0 { first } else { v[i - 1].1@ })
}

/// The file of version `v`, among the roots that the cycle went through (`newer` than its first one, which has version `trusted`) and the
/// `older` ones.
spec fn root_at(trusted: int, first: Bytes, newer: Seq<(u64, Vec<u8>)>, older: Seq<(u64, Vec<u8>)>) -> spec_fn(int) -> Bytes {
    |v: int| if v > trusted { newer[v - trusted - 1].1@ } else if v == trusted { first } else { older[trusted - 1 - v].1@ }
}

/// The files of versions `lo` to `hi` lead from one to the next.
spec fn all_next(e: Env, f: spec_fn(int) -> Bytes, lo: int, hi: int) -> bool { forall|v: int, w: int| lo <= v && w == v + 1 && w <= hi ==> next_roots(e, #[trigger] f(v), #[trigger] f(w)) }

/// The roots that went out are of these files.
spec fn roots_out(a: Seq<Msg>, b: Seq<Msg>, f: spec_fn(int) -> Bytes, lo: int, hi: int) -> bool {
    forall|j: int| a.len() <= j < b.len() ==> ((#[trigger] b[j]) matches Msg::Copy(Kind::Root(v), _, _, bytes) ==> lo <= v <= hi && bytes == f(v as int))
}

proof fn roots_out_on(a: Seq<Msg>, b: Seq<Msg>, c: Seq<Msg>, f: spec_fn(int) -> Bytes, lo: int, hi: int)
    requires
        roots_out(a, b, f, lo, hi), a.len() <= b.len(),
        c == b || c == b.push(c.last()) && (c.last() matches Msg::Copy(Kind::Root(v), _, _, bytes) ==> lo <= v <= hi && bytes == f(v as int)),
    ensures roots_out(a, c, f, lo, hi),
{
    assert forall|j: int| a.len() <= j < c.len() implies ((#[trigger] c[j]) matches Msg::Copy(Kind::Root(v), _, _, bytes) ==> lo <= v <= hi && bytes == f(v as int)) by {
        if j < b.len() { assert(c[j] == b[j]); }
    }
}

proof fn out_in_chain(e: Env, a: Seq<Msg>, b: Seq<Msg>, f: spec_fn(int) -> Bytes, lo: int, hi: int)
    requires roots_out(a, b, f, lo, hi), all_next(e, f, lo, hi),
    ensures one_chain(e, a, b),
{
}

/// The file at which the walk back is.
pub open spec fn reached_at(v: Seq<(u64, Vec<u8>)>, first: Bytes) -> Bytes { if v.len() == 0 { first } else { v.last().1@ } }

/// One more older root.
proof fn one_older(e: Env, y: Cycle, z: Cycle, v: Seq<(u64, Vec<u8>)>, x: (u64, Vec<u8>), doc: spec::Signed<Root>, next: spec::Signed<Root>, from: int, trusted: u64, first: Bytes)
    requires
        walked(y, v, from), leads_up(e, v, first), x.0 + 1 <= trusted, counts_down(v, trusted, (x.0 + 1) as u64),
        z.older == y.older.push(File { bytes: x.1@, doc }), doc.signed.version == x.0,
        root_of(e, x.1@) == Some(doc), root_of(e, reached_at(v, first)) == Some(next), succeeds(e, doc.signed, next), !repeats(next.sigs),
    ensures
        walked(z, v.push(x), from), leads_up(e, v.push(x), first), counts_down(v.push(x), trusted, x.0), reached_at(v.push(x), first) == x.1@,
        known_newer(z, z.older.len() as int, doc),
{
    let w = v.push(x);
    assert(z.older[z.older.len() - 1].doc == doc);
    assert forall|i: int| 0 <= i < w.len() implies (#[trigger] w[i]).0 == z.older[from + i].doc.signed.version && w[i].1@ == z.older[from + i].bytes by {
        if i < v.len() { assert(w[i] == v[i]); assert(z.older[from + i] == y.older[from + i]); }
    }
    assert forall|i: int| 0 <= i < w.len() implies (#[trigger] w[i]).0 == trusted - 1 - i by { if i < v.len() { assert(w[i] == v[i]); } }
    assert forall|i: int| 0 <= i < w.len() implies next_roots(e, (#[trigger] w[i]).1@, if i == 0 { first } else { w[i - 1].1@ }) by {
        if i > 0 { assert(w[i - 1] == v[i - 1]); }
        if i < v.len() { assert(w[i] == v[i]); }
    }
}

/// All the roots that a cache writes lead from one to the next.
proof fn whole_chain(e: Env, y: Cycle, first: Bytes, newer: Seq<(u64, Vec<u8>)>, older: Seq<(u64, Vec<u8>)>, trusted: int)
    requires root_files(e, y, first, newer), leads_up(e, older, first),
    ensures all_next(e, root_at(trusted, first, newer, older), trusted - older.len(), trusted + newer.len()),
{
    let f = root_at(trusted, first, newer, older);
    assert forall|v: int, w: int| trusted - older.len() <= v && w == v + 1 && w <= trusted + newer.len() implies next_roots(e, #[trigger] f(v), #[trigger] f(w)) by {
        if v >= trusted {
            let i = v - trusted;
            assert(newer[i].1@ == f(w));
            if i > 0 { assert(newer[i - 1].1@ == y.chain[i].bytes); }
        } else {
            let i = trusted - 1 - v;
            assert(older[i].1@ == f(v));
        }
    }
}

/// The error is about a name that the caller gives.
pub open spec fn bad_name(e: Env, err: Error, subset: Option<Seq<Name>>) -> bool {
    subset matches Some(l) && exists|j: int| 0 <= j < l.len() && resolve(e, #[trigger] l[j]) is None && of_name(e, l[j], err)
}

/// The client made the directories itself: if one of them is not found, a call that may fail is why.
pub open spec fn made(e: Env, err: Error) -> bool { err is SaveTargetOutdirCanonicalize ==> e.fails.contains(Call::Canonicalize) }

/// The older roots go back from the first one of the cycle, one version at a time, to `ver`.
pub open spec fn counts_down(v: Seq<(u64, Vec<u8>)>, trusted: u64, ver: u64) -> bool {
    v.len() == trusted - ver && forall|i: int| 0 <= i < v.len() ==> (#[trigger] v[i]).0 == trusted - 1 - i
}

impl<H: Host> Repository<H> {
    /// Between two moments of a copy: the same cycle, and only copies and saved targets went out.
    pub open spec fn copying(&self, io: Io<H>, old: Io<H>, x: Asked) -> bool {
        &&& io.at(None) && io.went(old, Part::Cache(x)) && self.inv(io.env(), io.s()) && io.s().cycle is Some
        &&& keeps(old.s().cycle->Some_0, io.s().cycle->Some_0) && more_out(x, gave(old.log()), gave(io.log()))
    }

    /// Cache an entire or partial repository to disk, including all required metadata.
    /// The cached repo will be local, using filesystem paths.
    ///
    /// * `metadata_outdir` is the directory where cached metadata files will be saved.
    /// * `targets_outdir` is the directory where cached targets files will be saved.
    /// * `targets_subset` is the list of targets to include in the cached repo. If no subset is
    ///   specified (`None`), then *all* targets are included in the cache.
    /// * `cache_root_chain` specifies whether or not we will cache all versions of `root.json`.
    ///   Versions from the trusted root through the current one are written as they were verified
    ///   during load. Older versions are fetched from the repository and cannot be authenticated
    ///   against the trusted root, so a cached version older than the trusted root must not be
    ///   used as a trust anchor.
    // [port, T2] [port, T4] [port, T5] [port, T7]
    pub fn cache(&self, io: &mut Io<H>, metadata_outdir: &H::Path, targets_outdir: &H::Path, targets_subset: Option<&Vec<String>>, cache_root_chain: bool)
        -> (r: Result<()>)
        requires H::named(*metadata_outdir), H::named(*targets_outdir), old(io).at(None), self.inv(old(io).env(), old(io).s()),
        ensures
            self.copying(*io, *old(io), asked_in(io.env(), old(io).s().cycle->Some_0, metadata_outdir@, targets_outdir@, targets_subset, cache_root_chain)),
            one_chain(io.env(), gave(old(io).log()), gave(io.log())),
            match r {
                Ok(_) => {
                    let (y, a, b) = (old(io).s().cycle->Some_0, gave(old(io).log()), gave(io.log()));
                    &&& metadata_kept(io.env(), y, a, b, metadata_outdir@) && targets_kept(io.env(), y, a, b, targets_outdir@, given_subset(targets_subset))
                    &&& cache_root_chain ==> roots_kept(io.env(), y, a, b, metadata_outdir@)
                    // The targets are written first, then the metadata, then the roots, and no write failed.
                    &&& done_in_turn(old(io).acts(), io.acts(), 0, 2)
                }
                Err(e) => made(io.env(), e) && failed_in_turn(old(io).acts(), io.acts(), e) && in_its_time(e, old(io).acts(), io.acts()) && {
                    ||| io.blames(*old(io), e) || bad_name(io.env(), e, given_subset(targets_subset))
                    ||| target_misplaced::<H>(io.env(), old(io).s().cycle->Some_0, asked_in(io.env(), old(io).s().cycle->Some_0, metadata_outdir@, targets_outdir@, targets_subset, cache_root_chain), e, *targets_outdir)
                    ||| copy_misplaced::<H>(io.env(), old(io).s().cycle->Some_0, e, *metadata_outdir, cache_root_chain)
                } && (of_file(old(io).s().cycle->Some_0, e) || e is CacheDirectoryCreate) && (e is JoinUrl ==> cache_root_chain || just_opened(old(io).acts(), io.acts()))
                    // The links of a directory are followed for a target that was asked for, or for the metadata once every target is there.
                    && (e is AbsolutePath && heard_out(old(io).acts(), io.acts())
                        ==> targets_kept(io.env(), old(io).s().cycle->Some_0, gave(old(io).log()), gave(io.log()), targets_outdir@, given_subset(targets_subset))),
            },
    {
        let ghost (e, y, a) = (io.env(), io.s().cycle->Some_0, gave(io.log()));
        let ghost dir = targets_outdir@;
        let ghost x = asked_in(e, y, metadata_outdir@, targets_outdir@, targets_subset, cache_root_chain);
        proof { follows_self(*io); assert(io.went(*old(io), Part::Cache(x))); turn_same(io.acts(), 0, 0); }
        // Create the output directories if the do not exist.
        if let Err(_) = io.host.create_dir_all(metadata_outdir, Ghost(*metadata_outdir)) { return Err(Error::CacheDirectoryCreate); }
        if let Err(_) = io.host.create_dir_all(targets_outdir, Ghost(*targets_outdir)) { return Err(Error::CacheDirectoryCreate); }
        proof { assert(self.copying(*io, *old(io), x)); }

        // Fetch targets and save them to the outdir
        if let Some(target_list) = targets_subset {
            let ghost l = given_names(target_list@);
            let mut i = 0;
            while i < target_list.len()
                invariant
                    done_in_turn(old(io).acts(), io.acts(), 0, 0), H::is_there(*targets_outdir), H::named(*targets_outdir), 0 <= i <= target_list@.len(), self.copying(*io, *old(io), x), no_roots(a, gave(io.log())), dir == targets_outdir@, l == given_names(target_list@),
                    e == io.env(), y == old(io).s().cycle->Some_0, a == gave(old(io).log()),
                    given_subset(targets_subset) == Some(l), x == asked_in(e, y, metadata_outdir@, dir, targets_subset, cache_root_chain),
                    forall|j: int| 0 <= j < i ==> resolve(e, #[trigger] l[j]) is Some
                        && target_kept(e, y, a, gave(io.log()), TName { raw: l[j], resolved: resolve(e, l[j])->Some_0 }, dir),
                decreases target_list@.len() - i,
            {
                proof { assert(l[i as int] == target_list@[i as int]@); }
                let target_name = TargetName::new(&io.host, target_list[i].clone())?;
                let ghost b = gave(io.log());
                proof { assert(l.contains(target_name@.raw)); }
                self.cache_target(io, targets_outdir, &target_name, Ghost(*old(io)), Ghost(x))?;
                proof {
                    assert forall|j: int| 0 <= j < i + 1 implies resolve(e, #[trigger] l[j]) is Some
                        && target_kept(e, y, a, gave(io.log()), TName { raw: l[j], resolved: resolve(e, l[j])->Some_0 }, dir) by {
                        if j < i { kept_later(e, y, a, a, b, gave(io.log()), TName { raw: l[j], resolved: resolve(e, l[j])->Some_0 }, dir); }
                    }
                }
                i += 1;
            }
        } else {
            let mut names: Vec<&TargetName> = Vec::new();
            let ghost n = tree(self.targets);
            self.targets.signed.target_names(&mut names, Ghost(n));
            let mut i = 0;
            while i < names.len()
                invariant
                    done_in_turn(old(io).acts(), io.acts(), 0, 0), H::is_there(*targets_outdir), H::named(*targets_outdir), 0 <= i <= names@.len(), self.copying(*io, *old(io), x), no_roots(a, gave(io.log())), dir == targets_outdir@, n == tree(self.targets), y.tree == Some(n),
                    x.targets == Some(dir), x.subset is None, x == asked_in(e, y, metadata_outdir@, dir, targets_subset, cache_root_chain),
                    e == io.env(), y == old(io).s().cycle->Some_0, a == gave(old(io).log()),
                    forall|j: int| 0 <= j < i ==> target_kept(e, y, a, gave(io.log()), (#[trigger] names@[j])@, dir), forall|j: int| 0 <= j < names@.len() ==> lists(n, (#[trigger] names@[j])@),
                decreases names@.len() - i,
            {
                // [port, T1] upstream collects the names in a map: each one once
                if !named_before(&names, i) {
                    let ghost b = gave(io.log());
                    self.cache_target(io, targets_outdir, names[i], Ghost(*old(io)), Ghost(x))?;
                    proof {
                        assert forall|j: int| 0 <= j < i implies target_kept(e, y, a, gave(io.log()), (#[trigger] names@[j])@, dir) by {
                            kept_later(e, y, a, a, b, gave(io.log()), names@[j]@, dir);
                        }
                    }
                }
                i += 1;
            }
            proof {
                assert forall|name: TName| #[trigger] lists(n, name) implies target_kept(e, y, a, gave(io.log()), name, dir) by {
                    assert(has_target(names@, 0, name));
                    let j = choose|j: int| 0 <= j < names@.len() && (#[trigger] names@[j])@ == name;
                }
            }
        }
        let ghost subset = given_subset(targets_subset);
        let ghost b = gave(io.log());
        proof { assert(targets_kept(e, y, a, b, dir, subset)); }

        let done = self.metadata_and_roots(io, metadata_outdir, cache_root_chain, Ghost(*old(io)), Ghost(x));
        proof { all_later(e, y, a, a, b, gave(io.log()), dir); }
        done
    }

    /// [port, T3] the end of `cache` and of `cache_metadata`, which upstream writes out twice.
    // [port, T5]
    fn metadata_and_roots(&self, io: &mut Io<H>, metadata_outdir: &H::Path, cache_root_chain: bool, Ghost(first): Ghost<Io<H>>, Ghost(x): Ghost<Asked>) -> (r: Result<()>)
        requires H::is_there(*metadata_outdir), H::named(*metadata_outdir), self.copying(*old(io), first, x), x.metadata == metadata_outdir@, x.roots == cache_root_chain,
            done_in_turn(first.acts(), old(io).acts(), 0, 0), no_roots(gave(first.log()), gave(old(io).log())),
        ensures
            self.copying(*io, first, x), gave(old(io).log()).is_prefix_of(gave(io.log())), one_chain(io.env(), gave(first.log()), gave(io.log())),
            match r {
                Ok(_) => {
                    let (y, a, b) = (first.s().cycle->Some_0, gave(first.log()), gave(io.log()));
                    metadata_kept(io.env(), y, a, b, metadata_outdir@) && (cache_root_chain ==> roots_kept(io.env(), y, a, b, metadata_outdir@))
                        && done_in_turn(first.acts(), io.acts(), 0, 2)
                }
                Err(e) => made(io.env(), e) && failed_in_turn(first.acts(), io.acts(), e)
                    && (io.blames(first, e) || copy_misplaced::<H>(io.env(), first.s().cycle->Some_0, e, *metadata_outdir, x.roots)) && of_writing(e) && (e is JoinUrl ==> x.roots),
            },
    {
        let ghost (e, y, a, a1, dir) = (io.env(), first.s().cycle->Some_0, gave(first.log()), gave(io.log()), metadata_outdir@);
        let ghost y1 = io.s().cycle->Some_0;
        proof { follows_self(*io); }
        // Cache all metadata
        let ghost acts1 = io.acts();
        let done = self.cache_metadata_impl(io, metadata_outdir, Ghost(x));
        proof {
            turn_later(first.acts(), acts1, io.acts(), 0, 0, 1);
            no_roots_later(a, a1, gave(io.log()));
            if let Err(err) = done { misplaced_in::<H>(e, y, y1, err, *metadata_outdir, x.roots); }
        }
        done?;
        let ghost b = gave(io.log());
        let ghost acts2 = io.acts();
        proof { all_later(e, y, a, a1, b, b, dir); kept_in(e, y, y1, a1, b, dir); assert(metadata_kept(e, y, a1, b, dir)); }

        if cache_root_chain {
            let done = self.cache_root_chain(io, metadata_outdir, Ghost(x));
            proof {
                turn_later(first.acts(), acts2, io.acts(), 0, 1, 2);
                chain_later(e, a, b, gave(io.log()));
                if let Err(err) = done { misplaced_in::<H>(e, y, y1, err, *metadata_outdir, x.roots); }
            }
            done?;
            proof {
                let c = gave(io.log());
                kept_in(e, y, y1, b, c, dir);
                assert forall|v: nat| 1 <= v <= y.root().version implies #[trigger] copied(e, y, b, c, Kind::Root(v), dir) by {
                    assert(copied(e, y1, b, c, Kind::Root(v), dir));
                }
                all_later(e, y, a, b, c, c, dir);
                all_later(e, y, a, a, b, c, dir);
            }
        }
        Ok(())
    }

    /// Cache only a repository's metadata files (snapshot, targets, timestamp), including any
    /// delegated targets metadata.  The cached files will be saved to the local filesystem.
    // [port, T2] [port, T4] [port, T5]
    pub fn cache_metadata(&self, io: &mut Io<H>, metadata_outdir: &H::Path, cache_root_chain: bool) -> (r: Result<()>)
        requires H::named(*metadata_outdir), old(io).at(None), self.inv(old(io).env(), old(io).s()),
        ensures
            self.copying(*io, *old(io), Asked { env: io.env(), tree: old(io).s().cycle->Some_0.tree, digests: old(io).s().cycle->Some_0.root().consistent, metadata: metadata_outdir@, targets: None, subset: None, roots: cache_root_chain }),
            one_chain(io.env(), gave(old(io).log()), gave(io.log())),
            match r {
                Ok(_) => {
                    let (y, a, b) = (old(io).s().cycle->Some_0, gave(old(io).log()), gave(io.log()));
                    metadata_kept(io.env(), y, a, b, metadata_outdir@) && (cache_root_chain ==> roots_kept(io.env(), y, a, b, metadata_outdir@))
                        && done_in_turn(old(io).acts(), io.acts(), 0, 2)
                }
                Err(e) => made(io.env(), e) && failed_in_turn(old(io).acts(), io.acts(), e) && in_its_time(e, old(io).acts(), io.acts())
                    && (io.blames(*old(io), e) || copy_misplaced::<H>(io.env(), old(io).s().cycle->Some_0, e, *metadata_outdir, cache_root_chain)) && of_copying(e) && (e is JoinUrl ==> cache_root_chain),
            },
    {
        let ghost x = Asked { env: io.env(), tree: io.s().cycle->Some_0.tree, digests: io.s().cycle->Some_0.root().consistent, metadata: metadata_outdir@, targets: None, subset: None, roots: cache_root_chain };
        proof { follows_self(*io); assert(io.went(*old(io), Part::Cache(x))); turn_same(io.acts(), 0, 0); }
        // Create the output directory if it does not exist.
        if let Err(_) = io.host.create_dir_all(metadata_outdir, Ghost(*metadata_outdir)) { return Err(Error::CacheDirectoryCreate); }
        proof { assert(self.copying(*io, *old(io), x)); }
        self.metadata_and_roots(io, metadata_outdir, cache_root_chain, Ghost(*old(io)), Ghost(x))
    }

    /// Cache repository metadata files, including delegated targets metadata
    // [port, T2] [port, T4] [port, T5] [port, T7]
    fn cache_metadata_impl(&self, io: &mut Io<H>, metadata_outdir: &H::Path, Ghost(x): Ghost<Asked>) -> (r: Result<()>)
        requires H::is_there(*metadata_outdir), H::named(*metadata_outdir), old(io).at(None), self.inv(old(io).env(), old(io).s()), x.metadata == metadata_outdir@,
        ensures
            io.at(None), io.went(*old(io), Part::Cache(x)), io.s() == old(io).s(), more_out(x, gave(old(io).log()), gave(io.log())), no_roots(gave(old(io).log()), gave(io.log())),
            match r {
                Ok(_) => metadata_kept(io.env(), io.s().cycle->Some_0, gave(old(io).log()), gave(io.log()), metadata_outdir@) && done_in_turn(old(io).acts(), io.acts(), 1, 1) && stage(io.acts().last().0) == 1,
                Err(e) => made(io.env(), e) && failed_from(old(io).acts(), io.acts(), e, 1)
                    && (io.blames(*old(io), e) || copy_misplaced::<H>(io.env(), io.s().cycle->Some_0, e, *metadata_outdir, x.roots)) && of_writing(e) && !(e is JoinUrl),
            },
    {
        let ghost (e, y, a, dir) = (io.env(), io.s().cycle->Some_0, gave(io.log()), metadata_outdir@);
        let ghost n = tree(self.targets);
        proof { follows_self(*io); assert(io.went(*old(io), Part::Cache(x))); turn_same(io.acts(), 1, 1); }
        write_metadata_file(io, metadata_outdir, self.snapshot_filename().as_str(), &self.snapshot_bytes, Ghost(Kind::Snapshot), Ghost(x))?;
        write_metadata_file(io, metadata_outdir, self.targets_filename().as_str(), &self.targets_bytes, Ghost(Kind::Targets), Ghost(x))?;
        write_metadata_file(io, metadata_outdir, "timestamp.json", &self.timestamp_bytes, Ghost(Kind::Timestamp), Ghost(x))?;

        let mut names: Vec<&String> = Vec::new();
        self.targets.signed.role_names(&mut names, Ghost(n));
        let mut i = 0;
        while i < names.len()
            invariant
                done_in_turn(old(io).acts(), io.acts(), 1, 1), stage(io.acts().last().0) == 1, H::is_there(*metadata_outdir), H::named(*metadata_outdir), 0 <= i <= names@.len(), io.at(None), io.went(*old(io), Part::Cache(x)), no_roots(a, gave(io.log())), io.s() == old(io).s(), self.inv(io.env(), io.s()),
                more_out(x, gave(old(io).log()), gave(io.log())), n == tree(self.targets), y == io.s().cycle->Some_0, e == io.env(), a == gave(old(io).log()),
                dir == metadata_outdir@, x.metadata == dir,
                copied(e, y, a, gave(io.log()), Kind::Snapshot, dir), copied(e, y, a, gave(io.log()), Kind::Targets, dir),
                copied(e, y, a, gave(io.log()), Kind::Timestamp, dir),
                forall|j: int| 0 <= j < i && hangs(n, (#[trigger] names@[j])@) ==> copied(e, y, a, gave(io.log()), Kind::Role(names@[j]@), dir),
            decreases names@.len() - i,
        {
            let name = names[i];
            let ghost k = Kind::Role(name@);
            proof {
                if hangs(n, name@) { let y1 = hung(n, y.accepted, name@); assert(self.delegated_metadata_bytes@.contains_key(name@)); }
            }
            let ghost io0 = *io;
            if let Some(filename) = self.delegated_filename(&io.host, name) {
                if let Some(bytes) = self.delegated_metadata_bytes.get(name) {
                    let outpath = io.host.path_join(metadata_outdir, filename.as_str());
                    proof {
                        let v = y.snapshot->Some_0.doc.signed.meta[role_json(name@)].version;
                        let enc = (io.env().encode)(name@);
                        assert(hangs_as(n, y.accepted, name@, bytes@));
                        own_file(y.root().consistent, v, enc);
                        assert(filename@ == role_file(y.root().consistent, v, enc));
                        assert(copy_name(io.env(), y, k) == role_file(y.root().consistent, v, enc)) by {
                            assert(decimal(v) + "."@ + (enc + ".json"@) == role_file(true, v, enc));
                        }
                    }
                    let done = io.write_out(&outpath, bytes, Ghost(k), Ghost(*metadata_outdir), Ghost(filename@));
                    proof {
                        if done is Ok {
                            step_went(io0, *io, Label::Copied(k, dir, filename@, bytes@), Part::Cache(x));
                            assert(gave(io.log()) =~= gave(io0.log()).push(Msg::Copy(k, dir, filename@, bytes@)));
                            copied_now(e, y, a, gave(io0.log()), k, dir, bytes@);
                        } else { step_went(io0, *io, Label::Torn(k, dir, filename@), Part::Cache(x)); }
                        assert(io.went(*old(io), Part::Cache(x)));
                        turn_on(old(io).acts(), io0.acts(), io.acts().last(), 1, 1);
                    }
                    if let Err(_) = done { return Err(Error::CacheFileWrite); }
                }
            }
            i += 1;
        }
        proof {
            assert forall|r: Name| #[trigger] hangs(n, r) implies copied(e, y, a, gave(io.log()), Kind::Role(r), dir) by {
                assert(has_role(names@, 0, r));
                let j = choose|j: int| 0 <= j < names@.len() && (#[trigger] names@[j])@ == r;
            }
        }

        Ok(())
    }

    /// [port, T3] the body of that loop: the root of version `ver`, which is before `newer_root`.
    #[verifier::spinoff_prover]
    // [port, T2] [port, T4] [port, T5]
    fn older_root(&self, io: &mut Io<H>, newer_root: &Signed<schema::Root>, ver: u64, Ghost(x): Ghost<Asked>, Ghost(a0): Ghost<Acts>) -> (r: Result<(Signed<schema::Root>, Vec<u8>)>)
        requires
            old(io).at(None), self.inv(old(io).env(), old(io).s()), x.roots, done_in_turn(a0, old(io).acts(), 2, 2), stage(old(io).acts().last().0) >= 1,
            0 < ver, ver + 1 == newer_root@.signed.version, known_newer(old(io).s().cycle->Some_0, old(io).s().cycle->Some_0.older.len() as int, newer_root@),
            signed_for(old(io).env(), newer_root@.signed, Top::Root, Body::Root(newer_root@.signed), newer_root@.sigs), !repeats(newer_root@.sigs),
        ensures
            self.copying(*io, *old(io), x), gave(io.log()) == gave(old(io).log()),
            match r {
                Ok((root, data)) => {
                    let y = old(io).s().cycle->Some_0;
                    &&& done_in_turn(a0, io.acts(), 2, 2) && stage(io.acts().last().0) >= 1 && io.s().cycle->Some_0.older == y.older.push(File { bytes: data@, doc: root@ })
                    &&& root_of(io.env(), data@) == Some(root@) && root@.signed.version == ver && !repeats(root@.sigs)
                    &&& signed_for(io.env(), root@.signed, Top::Root, Body::Root(root@.signed), root@.sigs) && succeeds(io.env(), root@.signed, newer_root@)
                },
                Err(e) => made(io.env(), e) && failed_from(a0, io.acts(), e, 2) && host_call(e) is None && io.blames(*old(io), e),
            },
    {
        proof { follows_self(*io); assert(io.went(*old(io), Part::Cache(x))); }
        let filename = concat(to_decimal(ver).as_str(), ".root.json");
        let ghost want = Want::OlderRoot(newer_root@);
        let url = match io.host.url_join(&self.metadata_base_url, filename.as_str()) { Some(u) => u, None => { proof { blames_join(*old(io), *io, want); } return Err(Error::JoinUrl); } };
        let ghost s = io.s();
        proof { assert(part_of(want) == Part::Older); }
        proof { ask_in_turn(a0, io.acts(), (Label::Ask(want, url@), s), want, 2, 2); }
        let stream = fetch_max_size(io, &url, self.limits.max_root_size, Ghost(want));
        proof { assert(io.went(*old(io), Part::Cache(x))); assert(stream is Err ==> io.s() == s); }
        let data = stream?.into_vec(io, Ghost(want));
        proof { assert(io.went(*old(io), Part::Cache(x))); assert(data is Err ==> io.s() == s); }
        let data = data?;
        proof { assert(without(io.s(), want) == s); }
        let root = match root_from_slice(&io.host, &data) {
            Some(r) => r,
            None => { return Err(io.refuse(Ghost(want), Ghost(data@), Ghost(Reason::Malformed), Error::ParseMetadata)); }
        };
        if root.signed.version.get() != ver {
            return Err(io.refuse(Ghost(want), Ghost(data@), Ghost(Reason::Version), Error::VersionMismatch));
        }
        if let Err(err) = root.signed.verify_role(&io.host, &root) {
            return Err(io.refuse(Ghost(want), Ghost(data@), Ghost(unverified(err, Body::Root(root@.signed))), Error::VerifyMetadata));
        }
        if let Err(err) = root.signed.verify_role(&io.host, newer_root) {
            return Err(io.refuse(Ghost(want), Ghost(data@), Ghost(unverified(err, Body::Root(newer_root@.signed))), Error::VerifyMetadata));
        }
        let ghost f = File { bytes: data@, doc: root@ };
        io.record(Ghost(Label::OlderRoot(newer_root@, f)));
        proof {
            assert(io.went(*old(io), Part::Cache(x)));
            assert(io.s().cycle->Some_0.older == s.cycle->Some_0.older.push(f));
            self.inv_kept(io.env(), s, io.s());
        }
        Ok((root, data))
    }

    /// [port, T3] the first loop of `cache_root_chain`: the roots older than the first one of the cycle, newest first.
    #[verifier::spinoff_prover]
    // [port, T2] [port, T4] [port, T5]
    fn older_roots(&self, io: &mut Io<H>, trusted_root: Signed<schema::Root>, Ghost(x): Ghost<Asked>) -> (r: Result<Vec<(u64, Vec<u8>)>>)
        requires
            old(io).at(None), self.inv(old(io).env(), old(io).s()), stage(old(io).acts().last().0) >= 1, x.roots, root_of(old(io).env(), self.trusted_root_bytes@) == Some(trusted_root@),
        ensures
            self.copying(*io, *old(io), x), gave(io.log()) == gave(old(io).log()),
            match r {
                Ok(v) => done_in_turn(old(io).acts(), io.acts(), 2, 2) && walked(io.s().cycle->Some_0, v@, old(io).s().cycle->Some_0.older.len() as int)
                    && counts_down(v@, trusted_root.signed.version@, 1) && leads_up(io.env(), v@, self.trusted_root_bytes@),
                Err(e) => made(io.env(), e) && failed_from(old(io).acts(), io.acts(), e, 2) && host_call(e) is None && io.blames(*old(io), e),
            },
    {
        hide(root_of); hide(signed_for); hide(succeeds); hide(repeats); hide(next_roots);
        proof { follows_self(*io); assert(io.went(*old(io), Part::Cache(x))); turn_same(io.acts(), 2, 2); }
        let ghost a0 = io.acts();
        let ghost y0 = io.s().cycle->Some_0;
        let ghost from = y0.older.len() as int;
        let trusted_version = trusted_root.signed.version.get();
        let mut newer_root = trusted_root;

        let mut older_roots: Vec<(u64, Vec<u8>)> = Vec::new();
        let mut ver = trusted_version;
        while ver > 1
            invariant
                x.roots, stage(io.acts().last().0) >= 1, a0 == old(io).acts(), done_in_turn(a0, io.acts(), 2, 2),
                self.copying(*io, *old(io), x), gave(io.log()) == gave(old(io).log()), y0 == old(io).s().cycle->Some_0,
                1 <= ver <= trusted_version, ver == newer_root@.signed.version, trusted_version == y0.chain[0].doc.signed.version,
                known_newer(io.s().cycle->Some_0, io.s().cycle->Some_0.older.len() as int, newer_root@),
                signed_for(io.env(), newer_root@.signed, Top::Root, Body::Root(newer_root@.signed), newer_root@.sigs), !repeats(newer_root@.sigs),
                walked(io.s().cycle->Some_0, older_roots@, from), counts_down(older_roots@, trusted_version, ver),
                leads_up(io.env(), older_roots@, self.trusted_root_bytes@),
                root_of(io.env(), reached_at(older_roots@, self.trusted_root_bytes@)) == Some(newer_root@),
            decreases ver,
        {
            ver -= 1;
            let ghost (y, v0) = (io.s().cycle->Some_0, older_roots@);
            let (root, data) = self.older_root(io, &newer_root, ver, Ghost(x), Ghost(a0))?;
            proof { one_older(io.env(), y, io.s().cycle->Some_0, v0, (ver, data), root@, newer_root@, from, trusted_version, self.trusted_root_bytes@); }
            older_roots.push((ver, data));
            newer_root = root;
        }
        Ok(older_roots)
    }

    /// Cache all versions of root.json less than or equal to the current version.
    ///
    /// Versions from the trusted root through the current one are written as they were verified
    /// during load. Older versions are fetched using `Transport`, and each one must be signed by a
    /// threshold of its own keys and must sign the next newer version. These checks do not
    /// verify older versions against the trusted root; a client that loads the cached repository
    /// verifies them from its own trusted root.
    #[verifier::spinoff_prover]
    // [port, T2] [port, T4] [port, T5] [port, T7]
    fn cache_root_chain(&self, io: &mut Io<H>, outdir: &H::Path, Ghost(x): Ghost<Asked>) -> (r: Result<()>)
        requires H::is_there(*outdir), H::named(*outdir), old(io).at(None), self.inv(old(io).env(), old(io).s()), x.metadata == outdir@, x.roots, stage(old(io).acts().last().0) >= 1,
        ensures
            self.copying(*io, *old(io), x), one_chain(io.env(), gave(old(io).log()), gave(io.log())),
            match r {
                Ok(_) => roots_kept(io.env(), old(io).s().cycle->Some_0, gave(old(io).log()), gave(io.log()), outdir@) && done_in_turn(old(io).acts(), io.acts(), 2, 2),
                Err(e) => made(io.env(), e) && failed_from(old(io).acts(), io.acts(), e, 2)
                    && (io.blames(*old(io), e) || copy_misplaced::<H>(io.env(), old(io).s().cycle->Some_0, e, *outdir, x.roots)) && of_writing(e),
            },
    {
        proof { follows_self(*io); assert(io.went(*old(io), Part::Cache(x))); turn_same(io.acts(), 2, 2); }
        let ghost a0 = io.acts();
        let trusted_root = match root_from_slice(&io.host, &self.trusted_root_bytes) { Some(r) => r, None => return Err(Error::ParseTrustedMetadata) };
        let trusted_version = trusted_root.signed.version.get();
        let ghost y0 = io.s().cycle->Some_0;
        let ghost from = y0.older.len() as int;
        let older_roots = self.older_roots(io, trusted_root, Ghost(x))?;

        let ghost s = io.s();
        let ghost (e, a, dir) = (io.env(), gave(old(io).log()), outdir@);
        let ghost top = trusted_version + self.updated_root_bytes@.len();
        let ghost lo = trusted_version - older_roots@.len();
        let ghost f = root_at(trusted_version as int, self.trusted_root_bytes@, self.updated_root_bytes@, older_roots@);
        proof { whole_chain(e, s.cycle->Some_0, self.trusted_root_bytes@, self.updated_root_bytes@, older_roots@, trusted_version as int); }
        let mut i = self.updated_root_bytes.len();
        while i > 0
            invariant
                a0 == old(io).acts(), done_in_turn(a0, io.acts(), 2, 2), keeps(y0, s.cycle->Some_0), H::is_there(*outdir), H::named(*outdir), 0 <= i <= self.updated_root_bytes@.len(), self.copying(*io, *old(io), x), io.s() == s, y0 == old(io).s().cycle->Some_0,
                e == io.env(), a == gave(old(io).log()), dir == outdir@, x.metadata == dir, x.roots, trusted_version == y0.chain[0].doc.signed.version,
                top == trusted_version + self.updated_root_bytes@.len(),
                forall|v: nat| trusted_version + i < v <= top ==> #[trigger] copied(e, y0, a, gave(io.log()), Kind::Root(v), dir),
                a.len() <= gave(io.log()).len(), all_next(e, f, lo, top), roots_out(a, gave(io.log()), f, lo, top), lo <= trusted_version,
                f == root_at(trusted_version as int, self.trusted_root_bytes@, self.updated_root_bytes@, older_roots@),
            decreases i,
        {
            i -= 1;
            let (ver, data) = &self.updated_root_bytes[i];
            proof {
                let y = s.cycle->Some_0;
                assert(y.chain[i + 1].bytes == self.updated_root_bytes@[i as int].1@);
                assert(verified_bytes(y, Kind::Root(*ver as nat), data@));
            }
            let ghost b = gave(io.log());
            let done = write_metadata_file(io, outdir, concat(to_decimal(*ver).as_str(), ".root.json").as_str(), data, Ghost(Kind::Root(*ver as nat)), Ghost(x));
            proof {
                if let Err(err) = done { misplaced_in::<H>(io.env(), y0, s.cycle->Some_0, err, *outdir, x.roots); }
                roots_out_on(a, b, gave(io.log()), f, lo, top);
                out_in_chain(e, a, gave(io.log()), f, lo, top);
            }
            done?;
        }
        proof { assert(s.cycle->Some_0.chain[0].bytes == self.trusted_root_bytes@); }
        let ghost b = gave(io.log());
        let done = write_metadata_file(io, outdir, concat(to_decimal(trusted_version).as_str(), ".root.json").as_str(), &self.trusted_root_bytes,
            Ghost(Kind::Root(trusted_version as nat)), Ghost(x));
        proof {
            if let Err(err) = done { misplaced_in::<H>(io.env(), y0, s.cycle->Some_0, err, *outdir, x.roots); }
            roots_out_on(a, b, gave(io.log()), f, lo, top);
            out_in_chain(e, a, gave(io.log()), f, lo, top);
        }
        done?;
        let mut i = 0;
        while i < older_roots.len()
            invariant
                a0 == old(io).acts(), done_in_turn(a0, io.acts(), 2, 2), keeps(y0, s.cycle->Some_0), H::is_there(*outdir), H::named(*outdir), 0 <= i <= older_roots@.len(), self.copying(*io, *old(io), x), io.s() == s, y0 == old(io).s().cycle->Some_0,
                e == io.env(), a == gave(old(io).log()), dir == outdir@, x.metadata == dir, x.roots,
                walked(s.cycle->Some_0, older_roots@, from), counts_down(older_roots@, trusted_version, 1),
                forall|v: nat| trusted_version - i <= v <= top ==> #[trigger] copied(e, y0, a, gave(io.log()), Kind::Root(v), dir),
                a.len() <= gave(io.log()).len(), all_next(e, f, lo, top), roots_out(a, gave(io.log()), f, lo, top), lo == trusted_version - older_roots@.len(), lo <= trusted_version <= top,
                f == root_at(trusted_version as int, self.trusted_root_bytes@, self.updated_root_bytes@, older_roots@),
            decreases older_roots@.len() - i,
        {
            let (ver, data) = &older_roots[i];
            proof {
                let y = s.cycle->Some_0;
                assert(y.older[from + i].bytes == older_roots@[i as int].1@);
                assert(verified_bytes(y, Kind::Root(*ver as nat), data@));
            }
            let ghost b = gave(io.log());
            let done = write_metadata_file(io, outdir, concat(to_decimal(*ver).as_str(), ".root.json").as_str(), data, Ghost(Kind::Root(*ver as nat)), Ghost(x));
            proof {
                if let Err(err) = done { misplaced_in::<H>(io.env(), y0, s.cycle->Some_0, err, *outdir, x.roots); }
                roots_out_on(a, b, gave(io.log()), f, lo, top);
                out_in_chain(e, a, gave(io.log()), f, lo, top);
            }
            done?;
            i += 1;
        }
        proof {
            out_in_chain(e, a, gave(io.log()), f, lo, top);
            let n = self.updated_root_bytes@.len() as int;
            if n > 0 { assert(self.updated_root_bytes@[n - 1].0 == s.cycle->Some_0.chain[n].doc.signed.version); }
            assert(y0.root().version == top);
        }
        Ok(())
    }

    /// Prepends the version number to the snapshot.json filename if using consistent snapshot mode.
    // [port, T7]
    fn snapshot_filename(&self) -> (r: String)
        ensures r@ == if self.root.signed.consistent_snapshot { decimal(self.snapshot@.signed.version) + "."@ + snapshot_json() } else { snapshot_json() },
    {
        file_name(self.root.signed.consistent_snapshot, self.snapshot.signed.version.get(), "snapshot.json")
    }

    /// Prepends the version number to the targets.json filename if using consistent snapshot mode.
    // [port, T7]
    fn targets_filename(&self) -> (r: String)
        ensures r@ == if self.root.signed.consistent_snapshot { decimal(self.targets@.signed.version) + "."@ + targets_json() } else { targets_json() },
    {
        file_name(self.root.signed.consistent_snapshot, self.targets.signed.version.get(), "targets.json")
    }

    /// Prepends the version number to the role.json filename if using consistent snapshot mode.
    // [port, T2] [port, T7]
    fn delegated_filename(&self, host: &H, name: &String) -> (r: Option<String>)
        ensures
            r matches Some(f) ==> f@ == role_file(self.root.signed.consistent_snapshot, self.snapshot@.signed.meta[role_json(name@)].version,
                (host.env().encode)(name@)),
            self.snapshot@.signed.meta.contains_key(role_json(name@)) ==> r is Some,
    {
        let file = concat(host.encode_filename(name.as_str()).as_str(), ".json");
        if self.root.signed.consistent_snapshot {
            match self.snapshot.signed.meta.get(&concat(name.as_str(), ".json")) {
                Some(meta) => Some(file_name(true, meta.version.get(), file.as_str())),
                None => None,
            }
        } else { Some(file) }
    }

    /// Saves a signed target to the specified `outdir`. Retains the digest-prepended filename if
    /// consistent snapshots are used.
    // [port, T5]
    fn cache_target(&self, io: &mut Io<H>, outdir: &H::Path, name: &TargetName, Ghost(first): Ghost<Io<H>>, Ghost(x): Ghost<Asked>) -> (r: Result<()>)
        requires H::is_there(*outdir), H::named(*outdir), self.copying(*old(io), first, x), target_asked(x, name@), x.targets == Some(outdir@),
            x.env == old(io).env(), x.digests == first.s().cycle->Some_0.root().consistent,
            done_in_turn(first.acts(), old(io).acts(), 0, 0), no_roots(gave(first.log()), gave(old(io).log())),
        ensures
            self.copying(*io, first, x), gave(old(io).log()).is_prefix_of(gave(io.log())), no_roots(gave(first.log()), gave(io.log())),
            match r {
                Ok(_) => target_kept(io.env(), first.s().cycle->Some_0, gave(first.log()), gave(io.log()), name@, outdir@) && done_in_turn(first.acts(), io.acts(), 0, 0),
                Err(e) => made(io.env(), e) && failed_in_turn(first.acts(), io.acts(), e) && in_its_time(e, first.acts(), io.acts()) && (e is AbsolutePath ==> !heard_out(first.acts(), io.acts()))
                    && (io.blames(first, e) || target_misplaced::<H>(io.env(), first.s().cycle->Some_0, x, e, *outdir)) && of_file(first.s().cycle->Some_0, e) && (e is JoinUrl ==> just_opened(first.acts(), io.acts())),
            },
    {
        let ghost io0 = *io;
        let r = self.save_target(io, name, outdir, if self.consistent_snapshot { Prefix::Digest } else { Prefix::None });
        proof {
            reveal(Io::went);
            went_caching(io0.acts(), io.acts(), name@, x);
            assert(io.went(io0, Part::Cache(x)));
            assert(io.went(first, Part::Cache(x)));
            let (a, b, c) = (gave(first.log()), gave(io0.log()), gave(io.log()));
            assert(b.is_prefix_of(c) && more_out(x, b, c)) by { out_same(x, b); if c.len() > b.len() { out_on(x, b, c.last()); assert(c =~= b.push(c.last())); } }
            if c.len() > b.len() { no_roots_on(a, b, c.last()); assert(c =~= b.push(c.last())); }
            if r is Ok {
                let y = first.s().cycle->Some_0;
                let i = lookup(io.env(), y.tree->Some_0, name@)->Hit_0;
                assert(c[b.len() as int] == c.last());
                assert(saved_as(io.env(), name@, i, if self.consistent_snapshot { Prefix::Digest } else { Prefix::None }) == target_file(io.env(), y, name@, i));
                assert(target_kept(io.env(), y, a, c, name@, outdir@));
                saves_in_turn(io0.acts(), io.acts(), io0.s().cycle->Some_0, name@, i);
            }
            turn_later(first.acts(), io0.acts(), io.acts(), 0, 0, 0);
            if let Err(err) = r {
                let (y, prepend) = (first.s().cycle->Some_0, if self.consistent_snapshot { Prefix::Digest } else { Prefix::None });
                assert(saved_as(io.env(), name@, lookup(io.env(), tree(self.targets), name@)->Hit_0, prepend) == kept_as(io.env(), y, name@));
                if misplaced::<H>(err, *outdir, kept_as(io.env(), y, name@)) { assert(target_misplaced::<H>(io.env(), y, x, err, *outdir)); }
            }
        }
        r
    }
}

/// The name at `k` is also before it.
// [port, T1]
fn named_before(names: &Vec<&TargetName>, k: usize) -> (r: bool)
    requires k < names@.len(),
    ensures r ==> exists|j: int| 0 <= j < k && (#[trigger] names@[j])@ == names@[k as int]@,
{
    for i in 0..k
        invariant k < names@.len(),
    {
        if names[i].same(names[k]) { proof { assert(names@[i as int]@ == names@[k as int]@); } return true; }
    }
    false
}

/// The stage of a call at which this file is copied.
pub open spec fn stage_of(k: Kind) -> int { if k is Root { 2 } else { 1 } }

/// Writes `data` to `filename` in `outdir`.
// [port, T2] [port, T4] [port, T5]
fn write_metadata_file<H: Host>(io: &mut Io<H>, outdir: &H::Path, filename: &str, data: &Vec<u8>, Ghost(k): Ghost<Kind>, Ghost(x): Ghost<Asked>) -> (r: Result<()>)
    requires x.metadata == outdir@, k is Root ==> x.roots, H::is_there(*outdir), H::named(*outdir), old(io).at(None), copy_ok(old(io).env(), old(io).s(), k, filename@, data@), !(k is Role), waits_not(old(io).s()),
    ensures
        io.at(None), io.went(*old(io), Part::Cache(x)), io.s() == old(io).s(),
        match r {
            Ok(_) => gave(io.log()) == gave(old(io).log()).push(Msg::Copy(k, outdir@, filename@, data@)) && io.acts().last().0 is Copied && stage(io.acts().last().0) == stage_of(k),
            Err(e) => gave(io.log()) == gave(old(io).log()) && made(io.env(), e)
                && (io.blames(*old(io), e) || copy_misplaced::<H>(io.env(), io.s().cycle->Some_0, e, *outdir, x.roots)) && of_writing(e) && !(e is JoinUrl),
        },
        // It is the next thing in turn.
        forall|a: Acts, from: int, to: int| #[trigger] done_in_turn(a, old(io).acts(), from, to) && from <= stage_of(k) && to <= stage_of(k)
            ==> match r { Ok(_) => done_in_turn(a, io.acts(), from, stage_of(k)), Err(e) => failed_from(a, io.acts(), e, from) },
        r is Ok ==> forall|y: Cycle, a: Seq<Msg>| a.len() <= gave(old(io).log()).len() && keeps(y, io.s().cycle->Some_0) ==> #[trigger] copied(io.env(), y, a, gave(io.log()), k, outdir@),
        r is Ok ==> forall|y: Cycle, a: Seq<Msg>, k2: Kind, dir: Place| copied(io.env(), y, a, gave(old(io).log()), k2, dir) ==> #[trigger] copied(io.env(), y, a, gave(io.log()), k2, dir),
{
    let ghost dir = outdir@;
    proof { follows_self(*io); assert(io.went(*old(io), Part::Cache(x))); }
    let outdir_canonical = match io.host.canonicalize(outdir) { Ok(p) => p, Err(_) => return Err(Error::AbsolutePath) };
    let outpath = io.host.path_join(&outdir_canonical, filename);
    if !io.host.path_starts_with(&outpath, &outdir_canonical) { proof { assert(put_at::<H>(*outdir, copy_name(io.env(), io.s().cycle->Some_0, k), outdir_canonical, outpath)); } return Err(Error::InvalidTargetName); }
    let ghost io0 = *io;
    proof { assert(io.at(None)); assert(io.went(*old(io), Part::Cache(x))); }
    let done = io.write_out(&outpath, data, Ghost(k), Ghost(outdir_canonical), Ghost(filename@));
    proof {
        assert forall|a: Acts, from: int, to: int| #[trigger] done_in_turn(a, old(io).acts(), from, to) && from <= stage_of(k) && to <= stage_of(k)
            implies in_turn(a, io.acts(), from) && (done is Ok ==> done_in_turn(a, io.acts(), from, stage_of(k))) by {
            turn_on(a, old(io).acts(), io.acts().last(), from, stage_of(k));
        }
    }
    match done {
        Ok(_) => {
            proof {
                assert(gave(io.log()) =~= gave(old(io).log()).push(Msg::Copy(k, dir, filename@, data@)));
                step_went(io0, *io, Label::Copied(k, dir, filename@, data@), Part::Cache(x));
                assert(io.went(*old(io), Part::Cache(x)));
                let (e, z, b, c) = (io.env(), io.s().cycle->Some_0, gave(old(io).log()), gave(io.log()));
                assert(filename@ == copy_name(e, z, k));
                assert forall|y: Cycle, a: Seq<Msg>| a.len() <= b.len() && keeps(y, z) implies #[trigger] copied(e, y, a, c, k, dir) by {
                    assert(copy_name(e, y, k) == copy_name(e, z, k));
                    copied_now(e, y, a, b, k, dir, data@);
                }
            }
            Ok(())
        }
        Err(_) => { proof { step_went(io0, *io, Label::Torn(k, dir, filename@), Part::Cache(x)); } Err(Error::CacheFileWrite) }
    }
}

} // verus!
