//! What a call does and gives, and what its answer says about that.
use vstd::prelude::*;
use crate::protocol::Tuf::*;
use crate::protocol::Tuf::client::*;
use crate::protocol::Tuf::search::*;
use super::error::Error;
use super::host::{Host, trouble};

verus! {

/// Whether or not to include a prefix in the target name when saving a target.
#[derive(Clone, Copy)]
pub enum Prefix { None, Digest }

/// The file name of a saved target.
pub open spec fn saved_as(e: Env, name: TName, i: Info, prepend: Prefix) -> Name {
    match prepend { Prefix::None => name.resolved, Prefix::Digest => with_digest(e, i.sha256, name.resolved) }
}

// ---------------------------------------------------------------
// What a call does
// ---------------------------------------------------------------

/// Actions, each with the state it was taken in.
pub type Acts = Seq<(Label, Client)>;

/// The calls, by what they may do.
pub enum Part {
    /// The update cycle, once it has begun.
    Load,
    /// Looking up, reading and saving this target.
    Target(TName),
    /// Walking back from the first root to the older ones.
    Older,
    /// Copying what was asked for.
    Cache(Asked),
}

pub open spec fn belongs(p: Part, l: Label) -> bool {
    match p {
        Part::Load => match l {
            Label::Ask(w, _) | Label::NoFile(w, _, _) | Label::Cut(w, _) | Label::Discard(w, _, _) => !(w is Target || w is OlderRoot),
            Label::KeepRoot | Label::KeepTimestamp | Label::KeepSnapshot | Label::DropTimestamp | Label::DropSnapshot | Label::NewRoot(_)
                | Label::RootDone | Label::Frozen | Label::Enough | Label::NewTimestamp(_) | Label::NewSnapshot(_) | Label::NewTargets(_)
                | Label::NewRole(_) | Label::Reserved(..) | Label::Misplaced(_) | Label::Loaded(..) => true,
            _ => false,
        },
        Part::Target(name) => match l {
            Label::Ask(w, _) | Label::NoFile(w, _, _) | Label::Cut(w, _) | Label::Discard(w, _, _) => w matches Want::Target(n, _) && n == name,
            Label::Clock(_) | Label::Unused(..) | Label::Stale(_) => true,
            Label::Open(n, _) | Label::NotFound(n) | Label::Missing(n) | Label::Save(n, _, _, _, _) => n == name,
            _ => false,
        },
        Part::Older => match l {
            Label::Ask(w, _) | Label::NoFile(w, _, _) | Label::Cut(w, _) | Label::Discard(w, _, _) => w is OlderRoot,
            Label::Clock(_) | Label::Unused(..) | Label::Stale(_) | Label::OlderRoot(..) => true,
            _ => false,
        },
        // No target is looked up or asked for but those that the caller asks to have copied, and no older root unless all roots are to be.
        Part::Cache(x) => match l {
            Label::Ask(w, _) | Label::NoFile(w, _, _) | Label::Cut(w, _) | Label::Discard(w, _, _) => match w {
                Want::Target(n, _) => target_asked(x, n), Want::OlderRoot(_) => x.roots, _ => false },
            Label::Clock(_) | Label::Unused(..) | Label::Stale(_) => true,
            Label::Open(n, _) | Label::NotFound(n) | Label::Missing(n) | Label::Save(n, _, _, _, _) => target_asked(x, n),
            Label::OlderRoot(..) => x.roots,
            Label::Copied(k, dir, _, _) | Label::Torn(k, dir, _) => dir == x.metadata && (k is Root ==> x.roots),
            _ => false,
        },
    }
}

/// The call in which the client waits for the file.
pub open spec fn part_of(w: Want) -> Part { match w { Want::Target(name, _) => Part::Target(name), Want::OlderRoot(_) => Part::Older, _ => Part::Load } }

/// A part that the action belongs to, if it is not of a copy. (Reading the clock belongs to every part but loading.)
pub open spec fn part(l: Label) -> Part {
    match l {
        Label::Ask(w, _) | Label::NoFile(w, _, _) | Label::Cut(w, _) | Label::Discard(w, _, _) => part_of(w),
        Label::Open(n, _) | Label::NotFound(n) | Label::Missing(n) | Label::Save(n, _, _, _, _) => Part::Target(n),
        Label::OlderRoot(..) | Label::Clock(_) | Label::Unused(..) | Label::Stale(_) => Part::Older,
        _ => Part::Load,
    }
}

/// Between `a` and `b` only such actions were taken.
pub open spec fn went(a: Acts, b: Acts, p: Part) -> bool {
    a.is_prefix_of(b) && forall|i: int| a.len() <= i < b.len() ==> belongs(p, (#[trigger] b[i]).0)
}

pub broadcast proof fn went_same(a: Acts, p: Part)
    ensures #[trigger] went(a, a, p),
{
    assert(a =~= a.subrange(0, a.len() as int));
}

pub broadcast proof fn went_on(a: Acts, b: Acts, x: (Label, Client), p: Part)
    requires went(a, b, p), belongs(p, x.0),
    ensures #[trigger] went(a, b.push(x), p),
{
    let c = b.push(x);
    assert(a =~= c.subrange(0, a.len() as int));
    assert forall|i: int| a.len() <= i < c.len() implies belongs(p, (#[trigger] c[i]).0) by { if i < b.len() { assert(c[i] == b[i]); } }
}

pub broadcast proof fn went_later(a: Acts, b: Acts, c: Acts, p: Part)
    requires #[trigger] went(a, b, p), #[trigger] went(b, c, p),
    ensures went(a, c, p),
{
    assert(a =~= c.subrange(0, a.len() as int));
    assert forall|i: int| a.len() <= i < c.len() implies belongs(p, (#[trigger] c[i]).0) by { if i < b.len() { assert(c[i] == b[i]); } }
}

/// Saving a target that was asked for is a part of copying.
pub proof fn went_caching(a: Acts, b: Acts, name: TName, x: Asked)
    requires went(a, b, Part::Target(name)), target_asked(x, name),
    ensures went(a, b, Part::Cache(x)),
{
    assert forall|i: int| a.len() <= i < b.len() implies belongs(Part::Cache(x), (#[trigger] b[i]).0) by { assert(belongs(Part::Target(name), b[i].0)); }
}

/// So is walking back, if all roots are to be copied.
pub proof fn went_older(a: Acts, b: Acts, x: Asked)
    requires went(a, b, Part::Older), x.roots,
    ensures went(a, b, Part::Cache(x)),
{
    assert forall|i: int| a.len() <= i < b.len() implies belongs(Part::Cache(x), (#[trigger] b[i]).0) by { assert(belongs(Part::Older, b[i].0)); }
}

/// The action is the end of a wait for `w` without the file.
pub open spec fn answers(l: Label, w: Want) -> bool {
    match l { Label::NoFile(v, _, _) | Label::Cut(v, _) | Label::Discard(v, _, _) => v == w, _ => false }
}

/// The trusted root is newer than the one that came with the application: then the cycle begins with the trusted one
/// (`source: code`; TUF §5.2 has one trusted root).
pub open spec fn newer_kept(e: Env, s: Client, root: Bytes) -> bool {
    s.root matches Some(r) && root_of(e, root) matches Some(d) && d.signed.version < r.signed.version
}

/// It is at least as new. Of two roots with one version the cycle may begin with either.
pub open spec fn kept_as_new(e: Env, s: Client, root: Bytes) -> bool {
    s.root matches Some(r) && root_of(e, root) matches Some(d) && d.signed.version <= r.signed.version
}

/// The cycle begins with the root and the settings that the application gave, or there is no root to begin with.
pub open spec fn begins(e: Env, x: (Label, Client), plan: Plan, root: Bytes) -> bool {
    match x.0 {
        Label::Begin(f, kept, p) => p == plan && if kept { kept_as_new(e, x.1, root) } else { !newer_kept(e, x.1, root) && f.bytes == root },
        Label::NoRoot(file, _) => file == Some(root) || file is None && kept_as_new(e, x.1, root),
        _ => false,
    }
}

/// What the client does after `a` begins in this way and belongs to one cycle.
pub open spec fn one_cycle(e: Env, a: Acts, b: Acts, plan: Plan, root: Bytes) -> bool {
    &&& a.is_prefix_of(b)
    &&& a.len() < b.len() ==> begins(e, b[a.len() as int], plan, root)
    &&& forall|i: int| a.len() < i < b.len() ==> belongs(Part::Load, (#[trigger] b[i]).0)
}

/// A load: the client starts over, reads the clock and begins one cycle, with the root and the settings of this loader.
pub open spec fn one_load(e: Env, a: Acts, b: Acts, plan: Plan, root: Bytes) -> bool {
    let n = a.len() as int;
    &&& a.is_prefix_of(b) && n < b.len() && b[n].0 is Restart
    &&& n + 1 < b.len() ==> b[n + 1].0 is Clock || b[n + 1].0 is Unused
    &&& n + 2 < b.len() ==> b[n + 1].0 is Clock && begins(e, b[n + 2], plan, root)
    &&& forall|i: int| n + 3 <= i < b.len() ==> belongs(Part::Load, (#[trigger] b[i]).0)
}

pub proof fn cycle_on(e: Env, a: Acts, b: Acts, c: Acts, plan: Plan, root: Bytes)
    requires one_cycle(e, a, b, plan, root), a.len() < b.len(), went(b, c, Part::Load),
    ensures one_cycle(e, a, c, plan, root),
{
    assert(a =~= c.subrange(0, a.len() as int));
    assert(c[a.len() as int] == b[a.len() as int]);
    assert forall|i: int| a.len() < i < c.len() implies belongs(Part::Load, (#[trigger] c[i]).0) by { if i < b.len() { assert(c[i] == b[i]); } }
}

pub proof fn load_is(e: Env, a: Acts, x: (Label, Client), y: (Label, Client), c: Acts, plan: Plan, root: Bytes)
    requires
        x.0 is Restart,
        c == a.push(x) || c == a.push(x).push(y) && (y.0 is Clock || y.0 is Unused)
            || y.0 is Clock && one_cycle(e, a.push(x).push(y), c, plan, root),
    ensures one_load(e, a, c, plan, root),
{
    let b = a.push(x).push(y);
    if c != a.push(x) && c != b { assert(a =~= c.subrange(0, a.len() as int)); assert(c[a.len() as int] == b[a.len() as int]); assert(c[a.len() as int + 1] == b[a.len() as int + 1]); }
    else { assert(a =~= c.subrange(0, a.len() as int)); }
}

/// How many actions a call about a target takes before it looks: it reads the clock, if metadata is held to its expiration.
pub open spec fn lead(y: Cycle) -> int { if y.plan.enforce { 1 } else { 0 } }

/// The target is looked up, at a reading of the clock made in this call if metadata is held to its expiration, and asked for.
pub open spec fn opens(a: Acts, b: Acts, y: Cycle, name: TName, i: Info) -> bool {
    let n = a.len() + lead(y);
    &&& a.is_prefix_of(b) && n + 1 < b.len()
    &&& y.plan.enforce ==> (b[a.len() as int].0 matches Label::Clock(t) && all_fresh(y, t))
    &&& b[n].0 == Label::Open(name, i) && (b[n + 1].0 matches Label::Ask(w, _) && w == Want::Target(name, i))
}

/// The target is looked up in the same way, and is not there.
pub open spec fn misses(a: Acts, b: Acts, y: Cycle, name: TName) -> bool {
    let n = a.len() + lead(y);
    &&& a.is_prefix_of(b) && b.len() == n + 1 && b[n].0 == Label::NotFound(name)
    &&& y.plan.enforce ==> (b[a.len() as int].0 matches Label::Clock(t) && all_fresh(y, t))
}

/// Looking a target up is done in turn, and so is what settles the request.
pub proof fn opens_in_turn(a: Acts, b: Acts, y: Cycle, name: TName, i: Info)
    requires opens(a, b, y, name, i), b.len() == a.len() + lead(y) + 2,
    ensures
        in_turn(a, b, 0), b.last().0 is Ask,
        forall|x: (Label, Client)| settles(x.0, Want::Target(name, i)) ==> #[trigger] in_turn(a, b.push(x), 0) && (went_well(x.0) ==> done_in_turn(a, b.push(x), 0, 0)),
{
    assert forall|x: (Label, Client)| settles(x.0, Want::Target(name, i)) implies #[trigger] in_turn(a, b.push(x), 0) && (went_well(x.0) ==> done_in_turn(a, b.push(x), 0, 0)) by {
        turn_on(a, b, x, 0, 0);
    }
}

pub proof fn saves_in_turn(a: Acts, b: Acts, y: Cycle, name: TName, i: Info)
    requires opens(a, b, y, name, i), b.len() == a.len() + lead(y) + 3, b.last().0 matches Label::Save(n, j, _, _, _) && n == name && j == i,
    ensures done_in_turn(a, b, 0, 0),
{
    let c = b.drop_last();
    assert(a =~= c.subrange(0, a.len() as int));
    opens_in_turn(a, c, y, name, i);
    assert(b =~= c.push(b.last()));
    assert(in_turn(a, c.push(b.last()), 0));
}

pub proof fn misses_in_turn(a: Acts, b: Acts, y: Cycle, name: TName)
    requires misses(a, b, y, name),
    ensures in_turn(a, b, 0), b.last().0 is NotFound,
{
}

/// The same cycle, with more targets looked up and more older roots.
pub open spec fn keeps(y: Cycle, z: Cycle) -> bool { z == (Cycle { opened: z.opened, older: z.older, ..y }) && y.opened.subset_of(z.opened) }

// ---------------------------------------------------------------
// One thing after the other
// ---------------------------------------------------------------

/// The addresses that these actions asked for, in order.
pub open spec fn asks_in(a: Acts) -> Seq<Place>
    decreases a.len(),
{
    if a.len() == 0 { seq![] } else { match a.last().0 { Label::Ask(_, at) => asks_in(a.drop_last()).push(at), _ => asks_in(a.drop_last()) } }
}

pub broadcast proof fn asks_on(a: Acts, x: (Label, Client))
    ensures #[trigger] asks_in(a.push(x)) == match x.0 { Label::Ask(_, at) => asks_in(a).push(at), _ => asks_in(a) },
{
    assert(a.push(x).drop_last() =~= a);
}

/// A file in one of the caller's directories: its place, and what is in it. `None`: a part of it may be there.
pub type Put = (Place, Option<Bytes>);

/// The file that this action puts there.
pub open spec fn put_of(l: Label) -> Option<Put> {
    match l {
        Label::Save(_, _, dir, file, bytes) | Label::Copied(_, dir, file, bytes) => Some((dir.push(file), Some(bytes))),
        Label::Torn(_, dir, file) => Some((dir.push(file), None)),
        _ => None,
    }
}

/// The files that these actions put there, in order.
pub open spec fn puts_in(a: Acts) -> Seq<Put>
    decreases a.len(),
{
    if a.len() == 0 { seq![] } else { match put_of(a.last().0) { Some(x) => puts_in(a.drop_last()).push(x), None => puts_in(a.drop_last()) } }
}

pub broadcast proof fn puts_on(a: Acts, x: (Label, Client))
    ensures #[trigger] puts_in(a.push(x)) == match put_of(x.0) { Some(p) => puts_in(a).push(p), None => puts_in(a) },
{
    assert(a.push(x).drop_last() =~= a);
}

/// The three stages of a call that copies: the targets, the metadata, and every root.
pub open spec fn stage(l: Label) -> int {
    match l {
        Label::Copied(k, _, _, _) | Label::Torn(k, _, _) => if k is Root { 2 } else { 1 },
        Label::Ask(w, _) | Label::NoFile(w, _, _) | Label::Cut(w, _) | Label::Discard(w, _, _) => if w is OlderRoot { 2 } else { 0 },
        Label::OlderRoot(..) => 2,
        _ => 0,
    }
}

/// The file that was asked for is accepted, or given up.
pub open spec fn settles(l: Label, w: Want) -> bool {
    answers(l, w) || match l {
        Label::Save(name, i, _, _, _) | Label::Deliver(name, i, _) => w == Want::Target(name, i),
        Label::OlderRoot(next, _) => w == Want::OlderRoot(next),
        _ => false,
    }
}

/// Something else may follow: no file is on its way, and nothing went wrong.
pub open spec fn went_well(l: Label) -> bool {
    match l {
        Label::Ask(..) | Label::NoFile(..) | Label::Cut(..) | Label::Discard(..) | Label::Torn(..) | Label::Unused(..) | Label::Stale(_)
            | Label::NotFound(_) | Label::Missing(_) => false,
        _ => true,
    }
}

/// A call about targets, or one that copies, between `a` and `b`, from this stage on. It does one thing after the other: what is asked
/// for comes in or is given up before anything else is done, and the first failure is the end. The stages come in their order.
pub open spec fn in_turn(a: Acts, b: Acts, from: int) -> bool {
    &&& a.is_prefix_of(b) && (a.len() < b.len() ==> from <= stage(b[a.len() as int].0))
    &&& forall|i: int, j: int| a.len() <= i && j == i + 1 && j < b.len() ==> stage((#[trigger] b[i]).0) <= stage((#[trigger] b[j]).0)
            && (went_well(b[i].0) || (b[i].0 matches Label::Ask(w, _) && settles(b[j].0, w)))
}

/// All of it went well, up to this stage.
pub open spec fn done_in_turn(a: Acts, b: Acts, from: int, to: int) -> bool {
    in_turn(a, b, from) && (a.len() < b.len() ==> went_well(b.last().0) && stage(b.last().0) <= to)
}

pub proof fn turn_same(a: Acts, from: int, to: int)
    ensures done_in_turn(a, a, from, to),
{
    assert(a =~= a.subrange(0, a.len() as int));
}

/// One action more.
pub proof fn turn_on(a: Acts, b: Acts, x: (Label, Client), from: int, to: int)
    requires
        in_turn(a, b, from), from <= stage(x.0),
        a.len() < b.len() ==> stage(b.last().0) <= stage(x.0) && (went_well(b.last().0) || (b.last().0 matches Label::Ask(w, _) && settles(x.0, w))),
    ensures in_turn(a, b.push(x), from), went_well(x.0) && stage(x.0) <= to ==> done_in_turn(a, b.push(x), from, to),
{
    let c = b.push(x);
    assert(a =~= c.subrange(0, a.len() as int));
    assert forall|i: int, j: int| a.len() <= i && j == i + 1 && j < c.len() implies stage((#[trigger] c[i]).0) <= stage((#[trigger] c[j]).0)
        && (went_well(c[i].0) || (c[i].0 matches Label::Ask(w, _) && settles(c[j].0, w))) by {
        if j < b.len() { assert(c[i] == b[i] && c[j] == b[j]); }
    }
    if a.len() < b.len() { assert(c[a.len() as int] == b[a.len() as int]); }
}

/// A request, and what settles it.
pub proof fn ask_in_turn(a: Acts, b: Acts, ask: (Label, Client), w: Want, from: int, to: int)
    requires done_in_turn(a, b, from, to), ask.0 matches Label::Ask(v, _) && v == w, stage(ask.0) == to, from <= to,
    ensures
        in_turn(a, b.push(ask), from),
        forall|x: (Label, Client)| settles(x.0, w) ==> in_turn(a, #[trigger] b.push(ask).push(x), from) && (went_well(x.0) ==> done_in_turn(a, b.push(ask).push(x), from, to)),
{
    turn_on(a, b, ask, from, to);
    assert forall|x: (Label, Client)| settles(x.0, w) implies in_turn(a, #[trigger] b.push(ask).push(x), from) && (went_well(x.0) ==> done_in_turn(a, b.push(ask).push(x), from, to)) by {
        turn_on(a, b.push(ask), x, from, to);
    }
}

/// A part of the call after another.
pub proof fn turn_later(a: Acts, b: Acts, c: Acts, from: int, mid: int, to: int)
    requires done_in_turn(a, b, from, mid), in_turn(b, c, mid), from <= mid,
    ensures in_turn(a, c, from), done_in_turn(b, c, mid, to) && mid <= to ==> done_in_turn(a, c, from, to),
{
    assert(a =~= c.subrange(0, a.len() as int));
    assert forall|i: int| 0 <= i < b.len() implies c[i] == b[i] by {}
    assert forall|i: int, j: int| a.len() <= i && j == i + 1 && j < c.len() implies stage((#[trigger] c[i]).0) <= stage((#[trigger] c[j]).0)
        && (went_well(c[i].0) || (c[i].0 matches Label::Ask(w, _) && settles(c[j].0, w))) by {
        if j < b.len() { assert(c[i] == b[i] && c[j] == b[j]); } else if i >= b.len() { } else { assert(j == b.len()); assert(c[i] == b.last()); }
    }
    if b.len() == c.len() { assert(b =~= c); }
}

// ---------------------------------------------------------------
// What an error says
// ---------------------------------------------------------------

/// The call to the client's own machine that the error is about. (The errors about an address or a document are below: they say which.)
pub open spec fn host_call(err: Error) -> Option<Call> {
    match err {
        Error::DatastoreOpen => Some(Call::Read),
        Error::DatastoreSerialize => Some(Call::Serialize),
        Error::DatastoreCreate => Some(Call::Write),
        Error::DatastoreRemove => Some(Call::Delete),
        Error::FileWrite => Some(Call::WriteTemp),
        Error::CacheDirectoryCreate | Error::DirCreate => Some(Call::CreateDir),
        Error::AbsolutePath | Error::SaveTargetOutdirCanonicalize => Some(Call::Canonicalize),
        Error::NamedTempFileCreate => Some(Call::Temp),
        Error::NamedTempFilePersist => Some(Call::Persist),
        _ => None,
    }
}

// What a call does with the client's own machine. A call that needs nothing of a kind does not fail for it.

/// Reading the clock, and holding it against the last time that was stored.
pub open spec fn of_clock(err: Error) -> bool { host_call(err) matches Some(call) ==> call is Read || call is Serialize || call is Write }

/// Loading: the datastore, and nothing else.
pub open spec fn of_store(err: Error) -> bool { of_clock(err) || err is DatastoreRemove }

/// Looking a target up in this cycle: the clock, if metadata is held to its expiration.
pub open spec fn of_lookup(y: Cycle, err: Error) -> bool { host_call(err) is Some ==> y.plan.enforce && of_clock(err) }

/// Saving a target, or copying one: also the caller's directory and a temporary file.
pub open spec fn of_file(y: Cycle, err: Error) -> bool {
    of_lookup(y, err) || err is SaveTargetOutdirCanonicalize || err is DirCreate || err is AbsolutePath || err is NamedTempFileCreate || err is FileWrite || err is NamedTempFilePersist
}

/// Copying metadata: the directory. (That the file was not written is another error, which is about the last action.)
pub open spec fn of_copying(err: Error) -> bool { of_writing(err) || err is CacheDirectoryCreate }

/// And when this directory is there.
pub open spec fn of_writing(err: Error) -> bool { host_call(err) is Some ==> err is AbsolutePath }

/// Several errors are about one kind of call to the machine, which does not say which of them it was. How far the client had come does: the
/// directory of a target and its temporary file are made when the target was asked for, the directories that a copy goes to before anything
/// else, and the caller's directory is looked for between two targets.
pub open spec fn in_its_time(err: Error, a: Acts, b: Acts) -> bool {
    match err {
        Error::DirCreate | Error::NamedTempFileCreate | Error::FileWrite => !heard_out(a, b),
        Error::CacheDirectoryCreate => b == a,
        Error::SaveTargetOutdirCanonicalize => heard_out(a, b) && (a.len() < b.len() ==> stage(b.last().0) == 0),
        _ => true,
    }
}

/// In a call that saves one target the caller's directory comes first, and the links are followed when the target was asked for.
pub open spec fn in_time_to_save(err: Error, a: Acts, b: Acts) -> bool {
    in_its_time(err, a, b) && (err is SaveTargetOutdirCanonicalize ==> b == a) && (err is AbsolutePath ==> !heard_out(a, b))
}

/// The document whose canonical form is wanted is the one that came in, or, for an older root, the newer one that it must have signed.
pub open spec fn of_the_file(e: Env, w: Want, bytes: Bytes, b: Body) -> bool {
    match w {
        Want::Root => root_of(e, bytes) matches Some(d) && b == Body::Root(d.signed),
        Want::OlderRoot(next) => b == Body::Root(next.signed) || (root_of(e, bytes) matches Some(d) && b == Body::Root(d.signed)),
        Want::Timestamp => (e.timestamp_in)(bytes) matches Some(d) && b == Body::Timestamp(d.signed),
        Want::Snapshot => (e.snapshot_in)(bytes) matches Some(d) && b == Body::Snapshot(d.signed),
        Want::Targets | Want::Role(..) => targets_of(e, bytes) matches Some(d) && b == Body::Targets(d.signed),
        Want::Target(..) => false,
    }
}

/// It is the stored one, which the new one is held against.
pub open spec fn of_the_stored(s: Client, w: Want, b: Body) -> bool {
    match w {
        Want::Timestamp => s.timestamp matches Some(o) && b == Body::Timestamp(o.signed),
        Want::Snapshot => s.snapshot matches Some(o) && b == Body::Snapshot(o.signed),
        _ => false,
    }
}

/// The client's last action is what the error says. An error that is not here is never the answer.
pub open spec fn says(e: Env, err: Error, l: Label, s: Client) -> bool {
    let unwritten = |why: Reason| why matches Reason::Host(call) && call is Canonical;
    let unsigned = |why: Reason| why is Signatures || unwritten(why);
    match err {
        // One error for each of the two documents that the client writes in canonical form.
        Error::JsonSerialization => l matches Label::Discard(w, _, Reason::Host(Call::Canonical(b))) && of_the_stored(s, w, b),
        Error::ParseTrustedMetadata => l matches Label::NoRoot(_, why) && why is Malformed,
        Error::VerifyTrustedMetadata => l matches Label::NoRoot(_, why) && unsigned(why),
        Error::ParseMetadata => l matches Label::Discard(_, _, why) && why is Malformed,
        Error::VerifyMetadata => l matches Label::Discard(w, bytes, why) && (why is Signatures || (why matches Reason::Host(Call::Canonical(b)) && of_the_file(e, w, bytes, b))),
        Error::MaxUpdatesExceeded => l is Enough,
        Error::OlderMetadata => l matches Label::Discard(_, _, why) && why is Older,
        Error::ExpiredMetadata => l is Frozen || l is Stale || (l matches Label::Discard(_, _, why) && why is Expired),
        Error::TimestampMetaLength => l matches Label::Discard(w, _, why) && w is Timestamp && why is Entries,
        Error::MissingSnapshotMeta => l matches Label::Discard(w, _, why) && w is Timestamp && why is NoEntry,
        Error::OlderSnapshotInTimestamp => l matches Label::Discard(w, _, why) && w is Timestamp && why is OlderEntry,
        Error::VersionMismatch => l matches Label::Discard(_, _, why) && why is Version,
        Error::SnapshotTargetsMetaMissing => l matches Label::Discard(w, _, why) && w is Snapshot && why is NoEntry,
        Error::SnapshotRoleMissing => l matches Label::Discard(w, _, why) && w is Snapshot && why is LostEntry,
        Error::SnapshotRoleRollback => l matches Label::Discard(w, _, why) && w is Snapshot && why is OlderEntry,
        Error::InvalidPath => l is Misplaced,
        Error::ReservedRoleName => l is Reserved,
        Error::SystemTimeSteppedBackward => l matches Label::Unused(_, call) && call is None,
        Error::Transport(k) => l matches Label::NoFile(_, _, why) && why == trouble(k),
        Error::HashMismatch => l matches Label::Discard(_, _, why) && why is Hash,
        Error::MaxSizeExceeded => l is Cut,
        Error::SaveTargetNotFound => l is NotFound,
        Error::CacheTargetMissing => l is Missing,
        Error::CacheFileWrite => l is Torn,
        // The name is an address of its own, and not one below that of the targets.
        Error::InvalidTargetName => l matches Label::Open(name, i) && s.cycle matches Some(y)
            && !(e.below)(address(e, y, Want::Target(name, i)), y.plan.targets),
        _ => false,
    }
}

/// The error is true: a call to the machine may fail in this way, or the action is what the error says.
pub open spec fn tells(e: Env, err: Error, l: Label, s: Client) -> bool {
    match host_call(err) { Some(call) => e.fails.contains(call), None => says(e, err, l, s) }
}

/// What the last action left.
pub open spec fn left(b: Acts) -> Option<Cycle> { if b.len() > 0 { effect(b.last().1, b.last().0).cycle } else { None } }

/// The client waits for a metadata file. Then no call of the port ends: how the wait ended is said first.
pub open spec fn waits(b: Acts) -> bool { left(b) matches Some(y) && y.waiting is Some }

/// The file is the next to be asked for, and its name makes no address with the base that the application gave.
pub open spec fn no_address(e: Env, b: Acts, w: Want) -> bool {
    let s = effect(b.last().1, b.last().0);
    &&& left(b) matches Some(y) && y.waiting is None && due(e, s, w) && e.fails.contains(Call::Join(address(e, y, w)))
    &&& w matches Want::Target(name, i) ==> b.last().0 == Label::Open(name, i)
    // The older roots are the last thing that a copy asks for.
    &&& w is OlderRoot ==> stage(b.last().0) >= 1
}

/// The error is true of the actions between `a` and `b`; if it is about an action, about one of these.
pub open spec fn blames(e: Env, err: Error, a: Acts, b: Acts) -> bool {
    ||| (host_call(err) matches Some(call) && e.fails.contains(call)) && !waits(b)
    ||| host_call(err) is None && a.len() < b.len() && says(e, err, b.last().0, b.last().1)
    ||| err is SaveTargetOutdirCanonicalize && e.fails.contains(Call::Outdir) && !waits(b)
    ||| err is JoinUrl && exists|w: Want| no_address(e, b, w)
}

/// The call looked a target up, and has done nothing since.
pub open spec fn just_opened(a: Acts, b: Acts) -> bool { a.len() < b.len() && b.last().0 is Open }

/// An address that the application gave ends without a slash, and the host cannot put one there.
pub open spec fn no_base(e: Env, plan: Plan, err: Error) -> bool {
    err is ParseUrl && (e.fails.contains(Call::Slash(plan.metadata)) || e.fails.contains(Call::Slash(plan.targets)))
}

/// After these errors the target on its way is dropped: its file could not be made or written.
pub open spec fn drops(err: Error) -> bool {
    err is DirCreate || err is AbsolutePath || err is SaveTargetUnsafePath || err is NamedTempFileCreate || err is FileWrite
}

/// How a call about targets, or one that copies, fails: it did one thing after the other, and a target that it asked for was heard to its
/// end, unless its file could not be made.
pub open spec fn failed_in_turn(a: Acts, b: Acts, err: Error) -> bool { failed_from(a, b, err, 0) }

pub open spec fn failed_from(a: Acts, b: Acts, err: Error, from: int) -> bool { in_turn(a, b, from) && (heard_out(a, b) || drops(err)) }

/// No file that these actions asked for is still on its way.
pub open spec fn heard_out(a: Acts, b: Acts) -> bool { a.len() < b.len() ==> !(b.last().0 is Ask) }

/// None of the parts starts over.
pub proof fn no_restart(a: Acts, b: Acts, p: Part)
    requires went(a, b, p),
    ensures forall|i: int| a.len() <= i < b.len() ==> !((#[trigger] b[i]).0 is Restart),
{
}

/// These places are the same as long as the cycle is.
pub proof fn misplaced_in<H: Host>(e: Env, y: Cycle, z: Cycle, err: Error, dir: H::Path, roots: bool)
    requires keeps(y, z),
    ensures copy_misplaced::<H>(e, y, err, dir, roots) == copy_misplaced::<H>(e, z, err, dir, roots),
{
    assert forall|k: Kind| #[trigger] copy_name(e, y, k) == copy_name(e, z, k) by {}
    if copy_misplaced::<H>(e, y, err, dir, roots) {
        let (k, out, path) = choose|k: Kind, out: H::Path, path: H::Path| #[trigger] put_at::<H>(dir, copy_name(e, y, k), out, path) && !(k is Role) && (k is Root ==> roots) && !H::inside(path, out);
        assert(put_at::<H>(dir, copy_name(e, z, k), out, path));
    }
    if copy_misplaced::<H>(e, z, err, dir, roots) {
        let (k, out, path) = choose|k: Kind, out: H::Path, path: H::Path| #[trigger] put_at::<H>(dir, copy_name(e, z, k), out, path) && !(k is Role) && (k is Root ==> roots) && !H::inside(path, out);
        assert(put_at::<H>(dir, copy_name(e, y, k), out, path));
    }
}

/// `path` is where the file of this name goes: into `out`, which is the caller's directory `dir` with every link followed.
pub open spec fn put_at<H: Host>(dir: H::Path, file: Name, out: H::Path, path: H::Path) -> bool { H::leads_to(dir, out) && H::joined(out, file, path) }

/// With every link followed, `path` is not in `out`.
pub open spec fn leads_out<H: Host>(path: H::Path, out: H::Path) -> bool {
    exists|p: H::Path, o: H::Path| #[trigger] H::leads_to(path, p) && #[trigger] H::leads_to(out, o) && !H::inside(p, o)
}

/// The error says what is wrong with the place of this file in the caller's directory `dir`.
pub open spec fn misplaced<H: Host>(err: Error, dir: H::Path, file: Name) -> bool {
    match err {
        Error::SaveTargetOutdir => exists|out: H::Path| #[trigger] H::leads_to(dir, out) && H::no_dir(out),
        Error::SaveTargetNoParent => exists|out: H::Path, path: H::Path| #[trigger] put_at::<H>(dir, file, out, path) && forall|d: H::Path| !#[trigger] H::parent_of(path, d),
        Error::SaveTargetUnsafePath => exists|out: H::Path, path: H::Path, parent: H::Path| #[trigger] put_at::<H>(dir, file, out, path)
            && #[trigger] H::parent_of(path, parent) && (!H::inside(parent, out) || leads_out::<H>(parent, out)),
        _ => false,
    }
}

/// The error is about the place of a target that is to be copied into `dir`.
pub open spec fn target_misplaced<H: Host>(e: Env, y: Cycle, x: Asked, err: Error, dir: H::Path) -> bool {
    exists|name: TName| #[trigger] target_asked(x, name) && misplaced::<H>(err, dir, kept_as(e, y, name))
}

/// The name under which a copy of this target is kept.
pub open spec fn kept_as(e: Env, y: Cycle, name: TName) -> Name { target_file(e, y, name, lookup(e, y.tree->Some_0, name)->Hit_0) }

/// The place of a metadata file that is to be copied into `dir` is not there. A root is one of these files only if all roots are to be copied.
pub open spec fn copy_misplaced<H: Host>(e: Env, y: Cycle, err: Error, dir: H::Path, roots: bool) -> bool {
    err is InvalidTargetName && exists|k: Kind, out: H::Path, path: H::Path| #[trigger] put_at::<H>(dir, copy_name(e, y, k), out, path) && !(k is Role) && (k is Root ==> roots)
        && !H::inside(path, out)
}

/// The error is one that only saving a target gives.
pub open spec fn of_saving(err: Error) -> bool { err is SaveTargetNotFound || err is CacheTargetMissing || err is SaveTargetOutdirCanonicalize }

/// The error says what is wrong with this name (`source: code`).
pub open spec fn of_name(e: Env, raw: Name, err: Error) -> bool {
    let p = (e.normal)(raw);
    // The path as it would be used.
    let q = if raw.len() == 0 || raw[0] == '/' || p.len() == 0 { p } else { p.drop_first() };
    match err {
        Error::UnsafeTargetNameDotDot => raw == ".."@,
        Error::UnsafeTargetNameEmpty => raw.len() == 0 || q.len() == 0,
        Error::TargetNameComponentsEmpty => p.len() == 0,
        Error::TargetNameRootMissing => p.len() > 0 && p[0] != '/',
        Error::UnsafeTargetNameSlash => q == "/"@,
        _ => false,
    }
}

// ---------------------------------------------------------------
// What a call gives
// ---------------------------------------------------------------

/// What a caller asks to copy: into which directories, which targets (`None`: all) and whether with every root. `tree`: the repository
/// that it is a copy of; `digests`: it uses consistent snapshots, so that the hash of a target is in the name of its file; `env`: what a name stands for.
pub struct Asked { pub env: Env, pub tree: Option<Node>, pub digests: bool, pub metadata: Place, pub targets: Option<Place>, pub subset: Option<Seq<Name>>, pub roots: bool }

/// The caller asks for this target: a role of the repository lists it, or, with a list of names, it is what one of them stands for.
pub open spec fn target_asked(x: Asked, name: TName) -> bool {
    x.targets is Some && match x.subset {
        None => x.tree matches Some(n) && lists(n, name),
        Some(l) => l.contains(name.raw) && resolve(x.env, name.raw) == Some(name.resolved),
    }
}

/// This belongs to what the caller asks for: a target of it, in its directory and under its one name there, or the answer that there is none; or a copy of a metadata file.
pub open spec fn wanted(x: Asked, m: Msg) -> bool {
    match m {
        Msg::Saved(name, dir, file, bytes) => target_asked(x, name) && x.targets == Some(dir)
            && file == if x.digests { with_digest(x.env, (x.env.sha256)(bytes), name.resolved) } else { name.resolved },
        Msg::Absent(name) => target_asked(x, name),
        Msg::Copy(k, dir, _, _) => dir == x.metadata && (k is Root ==> x.roots),
        _ => false,
    }
}

/// Only this was given out.
pub open spec fn more_out(x: Asked, a: Seq<Msg>, b: Seq<Msg>) -> bool {
    a.is_prefix_of(b) && forall|i: int| a.len() <= i < b.len() ==> wanted(x, #[trigger] b[i])
}

pub broadcast proof fn out_same(x: Asked, a: Seq<Msg>)
    ensures #[trigger] more_out(x, a, a),
{
    assert(a =~= a.subrange(0, a.len() as int));
}

pub broadcast proof fn out_on(x: Asked, a: Seq<Msg>, m: Msg)
    requires wanted(x, m),
    ensures #[trigger] more_out(x, a, a.push(m)),
{
    assert(a =~= a.push(m).subrange(0, a.len() as int));
}

pub broadcast proof fn out_later(x: Asked, a: Seq<Msg>, b: Seq<Msg>, c: Seq<Msg>)
    requires #[trigger] more_out(x, a, b), #[trigger] more_out(x, b, c),
    ensures more_out(x, a, c),
{
    assert(a =~= c.subrange(0, a.len() as int));
    assert forall|i: int| a.len() <= i < c.len() implies wanted(x, #[trigger] c[i]) by { if i < b.len() { assert(c[i] == b[i]); } }
}

/// A copy of this file, under its name, in this directory, is among what was given out between `a` and `b`.
pub open spec fn copied(e: Env, y: Cycle, a: Seq<Msg>, b: Seq<Msg>, k: Kind, dir: Place) -> bool {
    exists|j: int| a.len() <= j < b.len() && (#[trigger] b[j] matches Msg::Copy(k2, d, file, _) && k2 == k && d == dir && file == copy_name(e, y, k))
}

/// The target is among what was saved in this directory between `a` and `b`, with its hash in the file name if consistent
/// snapshots are used.
pub open spec fn target_kept(e: Env, y: Cycle, a: Seq<Msg>, b: Seq<Msg>, name: TName, dir: Place) -> bool {
    y.tree matches Some(n) && lookup(e, n, name) matches Found::Hit(i)
        && exists|j: int| a.len() <= j < b.len() && (#[trigger] b[j] matches Msg::Saved(n, d, file, _) && n == name && d == dir && file == target_file(e, y, name, i))
}

/// Every metadata file that a client needs to load this repository.
pub open spec fn metadata_kept(e: Env, y: Cycle, a: Seq<Msg>, b: Seq<Msg>, dir: Place) -> bool {
    &&& copied(e, y, a, b, Kind::Timestamp, dir) && copied(e, y, a, b, Kind::Snapshot, dir) && copied(e, y, a, b, Kind::Targets, dir)
    &&& y.tree matches Some(n) && forall|r: Name| #[trigger] hangs(n, r) ==> copied(e, y, a, b, Kind::Role(r), dir)
}

/// No root was copied between `a` and `b`.
pub open spec fn no_roots(a: Seq<Msg>, b: Seq<Msg>) -> bool { forall|i: int| a.len() <= i < b.len() ==> !((#[trigger] b[i]) is Copy && b[i]->Copy_0 is Root) }

/// §5.3.4, §5.3.5: a client whose root is `old` takes `new` for the next one: it is signed by the keys of the old one and by its own, and
/// is one version newer. (tough refuses a root that names a key ID twice.)
pub open spec fn next_roots(e: Env, old: Bytes, new: Bytes) -> bool {
    root_of(e, old) matches Some(o) && root_of(e, new) matches Some(n) && succeeds(e, o.signed, n) && !repeats(n.sigs)
}

/// The roots that were copied between `a` and `b` are one chain: each one leads to the one of the next version. A client that begins with an
/// older root gets to the current one with these files.
pub open spec fn one_chain(e: Env, a: Seq<Msg>, b: Seq<Msg>) -> bool {
    forall|i: int, j: int| a.len() <= i < b.len() && a.len() <= j < b.len() ==>
        ((#[trigger] b[i]) matches Msg::Copy(Kind::Root(v), _, _, old) ==> ((#[trigger] b[j]) matches Msg::Copy(Kind::Root(w), _, _, new) ==> (w == v + 1 ==> next_roots(e, old, new))))
}

/// What came before without a root changes nothing.
pub proof fn chain_later(e: Env, a: Seq<Msg>, b: Seq<Msg>, c: Seq<Msg>)
    requires no_roots(a, b), b.is_prefix_of(c), one_chain(e, b, c),
    ensures one_chain(e, a, c),
{
    assert forall|i: int, j: int| a.len() <= i < c.len() && a.len() <= j < c.len() implies
        ((#[trigger] c[i]) matches Msg::Copy(Kind::Root(v), _, _, old) ==> ((#[trigger] c[j]) matches Msg::Copy(Kind::Root(w), _, _, new) ==> (w == v + 1 ==> next_roots(e, old, new)))) by {
        if i < b.len() { assert(c[i] == b[i]); }
        if j < b.len() { assert(c[j] == b[j]); }
    }
}

pub broadcast proof fn no_roots_on(a: Seq<Msg>, b: Seq<Msg>, m: Msg)
    requires no_roots(a, b), !(m is Copy && m->Copy_0 is Root),
    ensures #[trigger] no_roots(a, b.push(m)),
{
    let c = b.push(m);
    assert forall|i: int| a.len() <= i < c.len() implies !((#[trigger] c[i]) is Copy && c[i]->Copy_0 is Root) by { if i < b.len() { assert(c[i] == b[i]); } }
}

pub proof fn no_roots_later(a: Seq<Msg>, b: Seq<Msg>, c: Seq<Msg>)
    requires no_roots(a, b), no_roots(b, c), b.is_prefix_of(c),
    ensures no_roots(a, c),
{
    assert forall|i: int| a.len() <= i < c.len() implies !((#[trigger] c[i]) is Copy && c[i]->Copy_0 is Root) by { if i < b.len() { assert(c[i] == b[i]); } }
}

/// Every root up to the current one.
pub open spec fn roots_kept(e: Env, y: Cycle, a: Seq<Msg>, b: Seq<Msg>, dir: Place) -> bool {
    forall|v: nat| 1 <= v <= y.root().version ==> #[trigger] copied(e, y, a, b, Kind::Root(v), dir)
}

/// These targets, or all that a role of the repository lists.
pub open spec fn targets_kept(e: Env, y: Cycle, a: Seq<Msg>, b: Seq<Msg>, dir: Place, subset: Option<Seq<Name>>) -> bool {
    match subset {
        Some(l) => forall|j: int| 0 <= j < l.len() ==> resolve(e, #[trigger] l[j]) is Some
            && target_kept(e, y, a, b, TName { raw: l[j], resolved: resolve(e, l[j])->Some_0 }, dir),
        None => y.tree matches Some(n) && forall|name: TName| #[trigger] lists(n, name) ==> target_kept(e, y, a, b, name, dir),
    }
}

/// What was given out stays so, and counts from any earlier point.
pub proof fn copied_later(e: Env, y: Cycle, a0: Seq<Msg>, a: Seq<Msg>, b: Seq<Msg>, c: Seq<Msg>, k: Kind, dir: Place)
    requires copied(e, y, a, b, k, dir), a0.len() <= a.len(), b.is_prefix_of(c),
    ensures copied(e, y, a0, c, k, dir),
{
    let j = choose|j: int| a.len() <= j < b.len() && (#[trigger] b[j] matches Msg::Copy(k2, d, file, _) && k2 == k && d == dir && file == copy_name(e, y, k));
    assert(c[j] == b[j]);
}

pub proof fn kept_later(e: Env, y: Cycle, a0: Seq<Msg>, a: Seq<Msg>, b: Seq<Msg>, c: Seq<Msg>, name: TName, dir: Place)
    requires target_kept(e, y, a, b, name, dir), a0.len() <= a.len(), b.is_prefix_of(c),
    ensures target_kept(e, y, a0, c, name, dir),
{
    let i = lookup(e, y.tree->Some_0, name)->Hit_0;
    let j = choose|j: int| a.len() <= j < b.len() && (#[trigger] b[j] matches Msg::Saved(n, d, file, _) && n == name && d == dir && file == target_file(e, y, name, i));
    assert(c[j] == b[j]);
}

pub broadcast proof fn copied_on(e: Env, y: Cycle, a: Seq<Msg>, b: Seq<Msg>, m: Msg, k: Kind, dir: Place)
    requires #[trigger] copied(e, y, a, b, k, dir),
    ensures #[trigger] copied(e, y, a, b.push(m), k, dir),
{
    assert(b =~= b.push(m).subrange(0, b.len() as int));
    copied_later(e, y, a, a, b, b.push(m), k, dir);
}

pub proof fn copied_now(e: Env, y: Cycle, a: Seq<Msg>, b: Seq<Msg>, k: Kind, dir: Place, bytes: Bytes)
    requires a.len() <= b.len(),
    ensures copied(e, y, a, b.push(Msg::Copy(k, dir, copy_name(e, y, k), bytes)), k, dir),
{
    let c = b.push(Msg::Copy(k, dir, copy_name(e, y, k), bytes));
    assert(c[b.len() as int] == Msg::Copy(k, dir, copy_name(e, y, k), bytes));
}

pub proof fn all_later(e: Env, y: Cycle, a0: Seq<Msg>, a: Seq<Msg>, b: Seq<Msg>, c: Seq<Msg>, dir: Place)
    requires a0.len() <= a.len(), b.is_prefix_of(c),
    ensures
        metadata_kept(e, y, a, b, dir) ==> metadata_kept(e, y, a0, c, dir), roots_kept(e, y, a, b, dir) ==> roots_kept(e, y, a0, c, dir),
        forall|subset: Option<Seq<Name>>| targets_kept(e, y, a, b, dir, subset) ==> #[trigger] targets_kept(e, y, a0, c, dir, subset),
{
    assert forall|k: Kind| copied(e, y, a, b, k, dir) implies #[trigger] copied(e, y, a0, c, k, dir) by { copied_later(e, y, a0, a, b, c, k, dir); }
    assert forall|n: TName| target_kept(e, y, a, b, n, dir) implies #[trigger] target_kept(e, y, a0, c, n, dir) by { kept_later(e, y, a0, a, b, c, n, dir); }
}

/// What is said here is about what stays the same in the cycle.
pub proof fn kept_in(e: Env, y: Cycle, z: Cycle, a: Seq<Msg>, b: Seq<Msg>, dir: Place)
    requires keeps(y, z),
    ensures
        forall|k: Kind| copied(e, y, a, b, k, dir) == #[trigger] copied(e, z, a, b, k, dir),
        forall|name: TName| target_kept(e, y, a, b, name, dir) == #[trigger] target_kept(e, z, a, b, name, dir),
{
    assert forall|k: Kind| copied(e, y, a, b, k, dir) == #[trigger] copied(e, z, a, b, k, dir) by { assert(copy_name(e, y, k) == copy_name(e, z, k)); }
    assert forall|name: TName| target_kept(e, y, a, b, name, dir) == #[trigger] target_kept(e, z, a, b, name, dir) by {
        assert forall|i: Info| target_file(e, y, name, i) == target_file(e, z, name, i) by {}
    }
}

} // verus!
