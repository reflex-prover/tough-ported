//! Port of tough/src/lib.rs, the part that loads and verifies root.json, timestamp.json, snapshot.json and targets.json.
//! The numbers in the comments are the sections of the TUF specification, as upstream cites them.
//!
//! [port, T5] `async` is gone: loading is one future whose every `.await` is a call to the host. [port, T4] an error is its kind.
use vstd::prelude::*;
use crate::protocol::Tuf as spec;
use crate::protocol::Tuf::*;
use crate::protocol::Tuf::client::*;
use crate::protocol::Tuf::search::Accepted;
use super::coupling::*;
use super::datastore::*;
use super::error::{Error, Result, TransportErrorKind};
use super::given::*;
use super::host::*;
use super::io::*;
use super::map::VecMap;
use super::schema::{self, Key, Metafile, RoleType, Signed, TimestampRole};
use super::schema::de::root_from_slice;
use super::schema::verify::{Role, unverified};
use super::text::{concat, file_name, to_decimal};

verus! {

broadcast use io_facts;

/// `ExpirationEnforcement`. `Unsafe` "does NOT provide TUF security guarantees".
#[derive(Clone, Copy)]
pub enum ExpirationEnforcement { Safe, Unsafe }

impl ExpirationEnforcement {
    // [port, T7]
    pub fn is_safe(self) -> (r: bool)
        ensures r == (self is Safe),
    {
        match self { ExpirationEnforcement::Safe => true, ExpirationEnforcement::Unsafe => false }
    }
}

/// Limits used when fetching repository metadata.
#[derive(Clone, Copy)]
pub struct Limits {
    pub max_root_size: u64,
    pub max_targets_size: u64,
    pub max_timestamp_size: u64,
    pub max_snapshot_size: u64,
    pub max_root_updates: u64,
}

/// 5.3.10, 5.4.4, 5.5.6, 5.6.5: the expiration timestamp in the `[metadata]` file MUST be higher than the fixed update start time.
// [port, T4]
pub fn check_expired<T: Role>(update_start: schema::Timestamp, role: &T) -> (r: Result<()>)
    ensures r is Ok <==> (update_start as int) < T::expires_at(role@), r matches Err(e) ==> e is ExpiredMetadata,
{
    // [fix F3]
    if update_start < role.expires() { Ok(()) } else { Err(Error::ExpiredMetadata) }
}

/// The cycle was begun with these settings.
pub open spec fn begun(y: Cycle, ee: ExpirationEnforcement, start: schema::Timestamp) -> bool {
    y.plan.enforce == (ee is Safe) && y.start == start as int && y.chain.len() > 0 && y.waiting is None
}

/// The settings of a load.
pub open spec fn planned(ee: ExpirationEnforcement, limits: Limits, metadata: Place, targets: Place) -> Plan {
    Plan {
        enforce: ee is Safe, metadata, targets, max_root: limits.max_root_size as nat, max_timestamp: limits.max_timestamp_size as nat,
        max_snapshot: limits.max_snapshot_size as nat, max_targets: limits.max_targets_size as nat, max_updates: limits.max_root_updates as nat,
    }
}

/// Only roots are loaded.
pub open spec fn only_roots(y: Cycle) -> bool {
    y.timestamp is None && y.snapshot is None && y.targets is None && y.tree is None && y.accepted == Set::<Accepted>::empty()
        && y.opened == Set::<(TName, Info)>::empty() && y.older == Seq::<File<Root>>::empty()
}

/// The bytes of every root of the cycle, as they came.
pub open spec fn root_files(e: Env, y: Cycle, first: Bytes, updated: Seq<(u64, Vec<u8>)>) -> bool {
    &&& y.chain.len() == updated.len() + 1
    &&& y.chain[0].bytes == first && root_of(e, first) == Some(y.chain[0].doc)
    &&& signed_for(e, y.chain[0].doc.signed, Top::Root, Body::Root(y.chain[0].doc.signed), y.chain[0].doc.sigs)
        && !repeats(y.chain[0].doc.sigs)
    &&& forall|i: int| 0 <= i < updated.len() ==> (#[trigger] updated[i]).0 == y.chain[i + 1].doc.signed.version && updated[i].1@ == y.chain[i + 1].bytes
            && updated[i].0 == y.chain[0].doc.signed.version + i + 1 && next_roots(e, y.chain[i].bytes, updated[i].1@)
    &&& forall|i: int| 0 <= i < y.chain.len() ==> root_of(e, (#[trigger] y.chain[i]).bytes) == Some(y.chain[i].doc)
}

/// `guard` and `effect`, one action at a time: the functions below leave them closed.
pub proof fn step_is(c: Consts, s: Client, l: Label)
    ensures
        ({
            let (e, y, s_, g) = (c.env, s.cycle->Some_0, effect(s, l), guard(c, s, l));
            match l {
                Label::NoRoot(file, why) => g == no_root(c, s, file, why) && s_ == s,
                Label::KeepRoot => g == (s.cycle is Some && !y.fixed) && s_ == (Client { root: Some(y.chain.last().doc), ..s }),
                Label::KeepTimestamp => g == (s.cycle is Some && y.timestamp is Some && y.snapshot is None) && s_ == (Client { timestamp: Some(y.timestamp->Some_0.doc), ..s }),
                Label::KeepSnapshot => g == (s.cycle is Some && y.snapshot is Some && y.targets is None) && s_ == (Client { snapshot: Some(y.snapshot->Some_0.doc), ..s }),
                Label::DropTimestamp => g == (s.cycle is Some && !y.fixed && s.root == Some(y.chain.last().doc) && fresh(y, y.root().expires) && rotated(y.base, y.root()))
                    && s_ == (Client { timestamp: None, ..s }),
                Label::DropSnapshot => g == (s.cycle is Some && !y.fixed && s.root == Some(y.chain.last().doc) && fresh(y, y.root().expires) && rotated(y.base, y.root()))
                    && s_ == (Client { snapshot: None, ..s }),
                Label::Enough => g == (s.cycle is Some && !y.fixed && y.waiting is None && !may_go_on(y)) && s_ == (Client { cycle: None, ..s }),
                Label::Frozen => g == (s.cycle is Some && !y.fixed && y.newest && !fresh(y, y.root().expires)) && s_ == (Client { cycle: None, ..s }),
                Label::RootDone => g == (s.cycle is Some && !y.fixed && y.newest && s.root == Some(y.chain.last().doc) && fresh(y, y.root().expires)
                    && (rotated(y.base, y.root()) ==> s.timestamp is None && s.snapshot is None)) && s_ == with(s, Cycle { fixed: true, ..y }),
                Label::NewRoot(f) => g == root_ok(e, s, f) && s_ == with(s, Cycle { chain: y.chain.push(f), waiting: None, ..y }),
                Label::NewTimestamp(f) => g == timestamp_ok(e, s, f) && s_ == with(s, Cycle { timestamp: Some(f), waiting: None, ..y }),
                Label::NewSnapshot(f) => g == snapshot_ok(e, s, f) && s_ == with(s, Cycle { snapshot: Some(f), waiting: None, ..y }),
                Label::NewTargets(f) => g == targets_ok(e, s, f) && s_ == with(s, Cycle { targets: Some(f), waiting: None, ..y }),
                Label::NewRole(a) => g == role_ok(e, s, a) && s_ == with(s, Cycle { accepted: y.accepted.insert(a), waiting: None, ..y }),
                Label::Loaded(n, root) => g == (loaded_ok(e, s, n) && root == y.root()) && s_ == with(s, Cycle { tree: Some(n), ..y }),
                _ => true,
            }
        }),
{
}

pub open spec fn key_forms(v: Seq<Key>) -> Seq<Bytes> { v.map_values(|k: Key| k.form@) }

// [port, T7]
fn cloned(keys: Vec<&Key>) -> (r: Vec<Key>)
    ensures key_forms(r@) == keys@.map_values(|k: &Key| k.form@),
{
    let mut out: Vec<Key> = Vec::new();
    let mut i = 0;
    while i < keys.len()
        invariant 0 <= i <= keys@.len(), out@.len() == i, forall|j: int| 0 <= j < i ==> (#[trigger] out@[j]).form@ == keys@[j].form@,
        decreases keys@.len() - i,
    {
        out.push(Key { text: keys[i].text.clone(), form: keys[i].form.clone() });
        i += 1;
    }
    proof { assert(key_forms(out@) =~= keys@.map_values(|k: &Key| k.form@)); }
    out
}

/// `a.iter().ne(b)`
// [port, T7]
fn differ(a: &Vec<Key>, b: &Vec<&Key>) -> (r: bool)
    ensures r == (key_forms(a@) != b@.map_values(|k: &Key| k.form@)),
{
    let ghost (x, y) = (key_forms(a@), b@.map_values(|k: &Key| k.form@));
    if a.len() != b.len() { proof { assert(x.len() != y.len()); } return true; }
    let mut i = 0;
    while i < a.len()
        invariant
            0 <= i <= a@.len(), a@.len() == b@.len(), x == key_forms(a@), y == b@.map_values(|k: &Key| k.form@),
            forall|j: int| 0 <= j < i ==> x[j] == y[j],
        decreases a@.len() - i,
    {
        if !super::map::same_bytes(&a[i].form, &b[i].form) { proof { assert(x[i as int] != y[i as int]); } return true; }
        proof { assert(x[i as int] == y[i as int]); }
        i += 1;
    }
    proof { assert(x =~= y); }
    false
}

/// The update cycle begins: a step of the journal, and no code of upstream's.
// [port, T5]
fn begin<H: Host>(io: &mut Io<H>, Ghost(first): Ghost<File<Root>>, Ghost(kept): Ghost<bool>, Ghost(plan): Ghost<Plan>)
    requires
        old(io).at(None), old(io).s().now is Some, old(io).s().cycle is None, plan.enforce || old(io).c().lax,
        if kept { root_of(old(io).env(), first.bytes) == Some(first.doc) && old(io).s().root == Some(first.doc) } else { shipped_ok(old(io).c(), old(io).s(), first) },
    ensures
        io.at(None), io.did(*old(io), Label::Begin(first, kept, plan)), gave(io.log()) == gave(old(io).log()), io.host == old(io).host,
        io.s().root == old(io).s().root,
        io.s().cycle matches Some(y) && {
            &&& only_roots(y) && y.plan == plan && Some(y.start) == old(io).s().now && y.chain == seq![first] && y.waiting is None && !y.newest && !y.fixed
            &&& y.base == match old(io).s().root { Some(r) => r.signed, None => first.doc.signed }
        },
{
    io.record(Ghost(Label::Begin(first, kept, plan)));
    proof { assert(io.s().cycle->Some_0.older =~= seq![]); }
}

/// Before the first root of a cycle is accepted: nothing was done, or this one action that ends the load.
pub open spec fn only_did<H: Host>(io: Io<H>, old: Io<H>, plan: Plan, root: Bytes) -> bool {
    io.acts() == old.acts() || io.acts() == old.acts().push(io.acts().last()) && begins(io.env(), io.acts().last(), plan, root)
}

/// [port, T3] step 5.2 of `load_root`: the root that the update starts from, its bytes, and the keys that step 5.3.11 compares.
// [port, T1] [port, T2] [port, T4] [port, T5] [port, T7]
fn trusted_root<H: Host>(io: &mut Io<H>, root_bytes: &Vec<u8>, Ghost(plan): Ghost<Plan>) -> (r: Result<(Signed<schema::Root>, Vec<u8>, Vec<Key>, Vec<Key>)>)
    requires
        old(io).at(None), old(io).s().now is Some, old(io).c().shipped.contains(root_bytes@), old(io).s().cycle is None, plan.enforce || old(io).c().lax,
    ensures
        io.at(None), io.follows(*old(io)), gave(io.log()) == gave(old(io).log()), only_did(*io, *old(io), plan, root_bytes@),
        r matches Err(e) ==> io.blames(*old(io), e) && of_store(e),
        r matches Ok((root, trusted, timestamp_keys, snapshot_keys)) ==> {
            &&& io.s().cycle matches Some(y)
            &&& only_roots(y) && y.plan == plan && Some(y.start) == old(io).s().now && y.waiting is None && !y.newest && !y.fixed
            &&& y.chain == seq![File { bytes: trusted@, doc: root@ }] && root_files(io.env(), y, trusted@, seq![])
            &&& key_forms(timestamp_keys@) == online_keys(y.base, Top::Timestamp) && key_forms(snapshot_keys@) == online_keys(y.base, Top::Snapshot)
            &&& io.acts().len() == old(io).acts().len() + 1 && own_ids(io.env(), root@.signed.keys)
        },
{
    hide(guard);
    hide(effect);
    hide(repeats);
    proof { follows_self(*io); at_disk(*io, None); }
    // 5.2. Load the trusted root metadata file. We assume that a good, trusted copy of this file was
    //    shipped with the package manager or software updater using an out-of-band process.
    let shipped = match root_from_slice(&io.host, root_bytes) {
        Some(r) => r,
        None => { proof { step_is(io.c(), io.s(), Label::NoRoot(Some(root_bytes@), Reason::Malformed)); } io.record(Ghost(Label::NoRoot(Some(root_bytes@), Reason::Malformed))); return Err(Error::ParseTrustedMetadata); }
    };
    if let Err(e) = shipped.signed.verify_role(&io.host, &shipped) {
        proof { step_is(io.c(), io.s(), Label::NoRoot(Some(root_bytes@), unverified(e, Body::Root(shipped@.signed)))); }
        io.record(Ghost(Label::NoRoot(Some(root_bytes@), unverified(e, Body::Root(shipped@.signed)))));
        return Err(Error::VerifyTrustedMetadata);
    }

    // [fix F4]: the load begins with the stored root if that is newer, and a rotation is a change against the stored root.
    // Upstream begins every load with the shipped root and compares with its keys.
    let stored = match io.bytes("root.json")? {
        Some(b) => match root_from_slice(&io.host, &b) { Some(r) => Some((r, b)), None => None },
        None => None,
    };
    proof { assert(io.at(None)); }
    // Used in step 5.3.11
    let (original_timestamp_keys, original_snapshot_keys) = match &stored {
        Some((r, _)) => (cloned(r.signed.keys(RoleType::Timestamp)), cloned(r.signed.keys(RoleType::Snapshot))),
        None => (cloned(shipped.signed.keys(RoleType::Timestamp)), cloned(shipped.signed.keys(RoleType::Snapshot))),
    };
    let ghost mut kept = false;
    let (root, trusted_root_bytes) = match stored {
        Some((r, b)) => if r.signed.version.get() > shipped.signed.version.get() {
            if let Err(e) = r.signed.verify_role(&io.host, &r) {
                proof { step_is(io.c(), io.s(), Label::NoRoot(None, unverified(e, Body::Root(r@.signed)))); }
                io.record(Ghost(Label::NoRoot(None, unverified(e, Body::Root(r@.signed)))));
                return Err(Error::VerifyTrustedMetadata);
            }
            proof { kept = true; }
            (r, b)
        } else { (shipped, root_bytes.clone()) },
        None => (shipped, root_bytes.clone()),
    };
    begin(io, Ghost(File { bytes: trusted_root_bytes@, doc: root@ }), Ghost(kept), Ghost(plan));
    Ok((root, trusted_root_bytes, original_timestamp_keys, original_snapshot_keys))
}

/// A cycle that still looks for newer roots.
pub open spec fn updating(y: Cycle) -> bool { !y.newest && !y.fixed && y.waiting is None }

/// [port, T3] steps 5.3.3 to 5.3.7 of `load_root`, for one version: the successor of `root`, or that there is none.
// [port, T2] [port, T4] [port, T5] [port, T6] [port, T7]
fn next_root<H: Host>(io: &mut Io<H>, root: &Signed<schema::Root>, original_root_version: u64, max_root_size: u64, max_root_updates: u64, metadata_base_url: &H::Url)
    -> (r: Result<Option<(Signed<schema::Root>, u64, Vec<u8>)>>)
    requires
        old(io).at(None), old(io).s().cycle matches Some(y) && updating(y) && y.chain.len() > 0 && y.chain.last().doc == root@
            && (y.chain.len() == 1 || old(io).s().root == Some(root@)) && root.signed.version@ == original_root_version + y.chain.len() - 1
            && y.plan.metadata == metadata_base_url@ && y.plan.max_root == max_root_size && y.plan.max_updates == max_root_updates,
        H::slashed(*metadata_base_url), own_ids(old(io).env(), root@.signed.keys),
    ensures
        io.at(None), io.went(*old(io), Part::Load), r matches Err(e) ==> io.blames(*old(io), e) && of_store(e),
        r matches Ok(None) ==> io.s().root == old(io).s().root && io.s().cycle == Some(Cycle { newest: true, ..old(io).s().cycle->Some_0 }),
        r matches Ok(Some((new_root, version, data))) ==> {
            let y = old(io).s().cycle->Some_0;
            &&& io.s().cycle == Some(Cycle { chain: y.chain.push(File { bytes: data@, doc: new_root@ }), ..y })
            &&& version == new_root.signed.version@ && version == root.signed.version@ + 1 && version - original_root_version <= max_root_updates
            &&& root_of(io.env(), data@) == Some(new_root@) && succeeds(io.env(), root@.signed, new_root@) && !repeats(new_root@.sigs)
        },
{
    hide(guard);
    hide(effect);
    hide(repeats);
    proof { follows_self(*io); }
    // 5.3.2. Let N denote the version number of the trusted root metadata file.
    //
    // 5.3.3. Try downloading version N+1 of the root metadata file, up to some X number of bytes
    //   (because the size is unknown). The filename used to download the root metadata file is of the fixed form
    //   VERSION_NUMBER.FILENAME.EXT (e.g., 42.root.json). If this file is not available, or we have downloaded more
    //   than Y number of root metadata files, then go to step 5.3.10.
    let version = root.signed.version.get();
    // At the limit tough does not go to step 5.3.10: the load ends with an error, and the port keeps that (K3 in findings.md).
    // [port, T6] upstream: `version < original_root_version + max_root_updates`, which may overflow
    if version - original_root_version >= max_root_updates { proof { step_is(io.c(), io.s(), Label::Enough); } io.record(Ghost(Label::Enough)); return Err(Error::MaxUpdatesExceeded); }
    // [port, T6] there is no version after the last number
    let next = match version.checked_add(1) { Some(n) => n, None => { proof { step_is(io.c(), io.s(), Label::Enough); } io.record(Ghost(Label::Enough)); return Err(Error::MaxUpdatesExceeded); } };
    let path = concat(to_decimal(next).as_str(), ".root.json");
    let url = match io.host.url_join(metadata_base_url, path.as_str()) { Some(u) => u, None => { proof { blames_join(*old(io), *io, Want::Root); } return Err(Error::JoinUrl); } };
    let stream = match fetch_max_size(io, &url, max_root_size, Ghost(Want::Root)) {
        Err(_) => return Ok(None), // If this file is not available, then go to step 5.3.10.
        Ok(stream) => stream,
    };
    let data = match stream.into_vec(io, Ghost(Want::Root)) {
        Ok(d) => d,
        Err(Error::Transport(TransportErrorKind::FileNotFound)) => return Ok(None),
        Err(e) => return Err(e),
    };
    let new_root = match root_from_slice(&io.host, &data) {
        Some(r) => r,
        None => { return Err(io.refuse(Ghost(Want::Root), Ghost(data@), Ghost(Reason::Malformed), Error::ParseMetadata)); }
    };

    // 5.3.4. Check signatures. Version N+1 of the root metadata file MUST have been
    //   signed by: (1) a threshold of keys specified in the trusted root metadata file
    //   (version N), and (2) a threshold of keys specified in the new root metadata
    //   file being validated (version N+1).
    if let Err(e) = root.signed.verify_role(&io.host, &new_root) {
        return Err(io.refuse(Ghost(Want::Root), Ghost(data@), Ghost(unverified(e, Body::Root(new_root@.signed))), Error::VerifyMetadata));
    }
    if let Err(e) = new_root.signed.verify_role(&io.host, &new_root) {
        return Err(io.refuse(Ghost(Want::Root), Ghost(data@), Ghost(unverified(e, Body::Root(new_root@.signed))), Error::VerifyMetadata));
    }

    // 5.3.5. Check for a rollback attack. The version number of the new root
    // metadata (version N+1) MUST be exactly the version in the trusted root
    // metadata (version N) incremented by one, that is precisely N+1.
    if new_root.signed.version.get() != next {
        return Err(io.refuse(Ghost(Want::Root), Ghost(data@), Ghost(Reason::Older), Error::OlderMetadata));
    }

    // 5.3.6. Note that the expiration of the new (intermediate) root metadata file does
    //   not matter yet, because we will check for it in step 5.3.10.
    //
    // 5.3.7. Set the trusted root metadata file to the new root metadata file.
    //
    // (This is where version N+1 becomes version N.)
    let ghost f = File { bytes: data@, doc: new_root@ };
    proof { step_is(io.c(), io.s(), Label::NewRoot(f)); }
    io.record(Ghost(Label::NewRoot(f)));
    Ok(Some((new_root, next, data)))
}

/// Steps 0 and 1 of the client application, which load the current root metadata file based on a trusted root metadata
/// file. Also returns the raw bytes of the trusted root, and of each newer root version through the current one, with
/// its version.
// [port, T1] [port, T2] [port, T3] [port, T4] [port, T5] [port, T7] [fix F7]
pub fn load_root<H: Host>(io: &mut Io<H>, root_bytes: &Vec<u8>, max_root_size: u64, max_root_updates: u64, metadata_base_url: &H::Url,
    expiration_enforcement: ExpirationEnforcement, update_start: schema::Timestamp, Ghost(plan): Ghost<Plan>) -> (r: Result<(Signed<schema::Root>, Vec<u8>, Vec<(u64, Vec<u8>)>)>)
    requires
        old(io).at(None), old(io).s().now == Some(update_start as int), old(io).c().shipped.contains(root_bytes@), old(io).s().cycle is None,
        expiration_enforcement is Safe || old(io).c().lax,
        H::slashed(*metadata_base_url),
        plan.enforce == (expiration_enforcement is Safe), plan.metadata == metadata_base_url@, plan.max_root == max_root_size, plan.max_updates == max_root_updates,
    ensures
        io.at(None), io.follows(*old(io)), gave(io.log()) == gave(old(io).log()), one_cycle(io.env(), old(io).acts(), io.acts(), plan, root_bytes@),
        r matches Err(e) ==> io.blames(*old(io), e) && of_store(e),
        r matches Ok((root, trusted, updated)) ==> {
            &&& io.s().cycle matches Some(y)
            &&& begun(y, expiration_enforcement, update_start) && only_roots(y) && y.fixed && y.chain.last().doc == root@ && y.plan == plan
            &&& root_files(io.env(), y, trusted@, updated@)
            &&& io.acts().len() > old(io).acts().len() && own_ids(io.env(), root@.signed.keys)
        },
{
    hide(guard);
    hide(effect);
    hide(repeats);
    hide(root_files);
    let ghost a0 = io.acts();
    let first = trusted_root(io, root_bytes, Ghost(plan));
    proof { one_did(io.env(), a0, io.acts(), plan, root_bytes@); follows_self(*io); }
    let (mut root, trusted_root_bytes, original_timestamp_keys, original_snapshot_keys) = first?;
    let ghost io1 = *io;
    let ghost base = io.s().cycle->Some_0.base;
    // Used in step 5.3
    let original_root_version = root.signed.version.get();
    let mut updated_root_bytes: Vec<(u64, Vec<u8>)> = Vec::new();

    // 5.3. Update the root metadata file. Since it may now be signed using entirely different keys,
    //    the client must somehow be able to establish a trusted line of continuity to the latest
    //    set of keys. To do so, the client MUST download intermediate root metadata files, until
    //    the latest available one is reached. Therefore, it MUST temporarily turn on consistent
    //    snapshots in order to download versioned root metadata files as described next.
    loop
        invariant_except_break
            !io.s().cycle->Some_0.newest,
        invariant
            io.at(None), io.follows(*old(io)), io1.follows(*old(io)), io.went(io1, Part::Load), io.s().cycle is Some,
            a0 == old(io).acts(), one_cycle(io.env(), a0, io1.acts(), plan, root_bytes@), io1.acts().len() > a0.len(), gave(io1.log()) == gave(old(io).log()),
            begun(io.s().cycle->Some_0, expiration_enforcement, update_start), only_roots(io.s().cycle->Some_0), io.s().cycle->Some_0.plan == plan,
            !io.s().cycle->Some_0.fixed, io.s().cycle->Some_0.base == base,
            io.s().cycle->Some_0.chain.last().doc == root@,
            io.s().cycle->Some_0.chain.len() == 1 || io.s().root == Some(root@),
            root_files(io.env(), io.s().cycle->Some_0, trusted_root_bytes@, updated_root_bytes@),
            root.signed.version@ == original_root_version + updated_root_bytes@.len(), original_root_version == io.s().cycle->Some_0.chain[0].doc.signed.version,
            H::slashed(*metadata_base_url), plan.metadata == metadata_base_url@, plan.max_root == max_root_size, plan.max_updates == max_root_updates,
            io.s().cycle->Some_0.chain.len() == updated_root_bytes@.len() + 1, own_ids(io.env(), root@.signed.keys),
        ensures io.s().cycle->Some_0.newest,
        decreases max_root_updates - (root.signed.version@ - original_root_version),
    {
        let ghost y0 = io.s().cycle->Some_0;
        let ghost io2 = *io;
        let next = next_root(io, &root, original_root_version, max_root_size, max_root_updates, metadata_base_url);
        proof { went_twice(io1, io2, *io, Part::Load); cycled(io.env(), a0, io1, *io, plan, root_bytes@); }
        let (new_root, version, data) = match next? {
            Some(n) => n,
            None => { proof { same_files(io.env(), y0, io.s().cycle->Some_0, trusted_root_bytes@, updated_root_bytes@); } break }
        };
        let ghost u0 = updated_root_bytes@;
        proof { chain_grows(io.env(), y0, io.s().cycle->Some_0, trusted_root_bytes@, u0, (version, data), new_root@); }
        updated_root_bytes.push((version, data));
        root = new_root;

        // 5.3.8. Persist root metadata. The client MUST write the file to non-volatile storage
        // as FILENAME.EXT (e.g. root.json).
        proof { step_is(io.c(), io.s(), Label::KeepRoot); }
        let ghost io2 = *io;
        let kept = io.create_root(&root);
        proof { went_twice(io1, io2, *io, Part::Load); cycled(io.env(), a0, io1, *io, plan, root_bytes@); }
        kept?;

        // 5.3.9. Repeat 5.3.2 through 5.3.9.
    }

    let ghost y = io.s().cycle->Some_0;
    let done = finish_root(io, &root, &original_timestamp_keys, &original_snapshot_keys, expiration_enforcement, update_start);
    proof { cycled(io.env(), a0, io1, *io, plan, root_bytes@); }
    done?;
    proof { same_files(io.env(), y, io.s().cycle->Some_0, trusted_root_bytes@, updated_root_bytes@); }

    // 5.3.12. Set whether consistent snapshots are used as per the trusted root metadata file (see
    //   Section 4.3).
    //
    // (This is done by checking the value of root.signed.consistent_snapshot throughout this
    // library.)
    Ok((root, trusted_root_bytes, updated_root_bytes))
}

/// [port, T3] steps 5.3.10 and 5.3.11 of `load_root`.
// [port, T1] [port, T5] [fix F7]
fn finish_root<H: Host>(io: &mut Io<H>, root: &Signed<schema::Root>, original_timestamp_keys: &Vec<Key>, original_snapshot_keys: &Vec<Key>,
    expiration_enforcement: ExpirationEnforcement, update_start: schema::Timestamp) -> (r: Result<()>)
    requires
        old(io).at(None), old(io).s().cycle matches Some(y) && begun(y, expiration_enforcement, update_start) && y.newest && !y.fixed && y.chain.last().doc == root@
            && key_forms(original_timestamp_keys@) == online_keys(y.base, Top::Timestamp) && key_forms(original_snapshot_keys@) == online_keys(y.base, Top::Snapshot),
        own_ids(old(io).env(), root@.signed.keys),
    ensures
        io.at(None), io.went(*old(io), Part::Load), r matches Err(e) ==> io.blames(*old(io), e) && of_store(e),
        r is Ok ==> io.s().cycle == Some(Cycle { fixed: true, ..old(io).s().cycle->Some_0 }),
{
    hide(guard);
    hide(effect);
    hide(repeats);
    proof { follows_self(*io); step_is(io.c(), io.s(), Label::KeepRoot); }
    io.create_root(root)?;

    // 5.3.10. Check for a freeze attack. The expiration timestamp in the trusted root
    // metadata file MUST be higher than the fixed update start time. If the trusted root metadata
    // file has expired, abort the update cycle, report the potential freeze attack.
    if expiration_enforcement.is_safe() {
        if let Err(e) = check_expired(update_start, &root.signed) { proof { step_is(io.c(), io.s(), Label::Frozen); } io.record(Ghost(Label::Frozen)); return Err(e); }
    }

    // 5.3.11. If the timestamp and / or snapshot keys have been rotated, then delete the trusted
    //   timestamp and snapshot metadata files. This is done in order to recover from fast-forward
    //   attacks after the repository has been compromised and recovered.
    if differ(original_timestamp_keys, &root.signed.keys(RoleType::Timestamp))
        || differ(original_snapshot_keys, &root.signed.keys(RoleType::Snapshot))
    {
        proof { step_is(io.c(), io.s(), Label::DropTimestamp); }
        let r1 = io.remove_timestamp();
        proof { step_is(io.c(), io.s(), Label::DropSnapshot); }
        let r2 = io.remove_snapshot();
        r1?;
        r2?;
    }
    proof { step_is(io.c(), io.s(), Label::RootDone); }
    io.record(Ghost(Label::RootDone));
    Ok(())
}

/// One more root.
proof fn chain_grows(e: Env, y: Cycle, z: Cycle, first: Bytes, updated: Seq<(u64, Vec<u8>)>, x: (u64, Vec<u8>), doc: spec::Signed<Root>)
    requires
        root_files(e, y, first, updated), z.chain == y.chain.push(File { bytes: x.1@, doc }), x.0 == doc.signed.version,
        x.0 == y.chain[0].doc.signed.version + updated.len() + 1,
        root_of(e, x.1@) == Some(doc), succeeds(e, y.chain.last().doc.signed, doc), !repeats(doc.sigs),
    ensures root_files(e, z, first, updated.push(x)),
{
    let u = updated.push(x);
    assert(z.chain[0] == y.chain[0]);
    assert(root_of(e, y.chain[y.chain.len() - 1].bytes) == Some(y.chain.last().doc));
    assert forall|i: int| 0 <= i < u.len() implies (#[trigger] u[i]).0 == z.chain[i + 1].doc.signed.version && u[i].1@ == z.chain[i + 1].bytes
        && u[i].0 == z.chain[0].doc.signed.version + i + 1 && next_roots(e, z.chain[i].bytes, u[i].1@) by {
        assert(z.chain[i] == y.chain[i]);
        if i < updated.len() { assert(u[i] == updated[i]); assert(z.chain[i + 1] == y.chain[i + 1]); }
    }
    assert forall|i: int| 0 <= i < z.chain.len() implies root_of(e, (#[trigger] z.chain[i]).bytes) == Some(z.chain[i].doc) by { if i < y.chain.len() { assert(z.chain[i] == y.chain[i]); } }
}

proof fn same_files(e: Env, y: Cycle, z: Cycle, first: Bytes, updated: Seq<(u64, Vec<u8>)>)
    requires root_files(e, y, first, updated), z.chain == y.chain,
    ensures root_files(e, z, first, updated),
{
}

proof fn one_did(e: Env, a: Acts, b: Acts, plan: Plan, root: Bytes)
    requires b == a || b == a.push(b.last()) && begins(e, b.last(), plan, root),
    ensures one_cycle(e, a, b, plan, root),
{
    assert(a =~= b.subrange(0, a.len() as int));
}

/// What a cycle goes on to do belongs to it.
proof fn cycled<H: Host>(e: Env, a: Acts, io1: Io<H>, io: Io<H>, plan: Plan, root: Bytes)
    requires one_cycle(e, a, io1.acts(), plan, root), io1.acts().len() > a.len(), io.went(io1, Part::Load),
    ensures one_cycle(e, a, io.acts(), plan, root), io.acts().len() > a.len(),
{
    went_acts(io1, io, Part::Load);
    cycle_on(e, a, io1.acts(), io.acts(), plan, root);
}

/// The root update is done.
pub open spec fn rooted(s: Client, root: spec::Signed<Root>, ee: ExpirationEnforcement, start: schema::Timestamp) -> bool {
    s.cycle matches Some(y) && begun(y, ee, start) && y.fixed && y.chain.last().doc == root && y.tree is None
}

/// The cycle's files come from here.
pub open spec fn from_place(s: Client, metadata: Place) -> bool { s.cycle matches Some(y) && y.plan.metadata == metadata }

/// [port, T3] step 5.4.3 of `load_timestamp`: the new file against the stored one.
// [port, T2] [port, T4] [port, T5]
fn timestamp_not_older<H: Host>(io: &mut Io<H>, root: &Signed<schema::Root>, timestamp: &Signed<TimestampRole>, snapshot_meta: &Metafile, Ghost(data): Ghost<Bytes>)
    -> (r: Result<()>)
    requires
        old(io).at(Some(Msg::Data(data))), old(io).s().cycle matches Some(y) && y.waiting == Some(Want::Timestamp) && y.chain.last().doc == root@,
        !repeats(timestamp@.sigs), signed_for(old(io).env(), root@.signed, Top::Timestamp, Body::Timestamp(timestamp@.signed), timestamp@.sigs),
        (old(io).env().timestamp_in)(data) == Some(timestamp@), only_snapshot(timestamp@.signed), timestamp@.signed.meta[snapshot_json()] == snapshot_meta@,
    ensures
        r is Ok ==> io.same(*old(io)) && io.at(Some(Msg::Data(data)))
            && (trusted_timestamp(io.env(), root@.signed, io.s().timestamp) matches Some(o) ==> only_snapshot(o) && o.version <= timestamp@.signed.version
                && o.meta[snapshot_json()].version <= snapshot_meta@.version),
        r matches Err(e) ==> io.at(None) && io.went(*old(io), Part::Load) && io.blames(*old(io), e) && of_store(e),
{
    hide(guard);
    hide(effect);
    hide(repeats);
    proof { follows_self(*io); }
    let ghost want = Want::Timestamp;
    // 5.4.3.1. Check for a rollback attack. The version number of the trusted timestamp metadata file,
    //   if any, must be less than or equal to the version number of the new timestamp metadata
    //   file. If the new timestamp metadata file is older than the trusted timestamp metadata
    //   file, discard it, abort the update cycle, and report the potential rollback attack.
    let old_bytes = match io.bytes("timestamp.json") {
        Ok(b) => b,
        Err(err) => { return Err(io.refuse(Ghost(want), Ghost(data), Ghost(Reason::Host(Call::Read)), err)); }
    };
    let old_timestamp = match &old_bytes { Some(b) => io.host.timestamp_from(b), None => None };
    proof { assert(as_doc(old_timestamp) == io.s().timestamp && (io.s().timestamp matches Some(d) ==> !repeats(d.sigs))) by { at_disk(*io, Some(Msg::Data(data))); } }
    if let Some(old_timestamp) = old_timestamp {
        match root.signed.verify_role(&io.host, &old_timestamp) {
            Ok(()) => {
                if old_timestamp.signed.version.get() > timestamp.signed.version.get() {
                    return Err(io.refuse(Ghost(want), Ghost(data), Ghost(Reason::Older), Error::OlderMetadata));
                }
                // 4.6 trusted timestamp meta must have one entry, snapshot.json
                if old_timestamp.signed.meta.len() != 1 {
                    return Err(io.refuse(Ghost(want), Ghost(data), Ghost(Reason::Entries), Error::TimestampMetaLength));
                }
                let old_snapshot_meta = match old_timestamp.signed.meta.get(&to_owned("snapshot.json")) {
                    Some(m) => m,
                    None => { return Err(io.refuse(Ghost(want), Ghost(data), Ghost(Reason::NoEntry), Error::MissingSnapshotMeta)); }
                };
                proof { one_name(old_timestamp@.signed.meta); }
                // 5.4.3.2 trusted snapshot version less than or equal to new snapshot version
                // (rollback attack to fetch older snapshot object)
                if old_snapshot_meta.version.get() > snapshot_meta.version.get() {
                    return Err(io.refuse(Ghost(want), Ghost(data), Ghost(Reason::OlderEntry), Error::OlderSnapshotInTimestamp));
                }
            }
            Err(err) => {
                // [port, T4] upstream also goes on when the host cannot serialize the old file
                if let Error::JsonSerialization = err {
                    return Err(io.refuse(Ghost(want), Ghost(data), Ghost(unverified(err, Body::Timestamp(old_timestamp@.signed))), err));
                }
            }
        }
    }

    Ok(())
}

/// Step 2 of the client application, which loads the timestamp metadata file. Also returns the
/// raw bytes of the file.
// [port, T2] [port, T4] [port, T5]
pub fn load_timestamp<H: Host>(io: &mut Io<H>, root: &Signed<schema::Root>, max_timestamp_size: u64, metadata_base_url: &H::Url,
    expiration_enforcement: ExpirationEnforcement, update_start: schema::Timestamp) -> (r: Result<(Signed<TimestampRole>, Vec<u8>)>)
    requires
        old(io).at(None), rooted(old(io).s(), root@, expiration_enforcement, update_start), old(io).s().cycle->Some_0.timestamp is None,
        old(io).s().cycle->Some_0.snapshot is None, own_ids(old(io).env(), root@.signed.keys), H::slashed(*metadata_base_url), from_place(old(io).s(), metadata_base_url@), old(io).s().cycle->Some_0.plan.max_timestamp == max_timestamp_size,
    ensures
        io.at(None), io.went(*old(io), Part::Load), r matches Err(e) ==> io.blames(*old(io), e) && of_store(e),
        r matches Ok((timestamp, data)) ==> only_snapshot(timestamp@.signed) && io.s() == (Client {
            timestamp: Some(timestamp@),
            cycle: Some(Cycle { timestamp: Some(File { bytes: data@, doc: timestamp@ }), ..old(io).s().cycle->Some_0 }), ..old(io).s() }),
{
    hide(guard);
    hide(effect);
    hide(repeats);
    proof { follows_self(*io); names_differ(); }
    let ghost e = io.env();
    let ghost want = Want::Timestamp;
    // 5.4.1. Download the timestamp metadata file, up to Y number of bytes (because the size is
    //    unknown.) The filename used to download the timestamp metadata file is of the fixed form FILENAME.EXT
    //    (e.g., timestamp.json).
    let url = match io.host.url_join(metadata_base_url, "timestamp.json") { Some(u) => u, None => { proof { blames_join(*old(io), *io, want); } return Err(Error::JoinUrl); } };
    let stream = fetch_max_size(io, &url, max_timestamp_size, Ghost(want))?;
    let ghost s = io.s();
    let data = stream.into_vec(io, Ghost(want))?;
    let timestamp = match io.host.timestamp_from(&data) {
        Some(t) => t,
        None => { return Err(io.refuse(Ghost(want), Ghost(data@), Ghost(Reason::Malformed), Error::ParseMetadata)); }
    };
    let ghost f = File { bytes: data@, doc: timestamp@ };

    // 5.4.2. Check signatures. The new timestamp metadata file must have been signed by a threshold
    //   of keys specified in the trusted root metadata file.
    if let Err(err) = root.signed.verify_role(&io.host, &timestamp) {
        return Err(io.refuse(Ghost(want), Ghost(data@), Ghost(unverified(err, Body::Timestamp(timestamp@.signed))), Error::VerifyMetadata));
    }

    // 4.6. The meta component must contain exactly one entry, snapshot.json
    let snapshot_json = to_owned("snapshot.json");
    if timestamp.signed.meta.len() != 1 {
        return Err(io.refuse(Ghost(want), Ghost(data@), Ghost(Reason::Entries), Error::TimestampMetaLength));
    }
    let snapshot_meta = match timestamp.signed.meta.get(&snapshot_json) {
        Some(m) => m,
        None => { return Err(io.refuse(Ghost(want), Ghost(data@), Ghost(Reason::NoEntry), Error::MissingSnapshotMeta)); }
    };
    proof { one_name(timestamp@.signed.meta); }

    timestamp_not_older(io, root, &timestamp, snapshot_meta, Ghost(data@))?;

    // 5.4.4. Check for a freeze attack. The expiration timestamp in the new timestamp
    // metadata file MUST be higher than the fixed update start time. If so, the new timestamp
    // metadata file becomes the trusted timestamp metadata file.
    if expiration_enforcement.is_safe() {
        if let Err(err) = check_expired(update_start, &timestamp.signed) {
            return Err(io.refuse(Ghost(want), Ghost(data@), Ghost(Reason::Expired), err));
        }
    }
    proof { step_is(io.c(), io.s(), Label::NewTimestamp(f)); }
    io.record(Ghost(Label::NewTimestamp(f)));
    proof { step_is(io.c(), io.s(), Label::KeepTimestamp); }

    // Now that everything seems okay, write the timestamp file to the datastore.
    io.create_timestamp(&timestamp)?;

    Ok((timestamp, data))
}

// [port, T7]
pub fn to_owned(s: &str) -> (r: String)
    ensures r@ == s@,
{
    let mut out = String::new();
    out.push_str(s);
    proof { assert(out@ =~= s@); }
    out
}

/// A listing with one entry, snapshot.json, is what 4.6 asks for.
proof fn one_name(m: Map<Name, Meta>)
    ensures
        m.dom().len() == 1 && m.contains_key(snapshot_json()) ==> forall|k: Name| #[trigger] m.contains_key(k) <==> k == snapshot_json(),
        (forall|k: Name| #[trigger] m.contains_key(k) <==> k == snapshot_json()) ==> m.dom().len() == 1,
{
    let d = m.dom();
    if d.len() == 1 && m.contains_key(snapshot_json()) {
        assert forall|k: Name| #[trigger] m.contains_key(k) implies k == snapshot_json() by {
            if k != snapshot_json() {
                let rest = d.remove(snapshot_json());
                assert(rest.contains(k));
                assert(rest.len() == 0);
            }
        }
    }
    if forall|k: Name| #[trigger] m.contains_key(k) <==> k == snapshot_json() {
        assert forall|k: Name| #[trigger] d.contains(k) <==> Set::<Name>::empty().insert(snapshot_json()).contains(k) by { assert(m.contains_key(k) <==> d.contains(k)); }
        assert(d =~= Set::<Name>::empty().insert(snapshot_json()));
    }
}

/// [port, T3] the download of a listed file, which upstream writes out three times: its length and hash are the listed ones.
// [port, T4] [port, T5]
pub fn fetch_listed<H: Host>(io: &mut Io<H>, url: &H::Url, meta: &Metafile, max_size: u64, Ghost(want): Ghost<Want>) -> (r: Result<TransportStream<H>>)
    requires H::as_joined(*url), old(io).at(None), can_ask(old(io).env(), old(io).s(), want, url@),
    ensures requested(r, *io, *old(io), want, url@, match meta.length { Some(n) => n as nat, None => max_size as nat }, meta@.sha256),
{
    let size = match meta.length { Some(n) => n, None => max_size };
    if let Some(hashes) = &meta.hashes { fetch_sha256(io, url, size, &hashes.sha256, Ghost(want)) } else { fetch_max_size(io, url, size, Ghost(want)) }
}

/// [port, T3] step 5.5.5 of `load_snapshot`: the new file against the stored one.
// [port, T2] [port, T4] [port, T5]
fn snapshot_not_older<H: Host>(io: &mut Io<H>, root: &Signed<schema::Root>, snapshot: &Signed<schema::Snapshot>, Ghost(data): Ghost<Bytes>) -> (r: Result<()>)
    requires
        old(io).at(Some(Msg::Data(data))), old(io).s().cycle matches Some(y) && y.waiting == Some(Want::Snapshot) && y.chain.last().doc == root@,
        !repeats(snapshot@.sigs), signed_for(old(io).env(), root@.signed, Top::Snapshot, Body::Snapshot(snapshot@.signed), snapshot@.sigs),
        (old(io).env().snapshot_in)(data) == Some(snapshot@), snapshot@.signed.meta.contains_key(targets_json()),
    ensures
        r is Ok ==> io.same(*old(io)) && io.at(Some(Msg::Data(data)))
            && (trusted_snapshot(io.env(), root@.signed, io.s().snapshot) matches Some(o) ==> o.meta.contains_key(targets_json())
                && o.version <= snapshot@.signed.version && no_older(o, snapshot@.signed)),
        r matches Err(e) ==> io.at(None) && io.went(*old(io), Part::Load) && io.blames(*old(io), e) && of_store(e),
{
    hide(guard);
    hide(effect);
    hide(repeats);
    proof { follows_self(*io); }
    let ghost want = Want::Snapshot;
    // 5.5.5. Check for a rollback attack.
    let old_bytes = match io.bytes("snapshot.json") {
        Ok(b) => b,
        Err(err) => { return Err(io.refuse(Ghost(want), Ghost(data), Ghost(Reason::Host(Call::Read)), err)); }
    };
    let old_snapshot = match &old_bytes { Some(b) => io.host.snapshot_from(b), None => None };
    proof { assert(as_doc(old_snapshot) == io.s().snapshot && (io.s().snapshot matches Some(d) ==> !repeats(d.sigs))) by { at_disk(*io, Some(Msg::Data(data))); } }
    if let Some(old_snapshot) = old_snapshot {
        match root.signed.verify_role(&io.host, &old_snapshot) {
            Ok(()) => {
                if let Err(err) = check_not_older(&old_snapshot, snapshot) {
                    return Err(io.refuse(Ghost(want), Ghost(data), Ghost(rolled_back(err)), err));
                }
            }
            Err(err) => {
                // [port, T4] upstream also goes on when the host cannot serialize the old file
                if let Error::JsonSerialization = err {
                    return Err(io.refuse(Ghost(want), Ghost(data), Ghost(unverified(err, Body::Snapshot(old_snapshot@.signed))), err));
                }
            }
        }
    }

    Ok(())
}

/// Step 3 of the client application, which loads the snapshot metadata file. Also returns the raw
/// bytes of the file.
// [port, T1] [port, T2] [port, T3] [port, T4] [port, T5]
pub fn load_snapshot<H: Host>(io: &mut Io<H>, root: &Signed<schema::Root>, timestamp: &Signed<TimestampRole>, max_snapshot_size: u64,
    metadata_base_url: &H::Url, expiration_enforcement: ExpirationEnforcement, update_start: schema::Timestamp)
    -> (r: Result<(Signed<schema::Snapshot>, Vec<u8>)>)
    requires
        old(io).at(None), rooted(old(io).s(), root@, expiration_enforcement, update_start), own_ids(old(io).env(), root@.signed.keys),
        old(io).s().cycle->Some_0.timestamp matches Some(f) && f.doc == timestamp@, old(io).s().timestamp == Some(timestamp@),
        old(io).s().cycle->Some_0.snapshot is None, old(io).s().cycle->Some_0.targets is None, only_snapshot(timestamp@.signed),
        H::slashed(*metadata_base_url), from_place(old(io).s(), metadata_base_url@), old(io).s().cycle->Some_0.plan.max_snapshot == max_snapshot_size,
    ensures
        io.at(None), io.went(*old(io), Part::Load), r matches Err(e) ==> io.blames(*old(io), e) && of_store(e),
        r matches Ok((snapshot, data)) ==> snapshot@.signed.meta.contains_key(targets_json()) && io.s() == (Client {
            snapshot: Some(snapshot@),
            cycle: Some(Cycle { snapshot: Some(File { bytes: data@, doc: snapshot@ }), ..old(io).s().cycle->Some_0 }), ..old(io).s() }),
{
    hide(guard);
    hide(effect);
    hide(repeats);
    proof { follows_self(*io); names_differ(); }
    let ghost e = io.env();
    let ghost want = Want::Snapshot;
    // 5.5.1. Download snapshot metadata file, up to the number of bytes specified in the timestamp
    //    metadata file. If consistent snapshots are not used (see Section 7), then the filename
    //    used to download the snapshot metadata file is of the fixed form FILENAME.EXT (e.g.,
    //    snapshot.json). Otherwise, the filename is of the form VERSION_NUMBER.FILENAME.EXT (e.g.,
    //    42.snapshot.json), where VERSION_NUMBER is the version number of the snapshot metadata
    //    file listed in the timestamp metadata file.
    let snapshot_meta = match timestamp.signed.meta.get(&to_owned("snapshot.json")) { Some(m) => m, None => { proof { assert(timestamp@.signed.meta.contains_key(snapshot_json())); } return Err(Error::MetaMissing); } };
    let path = file_name(root.signed.consistent_snapshot, snapshot_meta.version.get(), "snapshot.json");
    let url = match io.host.url_join(metadata_base_url, path.as_str()) { Some(u) => u, None => { proof { blames_join(*old(io), *io, want); } return Err(Error::JoinUrl); } };
    let stream = fetch_listed(io, &url, snapshot_meta, max_snapshot_size, Ghost(want))?;
    let ghost s = io.s();
    proof { assert(io.went(*old(io), Part::Load)); }
    let data = stream.into_vec(io, Ghost(want))?;
    proof { assert(io.went(*old(io), Part::Load)); }
    let snapshot = match io.host.snapshot_from(&data) {
        Some(n) => n,
        None => { return Err(io.refuse(Ghost(want), Ghost(data@), Ghost(Reason::Malformed), Error::ParseMetadata)); }
    };
    let ghost f = File { bytes: data@, doc: snapshot@ };

    // 5.5.2, 5.5.4. Check against timestamp metadata. The hashes and version number of the new snapshot
    //   metadata file MUST match the hashes and version number listed in timestamp metadata.
    //
    // (We already checked the hash in `fetch_sha256` above.)
    if snapshot.signed.version.get() != snapshot_meta.version.get() {
        return Err(io.refuse(Ghost(want), Ghost(data@), Ghost(Reason::Version), Error::VersionMismatch));
    }

    // 5.5.3. Check signatures. The new snapshot metadata file MUST have been signed by a threshold
    //   of keys specified in the trusted root metadata file.
    if let Err(err) = root.signed.verify_role(&io.host, &snapshot) {
        return Err(io.refuse(Ghost(want), Ghost(data@), Ghost(unverified(err, Body::Snapshot(snapshot@.signed))), Error::VerifyMetadata));
    }

    // 4.4 Check that snapshot.meta contains at least targets.json
    if !snapshot.signed.meta.contains_key(&to_owned("targets.json")) {
        return Err(io.refuse(Ghost(want), Ghost(data@), Ghost(Reason::NoEntry), Error::SnapshotTargetsMetaMissing));
    }

    snapshot_not_older(io, root, &snapshot, Ghost(data@))?;

    // 5.5.6. Check for a freeze attack. The expiration timestamp in the new snapshot
    // metadata file MUST be higher than the fixed update start time. If so, the new snapshot
    // metadata file becomes the trusted snapshot metadata file.
    if expiration_enforcement.is_safe() {
        if let Err(err) = check_expired(update_start, &snapshot.signed) {
            return Err(io.refuse(Ghost(want), Ghost(data@), Ghost(Reason::Expired), err));
        }
    }
    proof { step_is(io.c(), io.s(), Label::NewSnapshot(f)); }
    io.record(Ghost(Label::NewSnapshot(f)));
    proof { step_is(io.c(), io.s(), Label::KeepSnapshot); }

    // Now that everything seems okay, write the snapshot file to the datastore.
    io.create_snapshot(&snapshot)?;

    Ok((snapshot, data))
}

/// [port, T3] the rollback check of `load_snapshot`.
/// A role is listed in the old snapshot, but not in the new one.
spec fn lost_entry(o: Listing, n: Listing) -> bool { exists|k: Name| #[trigger] o.meta.contains_key(k) && !n.meta.contains_key(k) }

/// A role has an older version in the new snapshot.
spec fn older_entry(o: Listing, n: Listing) -> bool {
    exists|k: Name| #[trigger] o.meta.contains_key(k) && n.meta.contains_key(k) && n.meta[k].version < o.meta[k].version
}

/// Why a snapshot is refused when `check_not_older` gives this error.
spec fn rolled_back(err: Error) -> Reason {
    match err { Error::OlderMetadata => Reason::Older, Error::SnapshotTargetsMetaMissing => Reason::NoEntry, Error::SnapshotRoleMissing => Reason::LostEntry, _ => Reason::OlderEntry }
}

// [port, T1] [port, T4] [port, T7]
fn check_not_older(old_snapshot: &Signed<schema::Snapshot>, snapshot: &Signed<schema::Snapshot>) -> (r: Result<()>)
    requires snapshot@.signed.meta.contains_key(targets_json()),
    ensures r is Ok <==> old_snapshot@.signed.meta.contains_key(targets_json()) && old_snapshot@.signed.version <= snapshot@.signed.version
        && no_older(old_snapshot@.signed, snapshot@.signed),
        r matches Err(err) ==> ({
            let (o, n) = (old_snapshot@.signed, snapshot@.signed);
            match err {
                Error::OlderMetadata => n.version < o.version,
                Error::SnapshotTargetsMetaMissing => !o.meta.contains_key(targets_json()),
                Error::SnapshotRoleMissing => lost_entry(o, n),
                Error::SnapshotRoleRollback => older_entry(o, n),
                _ => false,
            }
        }),
{
    let ghost (o, n) = (old_snapshot@.signed, snapshot@.signed);
    // 5.5.5. The version number of the trusted snapshot metadata file, if any, MUST be less
    //   than or equal to the version number of the new snapshot metadata file.
    if old_snapshot.signed.version.get() > snapshot.signed.version.get() { return Err(Error::OlderMetadata); }

    //   The version number of the targets metadata file, and all delegated targets
    //   metadata files (if any), in the trusted snapshot metadata file, if any, MUST be
    //   less than or equal to its version number in the new snapshot metadata file.
    //   Furthermore, any targets metadata filename that was listed in the trusted snapshot
    //   metadata file, if any, MUST continue to be listed in the new snapshot metadata file.

    // Ensure that the trusted snapshot has at least targets.json
    if !old_snapshot.signed.meta.contains_key(&to_owned("targets.json")) { return Err(Error::SnapshotTargetsMetaMissing); }
    let mut i = 0;
    while i < old_snapshot.signed.meta.len()
        invariant
            0 <= i <= old_snapshot.signed.meta.size(), o == old_snapshot@.signed, n == snapshot@.signed,
            forall|j: int| 0 <= j < i ==> n.meta.contains_key((#[trigger] old_snapshot.signed.meta.at(j)).0@)
                && o.meta[old_snapshot.signed.meta.at(j).0@].version <= n.meta[old_snapshot.signed.meta.at(j).0@].version,
        decreases old_snapshot.signed.meta.size() - i,
    {
        let (name, meta) = old_snapshot.signed.meta.entry(i);
        match snapshot.signed.meta.get(name) {
            None => { proof { let k: Name = name@; assert(o.meta.contains_key(k) && !n.meta.contains_key(k)); assert(lost_entry(o, n)); } return Err(Error::SnapshotRoleMissing); }
            Some(new_meta) => if meta.version.get() > new_meta.version.get() {
                proof { let k: Name = name@; assert(o.meta.contains_key(k) && n.meta.contains_key(k) && n.meta[k].version < o.meta[k].version); assert(older_entry(o, n)); }
                return Err(Error::SnapshotRoleRollback);
            }
        }
        i += 1;
    }
    proof {
        old_snapshot.signed.meta.covered();
        assert forall|k: Name| #[trigger] o.meta.contains_key(k) implies n.meta.contains_key(k) && o.meta[k].version <= n.meta[k].version by {
            let j = choose|j: int| 0 <= j < old_snapshot.signed.meta.size() && (#[trigger] old_snapshot.signed.meta.at(j)).0@ == k;
        }
    }
    // [port, T3] upstream compares the versions of targets.json once more
    Ok(())
}

} // verus!
