//! Port of tough/src/datastore.rs: the files the client trusts between two loads.
//!
//! [port, T5] the locks are gone: the port's client is one sequential program (docs/ghost-log/tuf/port-audit.md).
//! [port, T3] `create` is one function per file, since each write is another action of the log.
use vstd::prelude::*;
use crate::protocol::Tuf::*;
use crate::protocol::Tuf::client::*;
use super::coupling::*;
use super::error::{Error, Result};
use super::given::*;
use super::host::*;
use super::schema::{self, Signed, TimestampRole};

verus! {

broadcast use io_facts;

/// The four files have four names.
pub proof fn names_differ()
    ensures
        root_json() != timestamp_json(), root_json() != snapshot_json(), root_json() != time_json(),
        timestamp_json() != snapshot_json(), timestamp_json() != time_json(), snapshot_json() != time_json(),
        !kept_file(targets_json()),
{
    reveal_strlit("root.json"); reveal_strlit("timestamp.json"); reveal_strlit("snapshot.json"); reveal_strlit("targets.json");
    reveal_strlit("latest_known_time.json");
    assert(root_json()[0] == 'r');
    assert(timestamp_json()[0] == 't' && timestamp_json()[1] == 'i');
    assert(snapshot_json()[0] == 's');
    assert(time_json()[0] == 'l');
    assert(targets_json()[0] == 't' && targets_json()[1] == 'a');
}

/// Writing or deleting one file changes one part of the trusted state.
pub proof fn one_file(e: Env, disk: Map<Name, Bytes>, file: Name, bytes: Bytes)
    ensures
        file == root_json() ==> stored(e, disk.insert(file, bytes)) == (Client { root: root_of(e, bytes), ..stored(e, disk) }),
        file == timestamp_json() ==> stored(e, disk.insert(file, bytes)) == (Client { timestamp: (e.timestamp_in)(bytes), ..stored(e, disk) })
            && stored(e, disk.remove(file)) == (Client { timestamp: None, ..stored(e, disk) }),
        file == snapshot_json() ==> stored(e, disk.insert(file, bytes)) == (Client { snapshot: (e.snapshot_in)(bytes), ..stored(e, disk) })
            && stored(e, disk.remove(file)) == (Client { snapshot: None, ..stored(e, disk) }),
        file == time_json() ==> stored(e, disk.insert(file, bytes)) == (Client { clock: (e.time_in)(bytes), ..stored(e, disk) }),
{
    names_differ();
}

impl<H: Host> Io<H> {
    /// Get contents of a file in the datastore.
    // [port, T2] [port, T4] [port, T5]
    pub fn bytes(&mut self, file: &str) -> (r: Result<Option<Vec<u8>>>)
        ensures
            self.same(*old(self)), self.idle(*old(self)), forall|held: Option<Msg>| #[trigger] self.at(held) == old(self).at(held),
            r matches Ok(Some(b)) ==> self.host.disk().contains_key(file@) && self.host.disk()[file@] == b@,
            r matches Ok(None) ==> !self.host.disk().contains_key(file@),
            r matches Err(e) ==> e is DatastoreOpen && self.env().fails.contains(Call::Read),
    {
        let r = match self.host.read(file) { Ok(r) => Ok(r), Err(_) => Err(Error::DatastoreOpen) };
        proof { assert(self.same(*old(self))); }
        r
    }

    /// Ensures that system time has not stepped backward since it was last sampled.
    // [port, T2] [port, T4] [port, T5]
    pub fn system_time(&mut self) -> (r: Result<schema::Timestamp>)
        requires old(self).at(None), waits_not(old(self).s()),
        ensures
            self.at(None), self.follows(*old(self)), gave(self.log()) == gave(old(self).log()),
            r matches Ok(t) ==> self.did(*old(self), Label::Clock(t as int)),
            r matches Err(e) ==> self.blames(*old(self), e) && !(e is ExpiredMetadata || of_saving(e) || e is InvalidTargetName || e is JoinUrl) && of_clock(e),
            // Nothing happened, or the clock was read once.
            self.acts() == old(self).acts() && self.s() == old(self).s() || self.acts() == old(self).acts().push((self.acts().last().0, old(self).s()))
                && (self.acts().last().0 is Clock || self.acts().last().0 is Unused) && self.s() == effect(old(self).s(), self.acts().last().0),
            forall|p: Part| !(p is Load) ==> #[trigger] self.went(*old(self), p),
    {
        proof { follows_self(*self); names_differ(); at_disk(*self, None); }
        let file = "latest_known_time.json";
        // Load the latest known system time, if it exists
        let poss_latest_known_time = match self.bytes(file)? { Some(b) => self.host.time_from(&b), None => None };

        // Get 'current' system time
        let sys_time = self.now();
        let ghost t = sys_time as int;

        if let Some(latest_known_time) = poss_latest_known_time {
            // Make sure the sampled system time did not go back in time
            if sys_time < latest_known_time {
                self.record(Ghost(Label::Unused(t, None)));
                proof { self.clocked(*old(self), Label::Unused(t, None)); }
                return Err(Error::SystemTimeSteppedBackward);
            }
        }
        // Store the latest known time
        let bytes = match self.host.time_to(sys_time) {
            Some(b) => b,
            None => { self.record(Ghost(Label::Unused(t, Some(Call::Serialize)))); proof { self.clocked(*old(self), Label::Unused(t, Some(Call::Serialize))); } return Err(Error::DatastoreSerialize) },
        };
        let ghost l = Label::Clock(t);
        proof { one_file(self.env(), self.host.disk(), file@, bytes@); }
        let ghost held = *self;
        match self.store(file, bytes, Ghost(l)) {
            Ok(_) => { proof { self.clocked(*old(self), l); } Ok(sys_time) }
            Err(_) => {
                proof {
                    if !(self.did(held, l) && self.at(None)) { self.note(Label::Unused(t, Some(Call::Write))); self.clocked(*old(self), Label::Unused(t, Some(Call::Write))); }
                    else { self.clocked(*old(self), l); }
                }
                Err(Error::DatastoreCreate)
            },
        }
    }

    /// Reading the clock belongs to every part but loading.
    proof fn clocked(&self, old: Io<H>, l: Label)
        requires self.follows(old), self.acts() == old.acts().push((l, old.s())), l is Clock || l is Unused,
        ensures forall|p: Part| !(p is Load) ==> #[trigger] self.went(old, p),
    {
        assert forall|p: Part| !(p is Load) implies #[trigger] self.went(old, p) by { step_went(old, *self, l, p); }
    }

    /// [fix F7]: upstream deletes root.json and then writes it, and a write that stops leaves a part of the file. Here the host replaces the whole file or leaves the old one.
    // [port, T3] [port, T4] [port, T5]
    pub fn create_root(&mut self, value: &Signed<schema::Root>) -> (r: Result<()>)
        requires
            old(self).at(None), waits_not(old(self).s()), guard(old(self).c(), old(self).s(), Label::KeepRoot),
            old(self).s().cycle->Some_0.chain.last().doc == value@, own_ids(old(self).env(), value@.signed.keys),
        ensures
            self.at(None), r is Ok ==> self.did(*old(self), Label::KeepRoot), r matches Err(e) ==> self.blames(*old(self), e) && of_store(e),
            self.did(*old(self), Label::KeepRoot) || self.same(*old(self)), self.went(*old(self), Part::Load),
    {
        proof { follows_self(*self); at_disk(*self, None); }
        let bytes = match self.host.root_to(value) { Some(b) => b, None => return Err(Error::DatastoreSerialize) };
        proof { one_file(self.env(), self.host.disk(), root_json(), bytes@); }
        let r = match self.store("root.json", bytes, Ghost(Label::KeepRoot)) { Ok(_) => Ok(()), Err(_) => Err(Error::DatastoreCreate) };
        proof { if self.did(*old(self), Label::KeepRoot) { did_went(*old(self), *self, Label::KeepRoot, Part::Load); } }
        r
    }

    // [port, T3] [port, T4] [port, T5]
    pub fn create_timestamp(&mut self, value: &Signed<TimestampRole>) -> (r: Result<()>)
        requires
            old(self).at(None), waits_not(old(self).s()), guard(old(self).c(), old(self).s(), Label::KeepTimestamp),
            old(self).s().cycle->Some_0.timestamp->Some_0.doc == value@,
        ensures
            self.at(None), r is Ok ==> self.did(*old(self), Label::KeepTimestamp), r matches Err(e) ==> self.blames(*old(self), e) && of_store(e),
            self.did(*old(self), Label::KeepTimestamp) || self.same(*old(self)), self.went(*old(self), Part::Load),
    {
        proof { follows_self(*self); at_disk(*self, None); }
        let bytes = match self.host.timestamp_to(value) { Some(b) => b, None => return Err(Error::DatastoreSerialize) };
        proof { one_file(self.env(), self.host.disk(), timestamp_json(), bytes@); }
        let r = match self.store("timestamp.json", bytes, Ghost(Label::KeepTimestamp)) { Ok(_) => Ok(()), Err(_) => Err(Error::DatastoreCreate) };
        proof { if self.did(*old(self), Label::KeepTimestamp) { did_went(*old(self), *self, Label::KeepTimestamp, Part::Load); } }
        r
    }

    // [port, T3] [port, T4] [port, T5]
    pub fn create_snapshot(&mut self, value: &Signed<schema::Snapshot>) -> (r: Result<()>)
        requires
            old(self).at(None), waits_not(old(self).s()), guard(old(self).c(), old(self).s(), Label::KeepSnapshot),
            old(self).s().cycle->Some_0.snapshot->Some_0.doc == value@,
        ensures
            self.at(None), r is Ok ==> self.did(*old(self), Label::KeepSnapshot), r matches Err(e) ==> self.blames(*old(self), e) && of_store(e),
            self.did(*old(self), Label::KeepSnapshot) || self.same(*old(self)), self.went(*old(self), Part::Load),
    {
        proof { follows_self(*self); at_disk(*self, None); }
        let bytes = match self.host.snapshot_to(value) { Some(b) => b, None => return Err(Error::DatastoreSerialize) };
        proof { one_file(self.env(), self.host.disk(), snapshot_json(), bytes@); }
        let r = match self.store("snapshot.json", bytes, Ghost(Label::KeepSnapshot)) { Ok(_) => Ok(()), Err(_) => Err(Error::DatastoreCreate) };
        proof { if self.did(*old(self), Label::KeepSnapshot) { did_went(*old(self), *self, Label::KeepSnapshot, Part::Load); } }
        r
    }

    /// The other files of the datastore are written and never read.
    // [port, T3] [port, T4] [port, T5]
    pub fn create_targets(&mut self, file: &str, value: &Signed<schema::Targets>) -> (r: Result<()>)
        requires old(self).at(None), waits_not(old(self).s()), !kept_file(file@), accepted_file(old(self).env(), old(self).s(), file@, value@), delegated_ids(old(self).env(), value@.signed),
        ensures self.at(None), self.went(*old(self), Part::Load), self.s() == old(self).s(), self.acts() == old(self).acts(), r matches Err(e) ==> self.blames(*old(self), e) && of_store(e),
    {
        proof { follows_self(*self); }
        let bytes = match self.host.targets_to(value) { Some(b) => b, None => return Err(Error::DatastoreSerialize) };
        match self.store_other(file, bytes) { Ok(_) => Ok(()), Err(_) => Err(Error::DatastoreCreate) }
    }

    /// Deletes timestamp.json from the datastore.
    // [port, T3] [port, T4] [port, T5]
    pub fn remove_timestamp(&mut self) -> (r: Result<()>)
        requires old(self).at(None), guard(old(self).c(), old(self).s(), Label::DropTimestamp),
        ensures
            self.at(None), r is Ok ==> self.did(*old(self), Label::DropTimestamp),
            r matches Err(e) ==> e is DatastoreRemove && self.env().fails.contains(Call::Delete),
            self.did(*old(self), Label::DropTimestamp) || self.same(*old(self)), self.went(*old(self), Part::Load),
    {
        proof { at_disk(*self, None); one_file(self.env(), self.host.disk(), timestamp_json(), seq![]); }
        let r = match self.unstore("timestamp.json", Ghost(Label::DropTimestamp)) { Ok(_) => Ok(()), Err(_) => Err(Error::DatastoreRemove) };
        proof { if self.did(*old(self), Label::DropTimestamp) { did_went(*old(self), *self, Label::DropTimestamp, Part::Load); } }
        r
    }

    /// Deletes snapshot.json from the datastore.
    // [port, T3] [port, T4] [port, T5]
    pub fn remove_snapshot(&mut self) -> (r: Result<()>)
        requires old(self).at(None), guard(old(self).c(), old(self).s(), Label::DropSnapshot),
        ensures
            self.at(None), r is Ok ==> self.did(*old(self), Label::DropSnapshot),
            r matches Err(e) ==> e is DatastoreRemove && self.env().fails.contains(Call::Delete),
            self.did(*old(self), Label::DropSnapshot) || self.same(*old(self)), self.went(*old(self), Part::Load),
    {
        proof { at_disk(*self, None); one_file(self.env(), self.host.disk(), snapshot_json(), seq![]); }
        let r = match self.unstore("snapshot.json", Ghost(Label::DropSnapshot)) { Ok(_) => Ok(()), Err(_) => Err(Error::DatastoreRemove) };
        proof { if self.did(*old(self), Label::DropSnapshot) { did_went(*old(self), *self, Label::DropSnapshot, Part::Load); } }
        r
    }
}

} // verus!
