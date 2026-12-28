//! Port of tough/src/schema/de.rs and of `Key::key_id` (key.rs): the key IDs that a file gives to its keys.
//!
//! [port, T2] the JSON is the host's, and it gives the keys of a list as a map. [port, T3] upstream checks an entry before it goes into the map; here all
//! are checked when the map is there, and the file is refused in the same way.
use vstd::prelude::*;
use crate::protocol::Tuf::{Env, KeyId, key_id as id_of, own_ids, root_of, targets_of};
use super::{Key, Root, Signed, Targets};
use super::super::host::{as_doc, bare, Host};
use super::super::map::{VecMap, same_bytes};

verus! {

impl Key {
    /// Calculate the key ID for this key.
    // [port, T2]
    pub fn key_id<H: Host>(&self, host: &H) -> (r: Vec<u8>)
        ensures r@ == id_of(host.env(), self@),
    {
        let mut d = host.digest_new();
        host.digest_update(&mut d, &self.text);
        proof { assert(Seq::<u8>::empty() + self.text@ =~= self.text@); }
        host.digest_finish(&d)
    }
}

/// Validates the key ID for each key and fails if any don't match.
// [port, T2] [port, T3] [port, T7]
pub fn deserialize_keys<H: Host>(host: &H, keys: &VecMap<Vec<u8>, Key>) -> (r: bool)
    ensures r == own_ids(host.env(), keys@),
{
    let n = keys.len();
    let mut i = 0;
    while i < n
        invariant 0 <= i <= n, n == keys.size(), forall|j: int| 0 <= j < i ==> (#[trigger] keys.at(j)).0@ == id_of(host.env(), keys.at(j).1@),
        decreases n - i,
    {
        let (keyid, key) = keys.entry(i);
        let calculated = key.key_id(host);
        if !same_bytes(keyid, &calculated) { return false; }
        i += 1;
    }
    proof {
        keys.covered();
        keys.found();
        assert forall|id: KeyId| #[trigger] keys@.contains_key(id) implies id == id_of(host.env(), keys@[id]) by {
            let j = choose|j: int| 0 <= j < keys.size() && (#[trigger] keys.at(j)).0@ == id;
            assert(keys@[id] == keys.at(j).1@);
        }
    }
    true
}

/// `serde_json::from_slice` for a root: one whose key IDs are right.
// [port, T2] [port, T3]
pub fn root_from_slice<H: Host>(host: &H, bytes: &Vec<u8>) -> (r: Option<Signed<Root>>)
    ensures as_doc(r) == root_of(host.env(), bytes@),
{
    let r = match host.root_from(bytes) { Some(r) => r, None => return None };
    if deserialize_keys(host, &r.signed.keys) { Some(r) } else { None }
}

/// The same for a targets file, and the keys that it delegates to.
// [port, T2] [port, T3]
pub fn targets_from_slice<H: Host>(host: &H, bytes: &Vec<u8>) -> (r: Option<Signed<Targets>>)
    ensures as_doc(r) == targets_of(host.env(), bytes@), r matches Some(t) ==> bare(t.signed),
{
    let r = match host.targets_from(bytes) { Some(r) => r, None => return None };
    let right = match &r.signed.delegations { Some(d) => deserialize_keys(host, &d.keys), None => true };
    if right { Some(r) } else { None }
}

} // verus!
