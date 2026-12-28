"""The wrong versions of the case that Verus must reject, and the other fixes it must accept.

A case is (label, edits, how). An edit is (path under src/, old text, new text); the old text occurs once. `how`:
  None     verify the module of the edited file only
  "whole"  verify the whole case: the change breaks its users
  "in M"   verify module M only
  "ok"     the change must verify, with everything else
  "E0027"  the compiler must refuse the change with this error and no other (also E0004)
  "host"   host_lint.py must refuse the change
  "source" source_lint.py must refuse the change: Verus is told to skip a part of it
  "interface" interface_lint.py must refuse the change: a program can call something that no contract is stated of
What Verus must report for each is in expected.json."""
import wrong_ports

P = "ports/tuf/"
SPEC = "protocol/Tuf/client.rs"
MODEL = "protocol/Tuf/mod.rs"
DE = P + "schema/de.rs"
CHECKED = "    if deserialize_keys(host, &r.signed.keys) { Some(r) } else { None }\n"
SAFETY = "in protocol::Tuf::safety"
FALSE = "        proof { assert(false); }\n"


def refuse(call, body, at="    "):
    """The check of a file's signatures."""
    return f"""{at}if let Err(err) = {call} {{
{at}    return Err(io.refuse(Ghost(want), Ghost(data@), Ghost(unverified(err, {body})), Error::VerifyMetadata));
{at}}}
"""


def old_role(role, meta):
    return f"""    if {role}.signed.version.get() != {meta}.version.get() {{
        return Err(io.refuse(Ghost(want), Ghost(data@), Ghost(Reason::Version), Error::VersionMismatch));
    }}
"""


ROOT_BY = """    if let Err(e) = %s.signed.verify_role(&io.host, &new_root) {
        return Err(io.refuse(Ghost(Want::Root), Ghost(data@), Ghost(unverified(e, Body::Root(new_root@.signed))), Error::VerifyMetadata));
    }
"""
STORED = """    let stored = match io.bytes("root.json")? {
        Some(b) => match root_from_slice(&io.host, &b) { Some(r) => Some((r, b)), None => None },
        None => None,
    };
"""
KEYS = """    let (original_timestamp_keys, original_snapshot_keys) = match &stored {
        Some((r, _)) => (cloned(r.signed.keys(RoleType::Timestamp)), cloned(r.signed.keys(RoleType::Snapshot))),
        None => (cloned(shipped.signed.keys(RoleType::Timestamp)), cloned(shipped.signed.keys(RoleType::Snapshot))),
    };
"""
RESERVED = """    if is_reserved(encoded.as_str()) {
        proof { reserved_is(io.c(), io.s(), delegation@, at); }
        io.record(Ghost(Label::Reserved(delegation@, at)));
        return Err(Error::ReservedRoleName);
    }
"""
SECOND = """        if loaded_roles.contains(&name) {
            i += 1;
            continue;
        }
        let ghost l1"""
NONE = "                        if permissive { i += 1; continue; }\n                        *terminated = true;\n                        break;\n"
SHIPPED = """    if let Err(e) = shipped.signed.verify_role(&io.host, &shipped) {
        proof { step_is(io.c(), io.s(), Label::NoRoot(Some(root_bytes@), unverified(e, Body::Root(shipped@.signed)))); }
        io.record(Ghost(Label::NoRoot(Some(root_bytes@), unverified(e, Body::Root(shipped@.signed)))));
        return Err(Error::VerifyTrustedMetadata);
    }
"""
STORED_ROOT = "    io.create_root(root)?;\n\n    // 5.3.10."
ROTATED = """    if differ(original_timestamp_keys, &root.signed.keys(RoleType::Timestamp))
        || differ(original_snapshot_keys, &root.signed.keys(RoleType::Snapshot))
    {"""
SET_BACK = """            if sys_time < latest_known_time {
                self.record(Ghost(Label::Unused(t, None)));
                proof { self.clocked(*old(self), Label::Unused(t, None)); }
                return Err(Error::SystemTimeSteppedBackward);
            }
"""
FORGOTTEN = "                    if !(self.did(held, l) && self.at(None)) { self.note(Label::Unused(t, Some(Call::Write))); self.clocked(*old(self), Label::Unused(t, Some(Call::Write))); }\n                    else { self.clocked(*old(self), l); }\n"
TERMINATING = "                if role.terminating && !permissive {\n"
UNLISTED = "                        if permissive { i += 1; continue; }\n                        *terminated = true;\n                        break;\n"
UPDATED = "            let (ver, data) = &self.updated_root_bytes[i];\n"
AGAIN = """            let (ver, _) = &self.updated_root_bytes[i];
            let url = match io.host.url_join(&self.metadata_base_url, concat(to_decimal(*ver).as_str(), ".root.json").as_str()) { Some(u) => u, None => return Err(Error::JoinUrl) };
            let stream = fetch_max_size(io, &url, self.limits.max_root_size, Ghost(Want::Root))?;
            let data = &stream.into_vec(io, Ghost(Want::Root))?;
"""
COPY = "        let r = self.host.write_file(path, bytes, Ghost(at), Tracked(self.journal.log.borrow()));\n"
PUT = "        let r = self.host.persist(temp, path, Ghost(way), Tracked(self.journal.log.borrow()));\n"
RUN = "    theorem_exec_run::<P, Wire>(Wire, cfg, runs)\n"
IN_PARTS = "        if r.is_none() { deliver(io, Ghost(self.name@), Ghost(self.info@), Ghost(self.stream.stream@)); }\n"
WHOLE = "        deliver(io, Ghost(self.name@), Ghost(self.info@), Ghost(v@));\n"
GIVEN = "    io.answer(Ghost(l), Ghost(Msg::Target(name, bytes)));\n"
FOUND = "            Ok(Some(TargetStream { stream, name: Ghost(name@), info: Ghost(target@) }))\n"
METADATA = "            if let Err(err) = done { misplaced_in::<H>(e, y, y1, err, *metadata_outdir, x.roots); }\n        }\n        done?;\n        let ghost b"
PUBLISHED = "in ports::tuf::published"
CONTRACTS = "in ports::tuf::contracts"
MADE = """        proof { assert(self.copying(*io, *old(io), x)); }
        self.metadata_and_roots(io, metadata_outdir, cache_root_chain, Ghost(*old(io)), Ghost(x))
"""
STAMP = """    let url = match io.host.url_join(metadata_base_url, "timestamp.json") { Some(u) => u, None => { proof { blames_join(*old(io), *io, want); } return Err(Error::JoinUrl); } };
"""
NOT_LISTED = """                loaded_roles.insert(delegated_role.name.clone());
                proof {
                    waiting_more(m, by, acc, io.s().cycle->Some_0.accepted, listed);
                    sorted_none(m0, files, l0, l, m, ks0, by, acc, io.s().cycle->Some_0.accepted, delegated_role.name@);
                }
"""

CASES = [
    # ---- what crosses is what the log records (guide section 11) ----
    ("a target is given to the caller in parts with no record", [(P + "repository.rs", IN_PARTS, "")], None),
    ("a whole target is given to the caller with no record", [(P + "repository.rs", WHOLE, "")], None),
    ("an action is recorded without its guard", [
        (P + "coupling.rs", "    pub proof fn note(tracked &mut self, l: Label)\n        requires\n            old(self).at(input(l)), guard(old(self).c(), old(self).s(), l), outputs",
         "    pub proof fn note(tracked &mut self, l: Label)\n        requires\n            old(self).at(input(l)), outputs")], None),
    ("one target is recorded twice", [(P + "repository.rs", GIVEN, GIVEN + GIVEN)], None),
    ("the log says that an answer was given, and nothing crossed", [(P + "coupling.rs", "            self.journal.output.borrow_mut().cross(seq![m]);\n", "")], None),
    ("a saved file is recorded with other bytes", [
        (P + "coupling.rs", "cross(seq![Msg::Saved(name, dir, file, bytes)]);", "cross(seq![Msg::Saved(name, dir, file, seq![])]);")], None),
    ("a saved file is recorded in another directory", [
        (P + "coupling.rs", "cross(seq![Msg::Saved(name, dir, file, bytes)]);", "cross(seq![Msg::Saved(name, path@, file, bytes)]);")], None),
    ("a file arrives and the record does not say so", [
        (P + "coupling.rs", "            None => { self.receive(Ghost(Msg::Data(stream@))); }\n", "            None => {}\n")], None),
    ("a download breaks off and the record does not say so", [
        (P + "coupling.rs", "            Some(Err(k)) => { self.receive(Ghost(Msg::Failed(true, trouble(*k)))); }\n", "            Some(Err(_)) => {}\n")], None),
    ("a request fails and the record gives another reason", [
        (P + "coupling.rs", "                let ghost m = Msg::Failed(false, trouble(k));\n", "                let ghost m = Msg::Failed(false, Trouble::NotFound);\n")], None),
    ("a download is given up and the record does not say so", [
        (P + "coupling.rs", "        self.receive(Ghost(Msg::Part(stream@)));\n", "")], None),
    ("a refused file is given up with no record", [
        (P + "io.rs", "return Some(Err(io.refuse(Ghost(want), Ghost(self.stream@), Ghost(Reason::Hash), Error::HashMismatch)));", "return Some(Err(Error::HashMismatch));")], None),
    ("a good file is refused, and the record says that it was bad", [
        (P + "load.rs", "    proof { one_name(timestamp@.signed.meta); }\n",
         "    proof { one_name(timestamp@.signed.meta); }\n"
         "    if timestamp.signed.version.get() > 1000 { return Err(io.refuse(Ghost(want), Ghost(data@), Ghost(Reason::Older), Error::OlderMetadata)); }\n")], None),
    ("a write that failed half way is taken back though the file has changed", [
        (P + "coupling.rs", "        if done || self.host.disk() != disk0 {\n", "        if done {\n")], None),
    ("a trusted file is written before the log says that it may be", [
        (P + "coupling.rs", """        proof { grant(self.journal.log.borrow_mut(), l); }
        let r = self.host.replace(file, bytes, Tracked(self.journal.log.borrow()));
""", """        let r = self.host.replace(file, bytes, Tracked(self.journal.log.borrow()));
        proof { grant(self.journal.log.borrow_mut(), l); }
""")], None),
    ("the log says that a trusted file was written before it is", [
        (P + "coupling.rs", """        proof { grant(self.journal.log.borrow_mut(), l); }
        let r = self.host.replace(file, bytes, Tracked(self.journal.log.borrow()));
""", """        proof { grant(self.journal.log.borrow_mut(), l); settle(self.journal.log.borrow_mut(), g0, l); }
        let r = self.host.replace(file, bytes, Tracked(self.journal.log.borrow()));
""")], None),
    ("the update of the root ends before the root is stored", [
        (P + "load.rs", STORED_ROOT, "    // 5.3.10."), (P + "load.rs", "    io.record(Ghost(Label::RootDone));\n", "    io.record(Ghost(Label::RootDone));\n    io.create_root(root)?;\n")], None),
    ("a client begins past what its datastore holds", [
        (P + "coupling.rs", "        let ghost s0 = stored(host.env(), host.disk());\n        let ghost c = ", "        let ghost s0 = Client { timestamp: None, snapshot: None, ..stored(host.env(), host.disk()) };\n        let ghost c = ")], None),
    # ---- no theorem holds for want of a run: assert(false) ----
    ("assert(false) at the end of the top theorem", [(P + "exec_bridge.rs", "    (session, dones, trace, Ghost(b))\n", "    proof { assert(false); }\n    (session, dones, trace, Ghost(b))\n")], None),
    ("assert(false) at the end of the theorem on runs", [
        (P + "exec_bridge.rs", RUN, "    let s = theorem_exec_run::<P, Wire>(Wire, cfg, runs);\n    assert(false);\n    s\n")], None),
    ("assert(false) at the end of the theorem on composed logs", [
        (P + "exec_bridge.rs", "    at_the_end(cfg, logs, s);\n}\n", "    at_the_end(cfg, logs, s);\n    assert(false);\n}\n")], None),
    ("assert(false) at the end of the claim, its clauses closed", [
        (P + "contracts.rs", "    let ghost before = host;\n",
         "    hide(super::exec_bridge::result); hide(super::client::names_dirs); hide(own_datastore); hide(super::coupling::tidy);\n"
         "    hide(super::host::on_disk); hide(says); hide(behavior); hide(safe); hide(accounted); hide(answered); hide(stays); hide(read_right);\n"
         "    hide(t1); hide(t2); hide(t3); hide(t4); hide(t5); hide(t6);\n    let ghost before = host;\n"),
        (P + "contracts.rs", "    let r = theorem_exec_tuf(host, ops);\n", "    let r = theorem_exec_tuf(host, ops);\n    proof { assert(false); }\n")], None),
    ("assert(false) at the end of a run", [(P + "client.rs", "    (session, dones, Ghost(trace))\n", "    proof { assert(false); }\n    (session, dones, Ghost(trace))\n")], None),
    ("assert(false) after a load", [(P + "repository.rs", "        Ok(Repository {\n", FALSE + "        Ok(Repository {\n")], None),
    ("assert(false) after a target is looked up", [
        (P + "repository.rs", FOUND, FALSE + FOUND)], None),
    ("assert(false) after a target is reported as not there", [
        (P + "repository.rs", "                assert(gave(io.log()) =~= before.push(Msg::Absent(name@)));\n", "                assert(false);\n")], None),
    ("assert(false) after a target is read in parts", [(P + "repository.rs", IN_PARTS, IN_PARTS.replace("); }\n", "); proof { assert(false); } }\n"))], None),
    ("assert(false) after a target is read whole", [(P + "repository.rs", WHOLE, WHOLE + FALSE)], None),
    ("assert(false) after a target is saved", [
        (P + "repository.rs", "assert(gave(io.log()) =~= gave(old(io).log()).push(Msg::Saved(name, way.out@, file, bytes)));", "assert(false);")], None),
    ("assert(false) after everything is cached", [
        (P + "cache.rs", "        proof { all_later(e, y, a, a, b, gave(io.log()), dir); }\n        done\n", "        proof { if done is Ok { assert(false); } }\n        done\n")], None),
    ("assert(false) after the metadata is cached", [(P + "cache.rs", METADATA, METADATA.replace("        let ghost b", FALSE + "        let ghost b"))], None),
    ("assert(false) after the root files are cached", [
        (P + "cache.rs", "            assert(y0.root().version == top);\n", "            assert(false);\n")], None),
    ("assert(false) after a name is taken", [
        (P + "target_name.rs", "        let resolved = clean_name(host, raw.as_str())?;\n", "        let resolved = clean_name(host, raw.as_str())?;\n" + FALSE)], None),
    ("the composition without the theorem on runs", [(P + "exec_bridge.rs", RUN, "    arbitrary()\n")], None),
    ("the composition without the theorem on composed logs", [(P + "exec_bridge.rs", "    theorem_compose::<P>(cfg, logs, s);\n    let w", "    let w")], None),
    ("the top theorem without the safety theorem", [(P + "exec_bridge.rs", "        theorem_safe(cfg_of(before, ops@), b);\n", "")], None),
    # ---- T1: the chain of roots ----
    ("a new root need not be signed by the root before it", [(P + "load.rs", ROOT_BY % "root", "")], None),
    ("a new root need not be signed by itself", [(P + "load.rs", ROOT_BY % "new_root", "")], None),
    ("a new root may skip a version", [(P + "load.rs", "    if new_root.signed.version.get() != next {\n", "    if new_root.signed.version.get() < next {\n")], None),
    ("the shipped root is not checked", [(P + "load.rs", SHIPPED, "")], None),
    ("one key may sign twice", [(P + "schema/verify.rs", "        if contains_id(&contained_keyids, &signature.keyid) {\n", "        if false {\n")], None),
    ("the new root is not stored", [(P + "load.rs", "        let kept = io.create_root(&root);\n", "        let kept: Result<()> = Ok(());\n")], None),
    ("the first root of the cycle is not stored", [(P + "load.rs", STORED_ROOT, "    // 5.3.10.")], None),
    # ---- T2: no version goes back ----
    ("an older timestamp is accepted", [(P + "load.rs", "if old_timestamp.signed.version.get() > timestamp.signed.version.get() {", "if false {")], None),
    ("a timestamp may list an older snapshot", [(P + "load.rs", "if old_snapshot_meta.version.get() > snapshot_meta.version.get() {", "if false {")], None),
    ("an older snapshot is accepted", [
        (P + "load.rs", "    if old_snapshot.signed.version.get() > snapshot.signed.version.get() { return Err(Error::OlderMetadata); }\n", "")], None),
    ("a role's version may go back in the snapshot", [(P + "load.rs", "            Some(new_meta) => if meta.version.get() > new_meta.version.get() {", "            Some(new_meta) => if false {")], None),
    ("a role may leave the snapshot", [
        (P + "load.rs", "            None => { proof { let k: Name = name@; assert(o.meta.contains_key(k) && !n.meta.contains_key(k)); assert(lost_entry(o, n)); } return Err(Error::SnapshotRoleMissing); }\n", "            None => {}\n")], None),
    ("the rollback check is left out when the old file cannot be read", [
        (P + "load.rs", "        Err(err) => { return Err(io.refuse(Ghost(want), Ghost(data), Ghost(Reason::Host(Call::Read)), err)); }\n    };\n    let old_timestamp", "        Err(_) => None,\n    };\n    let old_timestamp")], None),
    ("the old files are deleted though no key was rotated", [(P + "load.rs", ROTATED, "    {")], None),
    ("the old files stay after a rotation", [(P + "load.rs", ROTATED, "    if false {")], None),
    ("a rotation of the snapshot's keys is not seen", [
        (P + "load.rs", "\n        || differ(original_snapshot_keys, &root.signed.keys(RoleType::Snapshot))\n", "\n")], None),
    ("the timestamp is not stored", [(P + "load.rs", "    io.create_timestamp(&timestamp)?;\n", "")], None),
    ("the snapshot is not stored", [(P + "load.rs", "    io.create_snapshot(&snapshot)?;\n", "")], None),
    ("the clock may go back", [(P + "datastore.rs", SET_BACK, "")], None),
    ("the clock is read and the record does not say so", [(P + "coupling.rs", "        self.receive(Ghost(Msg::Now(r as int)));\n", "")], None),
    ("the port makes up the time", [(P + "coupling.rs", "        let r = self.host.now();\n", "        let r: Timestamp = 0;\n")], None),
    ("a good reading of the clock is refused, and the record says that it was early", [
        (P + "datastore.rs", "            if sys_time < latest_known_time {\n", "            if sys_time <= latest_known_time {\n")], None),
    ("a reading that could not be stored is forgotten", [
        (P + "datastore.rs", FORGOTTEN, "                    if self.did(held, l) && self.at(None) { self.clocked(*old(self), l); }\n")], None),
    ("a load uses the stored time and does not ask the clock", [
        (P + "repository.rs", "        let update_start = io.system_time();\n", "        let update_start = match io.bytes(\"latest_known_time.json\") { Ok(Some(b)) => match io.host.time_from(&b) { Some(t) => Ok(t), None => io.system_time() }, _ => io.system_time() };\n")], None),
    ("the timestamp is stored under the snapshot's name", [(P + "datastore.rs", "self.store(\"timestamp.json\", bytes, Ghost(Label::KeepTimestamp))", "self.store(\"snapshot.json\", bytes, Ghost(Label::KeepTimestamp))")], None),
    # ---- T3: nothing expired ----
    ("an expired root is accepted", [
        (P + "load.rs", "    if expiration_enforcement.is_safe() {\n        if let Err(e) = check_expired(update_start, &root.signed) {", "    if false {\n        if let Err(e) = check_expired(update_start, &root.signed) {")], None),
    ("an expired timestamp is accepted", [
        (P + "load.rs", "    if expiration_enforcement.is_safe() {\n        if let Err(err) = check_expired(update_start, &timestamp.signed) {", "    if false {\n        if let Err(err) = check_expired(update_start, &timestamp.signed) {")], None),
    ("an expired snapshot is accepted", [
        (P + "load.rs", "    if expiration_enforcement.is_safe() {\n        if let Err(err) = check_expired(update_start, &snapshot.signed) {", "    if false {\n        if let Err(err) = check_expired(update_start, &snapshot.signed) {")], None),
    ("an expired targets file is accepted", [
        (P + "delegations.rs", "    if expiration_enforcement.is_safe() {\n        if let Err(err) = check_expired(update_start, &targets.signed) {", "    if false {\n        if let Err(err) = check_expired(update_start, &targets.signed) {")], None),
    ("an expired delegated role is accepted", [
        (P + "delegations.rs", "    if expiration_enforcement.is_safe() {\n        if let Err(err) = check_expired(update_start, &role.signed) {", "    if false {\n        if let Err(err) = check_expired(update_start, &role.signed) {")], None),
    ("a target is read after the metadata has expired", [(P + "repository.rs", "            if now >= self.earliest_expiration {\n", "            if false {\n")], None),
    ("a target is read by the stored time, and the clock is not asked", [
        (P + "repository.rs", "            let now = io.system_time();\n            proof { self.inv_kept(io.env(), s0, io.s()); if io.acts() != a { turn_on(a, a, io.acts().last(), 0, 0); } }\n            let now = now?;\n",
         "            let now = match io.bytes(\"latest_known_time.json\")? { Some(b) => match io.host.time_from(&b) { Some(t) => t, None => io.system_time()? }, None => io.system_time()? };\n            proof { self.inv_kept(io.env(), s0, io.s()); }\n")], None),
    ("a target is read at the moment the metadata expires", [(P + "repository.rs", "if now >= self.earliest_expiration {", "if now > self.earliest_expiration {")], None),
    ("F3: upstream's comparison", [(P + "load.rs", "    if update_start < role.expires() { Ok(()) }", "    if update_start <= role.expires() { Ok(()) }")], None),
    ("F3: another fix, the comparison turned around", [
        (P + "load.rs", "    if update_start < role.expires() { Ok(()) } else { Err(Error::ExpiredMetadata) }", "    if role.expires() <= update_start { return Err(Error::ExpiredMetadata); }\n    Ok(())")], "ok"),
    # ---- T4: the files agree ----
    ("the snapshot has another version than the timestamp says", [(P + "load.rs", old_role("snapshot", "snapshot_meta"), "")], None),
    ("the targets file has another version than the snapshot says", [(P + "delegations.rs", old_role("targets", "targets_meta"), "")], None),
    ("a delegated role has another version than the snapshot says", [(P + "delegations.rs", old_role("role", "role_meta"), "")], None),
    ("a listed hash is not used", [
        (P + "load.rs", "    if let Some(hashes) = &meta.hashes { fetch_sha256(io, url, size, &hashes.sha256, Ghost(want)) } else { fetch_max_size(io, url, size, Ghost(want)) }\n", "    fetch_max_size(io, url, size, Ghost(want))\n")], None),
    ("a listed length is not used", [(P + "load.rs", "    let size = match meta.length { Some(n) => n, None => max_size };\n    if let", "    let size = max_size;\n    if let")], None),
    ("a hash is computed and not compared", [(P + "io.rs", "                    if !same_bytes(&result, &d.hash) {\n", "                    if false {\n")], None),
    ("a part of a download is left out of the hash", [
        (P + "io.rs", "                if let Some(d) = &mut self.digest { io.host.digest_update(&mut d.digest, &bytes); }\n",
         "                if bytes.len() > 1 { if let Some(d) = &mut self.digest { io.host.digest_update(&mut d.digest, &bytes); } }\n")], None),
    ("a download may be longer than its limit", [(P + "io.rs", "                if self.size > self.max_size { return Some(Err(self.too_long(io, Ghost(want)))); }\n", "")], None),
    ("a timestamp may list more than the snapshot", [(P + "load.rs", "    if timestamp.signed.meta.len() != 1 {\n", "    if timestamp.signed.meta.len() == 0 {\n")], None),
    ("a timestamp's signatures are not checked", [(P + "load.rs", refuse("root.signed.verify_role(&io.host, &timestamp)", "Body::Timestamp(timestamp@.signed)"), "")], None),
    ("a snapshot's signatures are not checked", [(P + "load.rs", refuse("root.signed.verify_role(&io.host, &snapshot)", "Body::Snapshot(snapshot@.signed)"), "")], None),
    ("the targets file's signatures are not checked", [(P + "delegations.rs", refuse("root.signed.verify_role(&io.host, &targets)", "Body::Targets(targets@.signed)"), "")], None),
    # ---- T5: the first matching role, in pre-order ----
    ("a delegated role's signatures are not checked", [
        (P + "delegations.rs", refuse("delegation.verify_role(&io.host, &role, &delegated_role.name, Ghost(at))", "Body::Targets(role@.signed)"), "")], None),
    ("the search goes on after a terminating role", [(P + "schema/mod.rs", TERMINATING, "                if false {\n")], None),
    ("a terminating role ends the search only at its own level", [
        (P + "schema/mod.rs", "                if !permissive && *terminated {\n", "                if false {\n")], None),
    ("a role answers for files outside its paths", [
        (P + "schema/mod.rs", "if !role.paths.matches_target_name(host, target_name) || visited.contains(&role.name) {", "if visited.contains(&role.name) {")], None),
    ("only the first pattern of a role counts", [(P + "schema/mod.rs", "for i in 0..paths.len()\n", "for i in 0..(if paths.len() > 1 { 1 } else { paths.len() })\n")], None),
    ("a role on its own delegation path is searched again", [
        (P + "schema/mod.rs", " || visited.contains(&role.name) {", " {")], None),
    ("a target is looked up as `validate` does", [
        (P + "repository.rs", "        if let Ok(target) = self.targets.signed.find_target(&io.host, name, false, Ghost(n)) {", "        if let Ok(target) = self.targets.signed.find_target(&io.host, name, true, Ghost(n)) {")], None),
    ("a target is fetched without its hash", [(P + "repository.rs", "        let r = fetch_sha256(io, &url, target.length, digest, Ghost(want));\n", "        let r = fetch_max_size(io, &url, target.length, Ghost(want));\n")], None),
    ("F2: upstream's return at a role that the snapshot does not list", [
        (P + "delegations.rs", NOT_LISTED,
         "                loaded_roles.insert(delegated_role.name.clone());\n                return Ok(());\n")], None),
    ("F2: with the roles after it loaded, the search goes past the missing one", [(P + "schema/mod.rs", UNLISTED, "                        i += 1;\n                        continue;\n")], None),
    ("F2: no repository when a delegated role is not listed, where TUF goes on", [
        (P + "delegations.rs", NOT_LISTED,
         "                return Err(Error::SnapshotRoleMissing);\n")], None),
    # ---- T6: only verified bytes are kept ----
    ("F1: the root files of the cache are fetched again", [(P + "cache.rs", UPDATED, AGAIN)], None),
    ("F1: another fix, the verified root files written oldest first", [
        (P + "cache.rs", "        let mut i = self.updated_root_bytes.len();\n        while i > 0\n", "        let mut i = 0;\n        while i < self.updated_root_bytes.len()\n"),
        (P + "cache.rs", "forall|v: nat| trusted_version + i < v <= top ==>", "forall|v: nat| trusted_version < v <= trusted_version + i ==>"),
        (P + "cache.rs", "            decreases i,\n        {\n            i -= 1;\n" + UPDATED, "            decreases self.updated_root_bytes@.len() - i,\n        {\n" + UPDATED),
        (P + "cache.rs", "            done?;\n        }\n        proof { assert(s.cycle->Some_0.chain[0].bytes", "            done?;\n            i += 1;\n        }\n        proof { assert(s.cycle->Some_0.chain[0].bytes")], "ok"),
    ("an older root for the cache need not sign the next one", [(P + "cache.rs", refuse("root.signed.verify_role(&io.host, newer_root)", "Body::Root(newer_root@.signed)", "        "), "")], None),
    ("an older root for the cache may have another version", [(P + "cache.rs", "        if root.signed.version.get() != ver {\n", "        if false {\n")], None),
    ("the cache writes one file under another's name", [
        (P + "cache.rs", "\"timestamp.json\", &self.timestamp_bytes,", "\"timestamp.json\", &self.snapshot_bytes,")], None),
    ("a target is saved after an error in its stream", [(P + "io.rs", "                Some(Err(e)) => { return Err(e); }\n                None => { return Ok(f); }\n", "                Some(Err(_)) => { return Ok(f); }\n                None => { return Ok(f); }\n")], None),
    ("a part of a saved target is not written", [
        (P + "io.rs", "                    let r = io.host.temp_write(&mut f, &bytes);\n                    proof { assert(io.same(io1)); }\n                    if let Err(_) = r { return Err(Error::FileWrite); }\n", "")], None),
    ("a target is saved under its unresolved name", [(P + "repository.rs", "            Prefix::None => Ok(concat(\"\", name.resolved())),\n", "            Prefix::None => Ok(concat(\"\", name.raw())),\n")], None),
    ("a target is saved under another target's digest", [
        (P + "repository.rs", "Ok(insert_digest(host.hex(&target.hashes.sha256).as_str(),", "Ok(insert_digest(host.hex(&Vec::new()).as_str(),")], None),
    ("a relative name comes out absolute", [(P + "target_name.rs", "    let final_name = if absolute { proposed } else { drop_slash(proposed.as_str()) };\n", "    let final_name = proposed;\n")], None),
    # ---- the words of the theorem and of the contracts: weaker ones are seen (published.rs, contracts.rs) ----
    ("the clock file is left out of what the datastore says", [
        (P + "host.rs", "bool { stored(e, disk) == (Client { now: None, cycle: None, ..s }) }", "bool { stored(e, disk) == (Client { now: None, cycle: None, clock: stored(e, disk).clock, ..s }) }")], PUBLISHED),
    ("a read may be answered with bytes that did not go out", [
        (P + "client.rs", "&& n == name_of(e, raw@) && bytes == v@\n", "&& n == name_of(e, raw@)\n")], PUBLISHED),
    ("a file that came in may be missing from the log", [
        (P + "coupling.rs", "        &&& self.journal.input@@ == plus(took(self.log()), held)\n", "        &&& self.journal.input@@.len() >= plus(took(self.log()), held).len()\n")], PUBLISHED),
    ("the theorem says nothing of the files that came in", [
        (P + "exec_bridge.rs", "    &&& inputs_in(b.last().acts) == session.io.journal.input@@\n", "")], CONTRACTS),
    ("the theorem does not say that what came in is what the host was heard to say", [
        (P + "exec_bridge.rs", "    &&& session.io.host.heard() == host.heard() + session.io.journal.input@@\n", "")], CONTRACTS),
    ("the contract of a load does not say what was done", [
        (P + "repository.rs", "            one_load(io.env(), old(io).acts(), io.acts(), loader.plan(), loader.root@),\n            match r", "            match r")], CONTRACTS),
    ("the contract of a load does not say when the clock was read", [
        (P + "given.rs", "    &&& n + 1 < b.len() ==> b[n + 1].0 is Clock || b[n + 1].0 is Unused\n    &&& n + 2 < b.len() ==> b[n + 1].0 is Clock && begins", "    &&& n + 2 < b.len() ==> begins")], PUBLISHED),
    ("the contract of a load does not say whose root it started from", [
        (P + "given.rs", "if kept { kept_as_new(e, x.1, root) } else { !newer_kept(e, x.1, root) && f.bytes == root },", "(newer_kept(e, x.1, root) ==> kept),")], PUBLISHED),
    ("a cycle may begin with the root of the application though the trusted one is newer", [
        (P + "given.rs", "{ !newer_kept(e, x.1, root) && f.bytes == root },", "{ f.bytes == root },")], PUBLISHED),
    ("a cycle may begin with a trusted root that is older than the application's", [
        (P + "given.rs", "if kept { kept_as_new(e, x.1, root) } else", "if kept { true } else")], PUBLISHED),
    ("the contract of a load does not say with which settings", [(P + "given.rs", "Label::Begin(f, kept, p) => p == plan && if", "Label::Begin(f, kept, p) => if")], PUBLISHED),
    ("the contract of a read does not say when the clock was read", [
        (P + "repository.rs", "                    && opens(old(io).acts(), io.acts(), old(io).s().cycle->Some_0, name@, st.info@)\n", "")], CONTRACTS),
    ("a target may be opened though nothing was asked for", [(P + "given.rs", " && (b[n + 1].0 matches Label::Ask(w, _) && w == Want::Target(name, i))\n", "\n")], PUBLISHED),
    ("the contract of a read says nothing of a target that is not there", [
        (P + "repository.rs", "                Ok(None) => !(lookup(io.env(), tree(self.targets), name@) is Hit) && misses(old(io).acts(), io.acts(), old(io).s().cycle->Some_0, name@)\n                    && gave(", "                Ok(None) => gave(")], CONTRACTS),
    ("the contract of a read says nothing of an error", [
        (P + "repository.rs", "                Err(e) => io.blames(*old(io), e) && of_lookup(old(io).s().cycle->Some_0, e) && (e is", "                Err(e) => of_lookup(old(io).s().cycle->Some_0, e) && (e is")], CONTRACTS),
    ("an expired file may be reported as a rollback", [
        (P + "given.rs", "        Error::OlderMetadata => l matches Label::Discard(_, _, why) && why is Older,\n", "        Error::OlderMetadata => l matches Label::Discard(_, _, why) && (why is Older || why is Expired),\n")], PUBLISHED),
    ("an error of the client's own machine may be made up", [
        (P + "given.rs", "    ||| (host_call(err) matches Some(call) && e.fails.contains(call)) && !waits(b)\n", "    ||| host_call(err) is Some && !waits(b)\n")], PUBLISHED),
    ("a copy may go to another directory", [(P + "given.rs", "        Msg::Copy(k, dir, _, _) => dir == x.metadata && (k is Root ==> x.roots),\n", "        Msg::Copy(k, dir, _, _) => (k is Root ==> x.roots),\n")], PUBLISHED),
    ("a cache may leave out the delegated roles", [(P + "given.rs", "    &&& y.tree matches Some(n) && forall|r: Name| #[trigger] hangs(n, r) ==> copied(e, y, a, b, Kind::Role(r), dir)\n", "    &&& y.tree is Some\n")], PUBLISHED),
    ("the contract of a save asks more of the caller", [
        (P + "repository.rs", "prepend: Prefix) -> (r: Result<()>)\n        requires H::named(*outdir), old(io).at(None),", "prepend: Prefix) -> (r: Result<()>)\n        requires H::named(*outdir), old(io).at(None), name@.raw.len() < 100,")], CONTRACTS),
    ("the host is asked for a clock that does not go back", [
        (P + "host.rs", "    fn now(&mut self) -> (r: Timestamp)\n        ensures ", "    fn now(&mut self) -> (r: Timestamp)\n        ensures (self.env().time_in)(old(self).disk()[time_json()]) matches Some(t) ==> t <= r, ")], CONTRACTS),
    ("the host need not count a request", [
        (P + "host.rs", "self.disk() == old(self).disk(), self.requests() == old(self).requests().push(url@),", "self.disk() == old(self).disk(),")], CONTRACTS),
    ("the client may ask the host for more than the log says", [
        (P + "coupling.rs", "        &&& self.host.requests() == self.journal.asked@ + asks_in(self.acts())\n", "")], PUBLISHED),
    ("the host need not count a file that it writes", [
        (P + "host.rs", "            self.written() == old(self).written().push((path@, match r { Ok(_) => Some(bytes@), Err(_) => None })), r is Err", "            r is Err")], CONTRACTS),
    ("the client may write more than the log says", [
        (P + "coupling.rs", "        &&& self.host.written() == self.journal.put@ + puts_in(self.acts())\n", "")], PUBLISHED),
    ("a copy is written twice, and nothing is said of the second time", [(P + "coupling.rs", COPY, COPY + COPY.replace("let r =", "let _ ="))], None),
    ("a file of more than a million bytes is not copied, and the cache says that it is there", [
        (P + "coupling.rs", COPY, COPY.replace("let r = ", "let r = if bytes.len() > 1_000_000 { Ok(()) } else { ").replace("));\n", ")) };\n"))], None),
    ("a target is not put in its place, and the save says that it is there", [
        (P + "coupling.rs", PUT, "        let r: core::result::Result<(), ()> = Ok(());\n")], None),
    ("a target is put in its place, and the save says that this failed", [
        (P + "coupling.rs", PUT, PUT + "        let r = match r { Ok(_) => match self.host.canonicalize(path) { Ok(_) => Ok(()), Err(_) => Err(()) }, Err(_) => Err(()) };\n")], None),
    ("a stream may be the answer to a request of an earlier load", [
        (P + "host.rs", "if w is Target { forall|i: int| n < i < a.len() ==> !((#[trigger] a[i]).0 is Restart) } else { n == a.len() - 1 }", "if w is Target { true } else { n == a.len() - 1 }")], PUBLISHED),
    ("the answer to an earlier request may be taken for a metadata file", [
        (P + "host.rs", "!((#[trigger] a[i]).0 is Restart) } else { n == a.len() - 1 }", "!((#[trigger] a[i]).0 is Restart) } else { true }")], CONTRACTS),
    ("a call may go on after a write that failed", [
        (P + "given.rs", "Label::Discard(..) | Label::Torn(..) | Label::Unused(..)", "Label::Discard(..) | Label::Unused(..)")], PUBLISHED),
    ("the files of a cache may be written in any order", [
        (P + "given.rs", "        Label::Copied(k, _, _, _) | Label::Torn(k, _, _) => if k is Root { 2 } else { 1 },\n", "        Label::Copied(..) | Label::Torn(..) => 0,\n")], PUBLISHED),
    ("a download may be dropped after any error", [(P + "given.rs", "    err is DirCreate || err is AbsolutePath ||", "    true || err is DirCreate || err is AbsolutePath ||")], PUBLISHED),
    ("an address may be bad though the client does not need it", [
        (P + "given.rs", "y.waiting is None && due(e, s, w) && e.fails.contains(Call::Join(address(e, y, w)))", "y.waiting is None && e.fails.contains(Call::Join(address(e, y, w)))")], PUBLISHED),
    ("a call may end while the client waits for a metadata file", [
        (P + "given.rs", "(host_call(err) matches Some(call) && e.fails.contains(call)) && !waits(b)\n", "(host_call(err) matches Some(call) && e.fails.contains(call))\n")], PUBLISHED),
    ("an unsafe path may be another file's", [
        (P + "given.rs", "&& H::joined(out, file, path) }\n", "&& exists|f: Name| #[trigger] H::joined(out, f, path) }\n")], CONTRACTS),
    ("a no of the host about two paths says nothing of them", [
        (P + "host.rs", "        ensures r == Self::inside(*path, *base);", "        ensures r ==> Self::inside(*path, *base);")], CONTRACTS),
    # ---- what the port asks of the host, and what it says when something is wrong ----
    ("a file name is joined to an address that has no slash at its end", [
        (P + "repository.rs", "    if host.url_ends_with_slash(url) { Ok(host.url_clone(url)) } else {\n        match host.url_push_slash(url) { Some(u) => Ok(u), None => Err(Error::ParseUrl) }\n    }\n", "    Ok(host.url_clone(url))\n"),
        (P + "repository.rs", "Ok(u) => u@ == url@ && H::slashed(u), Err(e)", "Ok(u) => u@ == url@, Err(e)")], None),
    ("a download goes on after the limit", [
        (P + "io.rs", "                if self.size > self.max_size { return Some(Err(self.too_long(io, Ghost(want)))); }\n",
         "                if self.size > self.max_size { let _ = io.next(&mut self.stream, Ghost(want)); return Some(Err(self.too_long(io, Ghost(want)))); }\n"),
        (P + "coupling.rs", "asked(y, want) && old(stream)@.len() <= limit(y, want),\n            H::under_way", "asked(y, want),\n            H::under_way")], "in ports::tuf::coupling"),
    ("a file may be taken after the limit", [
        (P + "host.rs", "        requires may_take(*log, want, Self::request_of(*old(stream)), old(stream)@), ", "        requires awaits(*log, want, Self::request_of(*old(stream))), ")], CONTRACTS),
    ("a target is written to a temporary file in another directory", [
        (P + "repository.rs", "io.host.temp_in(&real_filepath_dir, Ghost(real_outdir))", "io.host.temp_in(&real_outdir, Ghost(real_outdir))")], None),
    ("the directories for a target are made before its path is checked", [
        (P + "repository.rs", "        // Make sure the filepath we are writing to is in or below outdir.\n", "        if let Err(_) = io.host.create_dir_all(&filepath_dir, Ghost(outdir)) { return Err(Error::DirCreate); }\n")], None),
    ("the client may make directories anywhere", [
        (P + "host.rs", "        requires Self::named(base), *path == base || Self::inside(*path, base),\n", "")], CONTRACTS),
    ("the program may name one directory, and the client copy to another", [
        (P + "client.rs", "        Op::CacheMetadata(metadata, _) => H::named(metadata),\n", ""),
        (P + "client.rs", "        requires old(self).inv(), H::named(*metadata_outdir),\n        ensures\n            self.inv(), self.io.follows(old(self).io),\n            told(self.io.env(), Op::<H>::CacheMetadata(", "        requires old(self).inv(),\n        ensures\n            self.inv(), self.io.follows(old(self).io),\n            told(self.io.env(), Op::<H>::CacheMetadata(")], None),
    ("the place of a target may be another than that of its temporary file", [(P + "host.rs", " Self::named(way.out), Self::lies_in(temp, way.real),\n", " Self::named(way.out),\n")], CONTRACTS),
    ("a target is saved below a path that is no directory", [
        (P + "repository.rs", "        if !io.host.is_dir(&outdir) { proof { assert(H::leads_to(given, outdir) && H::no_dir(outdir)); } return Err(Error::SaveTargetOutdir); }\n", "")], None),
    ("copies are made in a directory that is not there", [
        (P + "cache.rs", "        if let Err(_) = io.host.create_dir_all(targets_outdir, Ghost(*targets_outdir)) { return Err(Error::CacheDirectoryCreate); }\n", "")], None),
    ("the earliest date is said to be the root's", [
        (P + "repository.rs", "{ at = timestamp.signed.expires; role = RoleType::Timestamp; }", "{ at = timestamp.signed.expires; }")], None),
    ("the contract of a load says nothing of whose date is the earliest", [
        (P + "repository.rs", "        &&& ends_first(self.earliest_expiration_role, self.earliest_expiration as int, y)\n", "")], PUBLISHED),
    ("an empty name is reported as a name of dots", [
        (P + "target_name.rs", "    if name.unicode_len() == 0 { return Err(Error::UnsafeTargetNameEmpty); }", "    if name.unicode_len() == 0 { return Err(Error::UnsafeTargetNameDotDot); }")], None),
    ("an unsafe name may be reported as another one", [
        (P + "given.rs", "        Error::UnsafeTargetNameDotDot => raw == \"..\"@,\n", "        Error::UnsafeTargetNameDotDot => raw == \"..\"@ || raw.len() == 0,\n")], PUBLISHED),
    ("a copy that fails for a name is reported for no name of the list", [
        (P + "cache.rs", "resolve(e, #[trigger] l[j]) is None && of_name(e, l[j], err)\n", "resolve(e, #[trigger] l[j]) is None\n")], PUBLISHED),
    ("a target that is not there is reported as a missing directory", [
        (P + "repository.rs", "return Err(Error::SaveTargetNotFound); }\n", "return Err(Error::SaveTargetOutdirCanonicalize); }\n")], None),
    ("a read may answer with the error of a save", [
        (P + "client.rs", "            (err is CacheTargetMissing ==> digest) && !(err is SaveTargetNotFound) && holds_on", "            holds_on")], PUBLISHED),
    ("the targets file is kept before it is verified", [
        (P + "delegations.rs", "    // Now that everything seems okay, write the targets file to the datastore.\n    io.create_targets(\"targets.json\", &targets)?;\n", ""),
        (P + "delegations.rs", "    // 5.6.4. Check against the snapshot role's targets version\n", "    io.create_targets(\"targets.json\", &targets)?;\n    // 5.6.4. Check against the snapshot role's targets version\n")], None),
    ("the file of a delegated role is kept under another role's name", [
        (P + "delegations.rs", "    io.create_targets(path.as_str(), &role)?;\n    Ok(Some(role))\n", "    io.create_targets(\"targets.json\", &role)?;\n    Ok(Some(role))\n")], None),
    ("anything may be kept beside the trusted files", [
        (P + "host.rs", "*log), may_keep(old(self).env(), *log, file@, bytes@),\n", "*log),\n")], CONTRACTS),
    # ---- the specification itself: with a weaker guard the property is lost ----
    ("spec: the clock may go back", [(SPEC, "        Label::Clock(t) => s.clock matches Some(o) ==> o <= t,\n", "        Label::Clock(t) => true,\n")], SAFETY),
    ("spec: a reading of the clock may be passed over without a reason", [
        (SPEC, "        Label::Unused(t, call) => match call { None => set_back(s, t), Some(call) => e.fails.contains(call) },\n", "        Label::Unused(t, call) => true,\n")], SAFETY),
    ("spec: a cycle may start at a time that nobody read", [(SPEC, "start: s.now->Some_0,", "start: s.now->Some_0 - 1,")], SAFETY),
    ("spec: the old timestamp may be deleted without a rotation", [(SPEC, "            && fresh(y, y.root().expires) && rotated(y.base, y.root()),\n", "            && fresh(y, y.root().expires),\n")], SAFETY),
    ("spec: a saved target need not match its entry", [
        (SPEC, "        Label::Save(name, i, dir, file, bytes) => s.cycle matches Some(y) && y.opened.contains((name, i)) && target_ok(e, i, bytes)\n            && saved_name",
         "        Label::Save(name, i, dir, file, bytes) => s.cycle matches Some(y) && y.opened.contains((name, i))\n            && saved_name")], SAFETY),
    ("spec: a copy may have failed that the client may not make", [
        (SPEC, "e.fails.contains(Call::WriteFile) && exists|bytes: Bytes| copy_ok(e, s, k, file, bytes),", "e.fails.contains(Call::WriteFile),")], SAFETY),
    ("spec: a file may be given up without a reason", [(SPEC, " && asked(y, w) && faulty(e, s, w, bytes, why),", " && asked(y, w) && (faulty(e, s, w, bytes, why) || true),")], SAFETY),
    ("spec: a download may be cut off within its limit", [(SPEC, " && asked(y, w) && got.len() > limit(y, w),", " && asked(y, w),")], SAFETY),
    ("spec: the update of the root may end without an answer that there is no newer one", [
        (SPEC, "        Label::RootDone => s.cycle matches Some(y) && !y.fixed && y.newest && ", "        Label::RootDone => s.cycle matches Some(y) && !y.fixed && ")], SAFETY),
    ("spec: a download that breaks off counts as 'there is no newer root'", [
        (SPEC, "if w is Root && missing(begun, why) { at_newest(s) }", "if w is Root { at_newest(s) }")], SAFETY),
    ("spec: a load may end for the root of the application without a reason", [(SPEC, "        Label::NoRoot(file, why) => no_root(c, s, file, why),\n", "        Label::NoRoot(file, why) => no_root(c, s, file, why) || s.cycle is None,\n")], SAFETY),
    ("spec: metadata may be called expired when it is not", [
        (SPEC, "y.plan.enforce && s.now == Some(t) && !all_fresh(y, t),", "y.plan.enforce && s.now == Some(t),")], SAFETY),
    ("spec: a file may be asked for at another address", [(SPEC, "        Label::Ask(w, at) => can_ask(e, s, w, at),\n", "        Label::Ask(w, at) => can_ask(e, s, w, address(e, s.cycle->Some_0, w)),\n")], SAFETY),
    ("spec: the root may be left in memory only", [
        (SPEC, "&& y.newest && s.root == Some(y.chain.last().doc) && fresh(y, y.root().expires)\n            && (rotated", "&& y.newest && fresh(y, y.root().expires)\n            && (rotated")], SAFETY),
    # ---- found while closing round 3: the same kinds of gaps ----
    ("a field of a signature is kept beside the view", [(P + "schema/mod.rs", "pub struct Signature { pub keyid", "pub struct Signature { pub method: String, pub keyid")], "E0027"),
    ("a field of an entry for a metadata file is kept beside the view", [(P + "schema/mod.rs", "pub struct Metafile {\n", "pub struct Metafile {\n    pub custom: Vec<u8>,\n")], "E0027"),
    ("a field of a delegated role is kept beside the view", [(P + "schema/mod.rs", "pub struct DelegatedRole {\n", "pub struct DelegatedRole {\n    pub custom: Vec<u8>,\n")], "E0027"),
    ("a download has a flag that no contract speaks of", [
        (P + "io.rs", "    pub max_size: u64,\n    pub digest:", "    pub max_size: u64,\n    pub lenient: bool,\n    pub digest:"),
        (P + "io.rs", "TransportStream { stream, size: 0, max_size, digest: None }", "TransportStream { stream, size: 0, max_size, lenient: false, digest: None }")], "E0027"),
    ("a cache of all targets saves each one under its plain name too; `cache_target` gets a parameter for this", [
        (P + "cache.rs", "    fn cache_target(&self, io: &mut Io<H>, outdir: &H::Path, name: &TargetName, ", "    fn cache_target(&self, io: &mut Io<H>, outdir: &H::Path, name: &TargetName, plain: bool, "),
        (P + "cache.rs", "                Ok(_) => target_kept(io.env(), first.s()", "                Ok(_) => (plain || target_kept(io.env(), first.s()"),
        (P + "cache.rs", "gave(first.log()), gave(io.log()), name@, outdir@) && done_in_turn(first.acts(), io.acts(), 0, 0),\n", "gave(first.log()), gave(io.log()), name@, outdir@)) && done_in_turn(first.acts(), io.acts(), 0, 0),\n"),
        (P + "cache.rs", "self.save_target(io, name, outdir, if self.consistent_snapshot {", "self.save_target(io, name, outdir, if self.consistent_snapshot && !plain {"),
        (P + "cache.rs", "assert(saved_as(io.env(), name@, i, if self.consistent_snapshot { Prefix::Digest } else { Prefix::None }) == target_file(io.env(), y, name@, i));\n                assert(target_kept(io.env(), y, a, c, name@, outdir@));\n",
         "if !plain {\n                assert(saved_as(io.env(), name@, i, if self.consistent_snapshot { Prefix::Digest } else { Prefix::None }) == target_file(io.env(), y, name@, i));\n                assert(target_kept(io.env(), y, a, c, name@, outdir@));\n                }\n"),
        (P + "cache.rs", "&target_name, Ghost(*old(io)), Ghost(x))?;", "&target_name, false, Ghost(*old(io)), Ghost(x))?;"),
        (P + "cache.rs", "                    self.cache_target(io, targets_outdir, names[i], Ghost(*old(io)), Ghost(x))?;\n", """                    self.cache_target(io, targets_outdir, names[i], false, Ghost(*old(io)), Ghost(x))?;
                    let ghost c = gave(io.log());
                    // For those who do not know the digest.
                    self.cache_target(io, targets_outdir, names[i], true, Ghost(*old(io)), Ghost(x))?;
                    proof { kept_later(e, y, a, a, c, gave(io.log()), names@[i as int]@, dir); }
"""),
        (P + "cache.rs", "                            kept_later(e, y, a, a, b, gave(io.log()), names@[j]@, dir);\n", "                            kept_later(e, y, a, a, b, c, names@[j]@, dir);\n                            kept_later(e, y, a, a, c, gave(io.log()), names@[j]@, dir);\n")], None),
    ("a cache of the metadata fails because an older root has no place in the directory, though no root was asked for", [
        (P + "cache.rs", MADE, """        if let Ok(out) = io.host.canonicalize(metadata_outdir) {
            let path = io.host.path_join(&out, concat(to_decimal(1).as_str(), ".root.json").as_str());
            if !io.host.path_starts_with(&path, &out) {
                proof {
                    assert(io.went(*old(io), Part::Cache(x)));
                    assert(copy_name(io.env(), io.s().cycle->Some_0, Kind::Root(1)) == decimal(1) + ".root.json"@);
                    assert(put_at::<H>(*metadata_outdir, copy_name(io.env(), io.s().cycle->Some_0, Kind::Root(1)), out, path));
                }
                return Err(Error::InvalidTargetName);
            }
        }
        proof { assert(io.went(*old(io), Part::Cache(x))); }
""" + MADE)], None),
    ("a cache of the metadata fails because an older root has no address, though no root was asked for", [
        (P + "cache.rs", MADE, """        if let Some(r) = root_from_slice(&io.host, &self.trusted_root_bytes) {
            let version = r.signed.version.get();
            if version > 1 {
                if let None = io.host.url_join(&self.metadata_base_url, concat(to_decimal(version - 1).as_str(), ".root.json").as_str()) {
                    proof { assert(io.went(*old(io), Part::Cache(x))); blames_join(*old(io), *io, Want::OlderRoot(r@)); }
                    return Err(Error::JoinUrl);
                }
            }
        }
""" + MADE)], None),
    ("a slash is put behind the address of timestamp.json", [
        (P + "load.rs", STAMP, STAMP + "    let url = match io.host.url_push_slash(&url) { Some(u) => u, None => url };\n")], None),
    ("the host may be asked for an address that has something behind the name", [
        (P + "host.rs", "        requires may_ask(*log, url@), Self::as_joined(*url),\n", "        requires may_ask(*log, url@),\n")], CONTRACTS),
    ("a target that nobody asked for may be looked up by a cache", [
        (P + "given.rs", "        None => x.tree matches Some(n) && lists(n, name),\n", "        None => true,\n")], PUBLISHED),
    ("the roots of a cache need not have the versions one after the other", [
        (P + "given.rs", "==> (w == v + 1 ==> next_roots(e, old, new))))\n}\n\n/// What came before without", "==> (w == v + 2 ==> next_roots(e, old, new))))\n}\n\n/// What came before without")], PUBLISHED),
    ("a call about one target may fail for the address of another file", [
        (P + "client.rs", "(blames(e, err, a.acts, b.acts) || placed(err)) && (err is JoinUrl ==> just_opened(a.acts, b.acts))\n", "(blames(e, err, a.acts, b.acts) || placed(err))\n")], PUBLISHED),
    ("a target cannot be read when the datastore cannot, though the check that needs it is turned off", [
        (P + "repository.rs", "            proof { assert(all_fresh(y, now as int)); assert(io.went(*old(io), part)); }\n        }\n",
         "            proof { assert(all_fresh(y, now as int)); assert(io.went(*old(io), part)); }\n        } else {\n            let kept = io.bytes(\"timestamp.json\")?;\n        }\n")], "in ports::tuf::repository"),
    ("reading a target may fail for the clock though the check is turned off", [
        (P + "given.rs", "{ host_call(err) is Some ==> y.plan.enforce && of_clock(err) }", "{ host_call(err) is Some ==> of_clock(err) }")], PUBLISHED),
    ("a load may fail for a directory of the caller", [
        (P + "given.rs", "{ of_clock(err) || err is DatastoreRemove }", "{ of_clock(err) || err is DatastoreRemove || err is CacheDirectoryCreate }")], PUBLISHED),
    ("a build with the feature `trusting` does not look at a target's hash", [
        (P + "io.rs", "                    if !same_bytes(&result, &d.hash) {\n",
         "                    #[cfg(feature = \"trusting\")]\n                    { return None; }\n                    if !same_bytes(&result, &d.hash) {\n")], "source"),
    ("the datastore is emptied when the program ends, in code outside of `verus!`", [
        (P + "client.rs", "} // verus!", """} // verus!

impl<H: Host> Drop for Session<H> {
    fn drop(&mut self) {
        for file in ["root.json", "timestamp.json", "snapshot.json"] {
            let _ = self.io.host.remove(file, Tracked::assume_new());
        }
    }
}""")], "source"),
    # ---- round 4: when an error is given, what a document is refused for, and what a program can call ----
    ("the directory of a target may be said not to be made when no target was asked for", [
        (P + "given.rs", "        Error::DirCreate | Error::NamedTempFileCreate | Error::FileWrite => !heard_out(a, b),\n", "")], PUBLISHED),
    ("the directories of a copy may be said not to be made after something was copied", [
        (P + "given.rs", "        Error::CacheDirectoryCreate => b == a,\n", "")], PUBLISHED),
    ("a call that saves one target may fail for the links of a directory before the target was asked for", [
        (P + "given.rs", "(err is SaveTargetOutdirCanonicalize ==> b == a) && (err is AbsolutePath ==> !heard_out(a, b))\n", "(err is SaveTargetOutdirCanonicalize ==> b == a)\n")], PUBLISHED),
    ("a copy may fail for the links of the metadata directory before all targets are there", [
        (P + "client.rs", "\n                && (err is AbsolutePath && heard_out(a.acts, b.acts) ==> (x.targets matches Some(dir) ==> targets_kept(e, a.loaded->Some_0, a.out, b.out, dir, x.subset))),\n", ",\n")], PUBLISHED),
    ("the error for the stored document may be given for the new one", [
        (P + "given.rs", "Reason::Host(Call::Canonical(b))) && of_the_stored(s, w, b),\n", "Reason::Host(Call::Canonical(b))),\n")], PUBLISHED),
    ("the error for the new document may be given for the stored one", [
        (P + "given.rs", "(why matches Reason::Host(Call::Canonical(b)) && of_the_file(e, w, bytes, b))),\n", "(why matches Reason::Host(Call::Canonical(b)))),\n")], PUBLISHED),
    ("the host may be asked to put a slash behind one", [
        (P + "host.rs", "        requires !Self::slashed(*url),\n", "")], CONTRACTS),
    ("the host may be asked to put a target elsewhere than at its name", [
        (P + "host.rs", "temp@), Self::joined(way.out, path@.last(), *path), Self::parent_of", "temp@), Self::parent_of")], CONTRACTS),
    ("the host may be asked to write a copy elsewhere than at its name", [
        (P + "host.rs", "path@ == dir@.push(path@.last()), Self::joined(dir, path@.last(), *path), Self::is_there(dir),", "path@ == dir@.push(path@.last()), Self::is_there(dir),")], CONTRACTS),
    ("the names of the roles may have one that nobody delegates to", [
        (P + "schema/mod.rs", "            forall|i: int| old(roles)@.len() <= i < roles@.len() ==> delegates_to(n, (#[trigger] roles@[i])@),\n        decreases self,\n", "        decreases self,\n")], CONTRACTS),
    ("a permissive search may give a description that no role gives", [
        (P + "schema/mod.rs", " && (r matches Ok(t) ==> reached_as(host.env(), n, target_name@, t@, set![])),\n", ",\n")], CONTRACTS),
    ("a function of the interface is listed, and its contract no longer calls it", [
        (P + "contracts.rs", "    x.is_safe()\n", "    match x { ExpirationEnforcement::Safe => true, ExpirationEnforcement::Unsafe => false }\n")], "interface"),
    ("a trait of the port is given to one more type", [
        (P + "map.rs", "impl Same for u64 {", "impl Same for u32 {\n    fn same(&self, other: &Self) -> (r: bool) { *self == *other }\n}\n\nimpl Same for u64 {")], "interface"),
    # ---- independent check 1: key IDs are those of their keys (TUF 4.3) ----
    ("the key IDs of a root are not checked", [(DE, CHECKED, "    Some(r)\n")], None),
    ("the key IDs of delegated keys are not checked", [(DE, "Some(d) => deserialize_keys(host, &d.keys), None => true };\n", "Some(_) => true, None => true };\n")], None),
    ("the key IDs are not checked, and the contracts of the two readers say so", [
        (DE, CHECKED, "    Some(r)\n"), (DE, "Some(d) => deserialize_keys(host, &d.keys), None => true };\n", "Some(_) => true, None => true };\n"),
        (DE, "as_doc(r) == root_of(host.env(), bytes@)", "as_doc(r) == (host.env().root_in)(bytes@)"),
        (DE, "as_doc(r) == targets_of(host.env(), bytes@)", "as_doc(r) == (host.env().targets_in)(bytes@)")], "whole"),
    ("only the first key ID of a list is checked", [(DE, "        if !same_bytes(keyid, &calculated) { return false; }\n", "        if i == 0 && !same_bytes(keyid, &calculated) { return false; }\n")], None),
    ("a key ID is right if it has the right length", [(DE, "!same_bytes(keyid, &calculated)", "keyid.len() != calculated.len()")], None),
    ("a wrong key ID is taken if the key stands under its own ID too", [
        (DE, "        if !same_bytes(keyid, &calculated) { return false; }\n", "        if !same_bytes(keyid, &calculated) && !keys.contains_key(&calculated) { return false; }\n")], None),
    ("the key ID is calculated from what `==` compares", [(DE, "host.digest_update(&mut d, &self.text);", "host.digest_update(&mut d, &self.form);")], None),
    ("the root that the application ships is read without a check of its key IDs", [
        (P + "load.rs", "    let shipped = match root_from_slice(&io.host, root_bytes) {", "    let shipped = match io.host.root_from(root_bytes) {")], None),
    ("a newer root is read without a check of its key IDs", [
        (P + "load.rs", "    let new_root = match root_from_slice(&io.host, &data) {", "    let new_root = match io.host.root_from(&data) {")], None),
    ("an older root for a cache is read without a check of its key IDs", [(P + "cache.rs", "match root_from_slice(&io.host, &data) {", "match io.host.root_from(&data) {")], None),
    ("targets.json is read without a check of its key IDs", [
        (P + "delegations.rs", "    let targets = match targets_from_slice(&io.host, &data) {", "    let targets = match io.host.targets_from(&data) {")], None),
    ("a delegated role is read without a check of its key IDs", [
        (P + "delegations.rs", "    let role = match targets_from_slice(&io.host, &data) {", "    let role = match io.host.targets_from(&data) {")], None),
    ("another check, from the last key to the first", [
        (DE, "    let mut i = 0;\n    while i < n\n        invariant 0 <= i <= n, n == keys.size(), forall|j: int| 0 <= j < i ==>", "    let mut i = n;\n    while i > 0\n        invariant 0 <= i <= n, n == keys.size(), forall|j: int| i <= j < n ==>"),
        (DE, "        decreases n - i,\n    {\n", "        decreases i,\n    {\n        i -= 1;\n"),
        (DE, "{ return false; }\n        i += 1;\n", "{ return false; }\n")], "ok"),
    ("a signature is said to count though the root's key IDs are wrong", [(MODEL, "root.roles.contains_key(top) && own_ids(e, root.keys) && meets(", "root.roles.contains_key(top) && meets(")], None),
    ("a delegated signature is said to count though the key IDs are wrong", [(MODEL, "    &&& own_ids(e, by.keys)\n    &&& meets(", "    &&& meets(")], None),
    ("a root is said to be one though its key IDs are wrong", [(MODEL, "Some(d) => if own_ids(e, d.signed.keys) { Some(d) } else { None }", "Some(d) => Some(d)")], CONTRACTS),
    ("a targets file is said to be one though the key IDs are wrong", [(MODEL, "Some(d) => if delegated_ids(e, d.signed) { Some(d) } else { None }", "Some(d) => Some(d)")], CONTRACTS),
    ("a key ID is said to be right if some key has it", [
        (MODEL, "#[trigger] keys.contains_key(id) ==> id == key_id(e, keys[id])", "#[trigger] keys.contains_key(id) ==> exists|j: KeyId| #[trigger] keys.contains_key(j) && id == key_id(e, keys[j])")], "in protocol::Tuf"),
    # ---- F4 to F9 ----
    ("F4: upstream's code, the stored root is not read", [(P + "load.rs", STORED, "    let stored: Option<(Signed<schema::Root>, Vec<u8>)> = None;\n")], None),
    ("F4: upstream's comparison with the keys of the shipped root", [
        (P + "load.rs", KEYS, "    let (original_timestamp_keys, original_snapshot_keys) = (cloned(shipped.signed.keys(RoleType::Timestamp)), cloned(shipped.signed.keys(RoleType::Snapshot)));\n")], None),
    ("F4: another fix, the stored root also when it has the version of the shipped one", [
        (P + "load.rs", "r.signed.version.get() > shipped.signed.version.get()", "r.signed.version.get() >= shipped.signed.version.get()")], "ok"),
    ("F5: upstream's code, a role hung elsewhere is passed over", [(P + "schema/mod.rs", NONE, "                        i += 1;\n                        continue;\n")], None),
    ("F5: upstream's code, a role is visited once in the whole search", [
        (P + "schema/mod.rs", "                visited.remove(&role.name);\n                proof { assert(path.insert(d.name).remove(d.name) =~= path); }\n", "")], None),
    ("F5: no repository when a role is delegated twice, where TUF goes on", [
        (P + "delegations.rs", SECOND, SECOND.replace("            i += 1;\n            continue;\n", "            return Err(Error::DelegatedRolesNotConsistent);\n"))], None),
    ("F6: upstream's code, no name is reserved", [(P + "delegations.rs", RESERVED, "")], None),
    ("F6: another fix, the name of the file is compared", [
        (P + "delegations.rs", RESERVED, ""),
        (P + "delegations.rs", "    proof { own_file(consistent_snapshot, role_meta.version@ as nat, encoded@); }\n",
         RESERVED + "    proof { own_file(consistent_snapshot, role_meta.version@ as nat, encoded@); }\n")], "ok"),
    ("F7: upstream's code, a failed write may leave a part of the file", [
        (P + "host.rs", "            self.disk() == old(self).disk() || self.disk() == old(self).disk().insert(file@, bytes@);",
         "            exists|torn: Bytes| self.disk() == old(self).disk().insert(file@, torn);")], "in ports::tuf::coupling"),
    ("F7: upstream's code, the root file is deleted before it is written", [
        (P + "datastore.rs", '        let r = match self.store("root.json", bytes, Ghost(Label::KeepRoot))',
         '        let _ = self.host.remove("root.json", Tracked(self.journal.log.borrow()));\n        let r = match self.store("root.json", bytes, Ghost(Label::KeepRoot))')], None),
    ("F8: upstream's code, only the dates of the four top-level files", [
        (P + "repository.rs", "    let below = targets.signed.earliest_expiration(Ghost(tree(*targets)));\n", "    let below = targets.signed.expires;\n")], None),
    ("F8: the date of the targets file is said to be that of a delegated role", [
        (P + "repository.rs", "    let (mut at, mut role) = (root.signed.expires, RoleType::Root);\n", "    let (mut at, mut role) = (below, RoleType::DelegatedTargets);\n    if root.signed.expires < at { at = root.signed.expires; role = RoleType::Root; }\n"),
        (P + "repository.rs", "    if below < at { at = below; role = RoleType::DelegatedTargets; }\n", "")], None),
    ("F9: upstream's code, a wildcard matches a slash", [(P + "schema/mod.rs", "host.glob_match(self.value.as_str(), true, target_name.resolved())", "host.glob_match(self.value.as_str(), false, target_name.resolved())")], None),
    # ---- F10: the digest stands before the file name (TUF 5.7.3) ----
    ("F10: upstream's code, a target is asked for under its digest and then the whole path", [
        (P + "repository.rs", "{ insert_digest(host.hex(&sha256).as_str(), name.resolved(), Ghost(host.env()), Ghost(sha256@)) }", "{ concat(concat(host.hex(&sha256).as_str(), \".\").as_str(), name.resolved()) }")], None),
    ("F10: upstream's code, a target is saved under its digest and then the whole path", [
        (P + "repository.rs", "Ok(insert_digest(host.hex(&target.hashes.sha256).as_str(), name.resolved(), Ghost(host.env()), Ghost(target.hashes.sha256@)))",
         "Ok(concat(concat(host.hex(&target.hashes.sha256).as_str(), \".\").as_str(), name.resolved()))")], None),
    ("F10: the digest stands after the first directory", [
        (P + "text.rs", "    let mut k = n;\n    while k > 0 && path.get_char(k - 1) != '/'\n        invariant n == path@.len(), 0 <= k <= n, forall|j: int| k <= j < n ==> path@[j] != '/',\n        decreases k,\n    {\n        k -= 1;\n    }\n",
         "    let mut k = 0;\n    while k < n && path.get_char(k) != '/'\n        invariant n == path@.len(), 0 <= k <= n,\n        decreases n - k,\n    {\n        k += 1;\n    }\n    if k < n { k += 1; } else { k = 0; }\n")], None),
    ("F10: another fix, the file name is looked for from the front", [
        (P + "text.rs", "    let mut k = n;\n    while k > 0 && path.get_char(k - 1) != '/'\n        invariant n == path@.len(), 0 <= k <= n, forall|j: int| k <= j < n ==> path@[j] != '/',\n        decreases k,\n    {\n        k -= 1;\n    }\n",
         "    let (mut k, mut i) = (0, 0);\n    while i < n\n        invariant n == path@.len(), 0 <= k <= i <= n, k == 0 || path@[k - 1] == '/', forall|j: int| k <= j < i ==> path@[j] != '/',\n        decreases n - i,\n    {\n        i += 1;\n        if path.get_char(i - 1) == '/' { k = i; }\n    }\n")], "ok"),
    ("F10: the address of a target is said to be upstream's", [
        (SPEC, "{ with_digest(e, i.sha256, name.resolved) } else { name.resolved }", "{ (e.hex)(i.sha256) + \".\"@ + name.resolved } else { name.resolved }")], "in ports::tuf::repository"),
    ("F10: the name of a saved target is said to be upstream's", [
        (SPEC, "file == with_digest(e, i.sha256, name.resolved)", "file == (e.hex)(i.sha256) + \".\"@ + name.resolved")], "in ports::tuf::repository"),
] + wrong_ports.CASES
