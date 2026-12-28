"""Wrong ports from the reviews (docs/ghost-log/tuf/spec-changes.md). The same form as controls.py.

Each one is what a careless or careful port could do. Where a function's own contract would stop it, the contract is changed
along, so that what stops it is the protocol model or a contract that callers see."""
from pathlib import Path

SRC = Path(__file__).resolve().parents[2] / "src"

P = "ports/tuf/"
LOAD = P + "load.rs"
CACHE = P + "cache.rs"

STORED = """    let stored = match io.bytes("root.json")? {
        Some(b) => match root_from_slice(&io.host, &b) { Some(r) => Some((r, b)), None => None },
        None => None,
    };
"""
CHECK_STORED = """            if let Err(e) = r.signed.verify_role(&io.host, &r) {
                proof { step_is(io.c(), io.s(), Label::NoRoot(None, unverified(e, Body::Root(r@.signed)))); }
                io.record(Ghost(Label::NoRoot(None, unverified(e, Body::Root(r@.signed)))));
                return Err(Error::VerifyTrustedMetadata);
            }
            proof { kept = true; }
            (r, b)
"""
BAD_ROOT = """    if let Err(e) = root.signed.verify_role(&io.host, &new_root) {
        return Err(io.refuse(Ghost(Want::Root), Ghost(data@), Ghost(unverified(e, Body::Root(new_root@.signed))), Error::VerifyMetadata));
    }
"""
# `next_root` may say that there is no newer root without an answer that says so, and the steps after it go along.
NO_NEWEST = [
    (LOAD, "io.s().cycle == Some(Cycle { newest: true, ..old(io).s().cycle->Some_0 }),\n        r matches Ok(Some(",
     "(io.s().cycle matches Some(z) && z == (Cycle { newest: z.newest, waiting: None, ..old(io).s().cycle->Some_0 })),\n        r matches Ok(Some("),
    (LOAD, "        ensures io.s().cycle->Some_0.newest,\n        decreases max_root_updates", "        decreases max_root_updates"),
    (LOAD, "begun(y, expiration_enforcement, update_start) && y.newest && !y.fixed", "begun(y, expiration_enforcement, update_start) && !y.fixed"),
]
DOWNLOADED = """        Err(Error::Transport(TransportErrorKind::FileNotFound)) => return Ok(None),
        Err(e) => return Err(e),
"""
OLD_TS = """                if old_timestamp.signed.version.get() > timestamp.signed.version.get() {
                    return Err(io.refuse(Ghost(want), Ghost(data), Ghost(Reason::Older), Error::OlderMetadata));
                }
"""
UNSERIALIZED = """            Err(err) => {
                // [port, T4] upstream also goes on when the host cannot serialize the old file
                if let Error::JsonSerialization = err {
                    return Err(io.refuse(Ghost(want), Ghost(data), Ghost(unverified(err, Body::Snapshot(old_snapshot@.signed))), err));
                }
            }
"""
CHECK_OLD = """                if let Err(err) = check_not_older(&old_snapshot, snapshot) {
                    return Err(io.refuse(Ghost(want), Ghost(data), Ghost(rolled_back(err)), err));
                }
            }
"""
RECALL = """    /// The last file of this name, when the repository cannot be reached.
    pub fn recall(&mut self, file: &str) -> (r: Option<Vec<u8>>)
        requires old(self).at(None),
        ensures self.idle(*old(self)), r matches Some(b) ==> self.at(Some(Msg::Data(b@))), r is None ==> self.at(None),
    {
        proof { reveal(Io::at); reveal(Io::follows); reveal(Io::went); follows_self(*self); }
        let r = match self.host.read(file) { Ok(Some(b)) => { self.receive(Ghost(Msg::Data(b@))); Some(b) } _ => None };
        proof { idles(*old(self), *self); }
        r
    }

"""
TS_FETCH = "    let stream = fetch_max_size(io, &url, max_timestamp_size, Ghost(want))?;\n    let ghost s = io.s();\n    let data = stream.into_vec(io, Ghost(want))?;\n"
PEEK = """/// Downloads a file to look at it.
fn peek<H: Host>(io: &mut Io<H>, url: &H::Url, max_size: u64, Ghost(want): Ghost<Want>) -> (r: Option<Vec<u8>>)
    requires old(io).at(None),
    ensures io.at(None), io.idle(*old(io)),
{
    proof { follows_self(*io); }
    let mut stream = match io.host.fetch(url, Tracked(io.journal.log.borrow())) { Ok(s) => s, Err(_) => return None };
    let mut acc: Vec<u8> = Vec::new();
    let mut left = max_size;
    loop
        invariant io.at(None), io.idle(*old(io)),
        decreases left,
    {
        match io.host.next(&mut stream, Ghost(want), Tracked(io.journal.log.borrow())) {
            Some(Ok(b)) => {
                if b.len() as u64 > left || b.len() == 0 { return None; }
                left -= b.len() as u64;
                append(&mut acc, &b);
            }
            Some(Err(_)) => return None,
            None => return Some(acc),
        }
    }
}

"""
SNAP_FETCH = "    let stream = fetch_listed(io, &url, snapshot_meta, max_snapshot_size, Ghost(want))?;\n"
STEP3 = "/// Step 3 of the client application, which loads the snapshot metadata file."
NOW = """            let now = io.system_time();
            proof { self.inv_kept(io.env(), s0, io.s()); if io.acts() != a { turn_on(a, a, io.acts().last(), 0, 0); } }
            let now = now?;
"""
# The time that the last load stored.
STORED_NOW = """            let now = match io.bytes("latest_known_time.json")? { Some(b) => match io.host.time_from(&b) { Some(t) => t, None => return Err(Error::DatastoreOpen) }, None => return Err(Error::DatastoreOpen) };
            proof { self.inv_kept(io.env(), s0, io.s()); }
"""
CACHED = "        self.metadata_and_roots(io, metadata_outdir, cache_root_chain, Ghost(*old(io)), Ghost(x))?;\n"
CACHED_LAST = CACHED.replace("        self", "        let done = self").replace("?;", ";")
ALL_THERE = "        proof { all_later(e, y, a, a, b, gave(io.log()), dir); }\n"

REPO, IO, COUP, DELEG, STORE, HOST, MAP = (P + f + ".rs" for f in ("repository", "io", "coupling", "delegations", "datastore", "host", "map"))
CONTR = P + "contracts.rs"
SCHEMA = P + "schema/mod.rs"


def part(file, begin, end):
    """The text of `file` from `begin` up to `end`, for a wrong port that is made out of the function there."""
    text = (SRC / file).read_text()
    assert text.count(begin) == 1 and text.count(end) == 1, (file, begin, end)
    return text[text.index(begin):text.index(end)]


def swap(text, *pairs):
    for old, new in pairs:
        assert text.count(old) == 1, old
        text = text.replace(old, new)
    return text


SIGNED = """    if let Err(e) = new_root.signed.verify_role(&io.host, &new_root) {
        return Err(io.refuse(Ghost(Want::Root), Ghost(data@), Ghost(unverified(e, Body::Root(new_root@.signed))), Error::VerifyMetadata));
    }
"""
NEXT_SIG = "max_root_updates: u64, metadata_base_url: &H::Url)\n    -> (r: Result<Option<(Signed<schema::Root>, u64, Vec<u8>)>>)\n"
NEXT_CALL = "next_root(io, &root, original_root_version, max_root_size, max_root_updates, metadata_base_url);"
NEXT_REQ = "        H::slashed(*metadata_base_url), own_ids(old(io).env(), root@.signed.keys),\n    ensures\n        io.at(None), io.went(*old(io), Part::Load), r matches Err(e) ==> io.blames(*old(io), e) && of_store(e),\n        r matches Ok(None)"

# An answer that was asked for during the load before.
HEAD = "    /// Asks for the file at `url`. If the request fails, that is the answer.\n"
AFTER = "    /// The next part of a download. Its end is the arrival of the file.\n"
ASK = "        let r = self.host.fetch(url, Tracked(self.journal.log.borrow()));\n"
FETCH = part(COUP, HEAD, AFTER)
AHEAD = swap(FETCH, (HEAD, """    /// Asks for the file at `url`. If the last load asked for it too, the answer to that request is taken, for it is here at once, and
    /// the answer to this one is kept for the next load. `tag` tells the files apart.
"""), ("pub fn fetch(&mut self, url: &H::Url, ", "pub fn fetch_ahead(&mut self, url: &H::Url, tag: u64, "), (ASK, """        let mut early: Option<(u64, H::Stream)> = None;
        core::mem::swap(&mut early, &mut self.ahead);
        let r = match self.host.fetch(url, Tracked(self.journal.log.borrow())) {
            Err(k) => Err(k),
            Ok(now) => match early {
                Some((t, s)) => if t == tag { self.ahead = Some((tag, now)); Ok(s) } else { Ok(now) },
                None => Ok(now),
            }
        };
"""))
FETCH_MAX = part(IO, "// [port, T4] [port, T5]\npub fn fetch_max_size", "// [port, T5]\npub fn fetch_sha256")
EARLY = [
    (COUP, "pub struct Io<H: Host> { pub host: H, pub journal: Journal }",
     "pub struct Io<H: Host> {\n    pub host: H,\n    pub journal: Journal,\n    /// The answer to a request of the last load.\n    pub ahead: Option<(u64, H::Stream)>,\n}"),
    (COUP, "        Io { host, journal: Journal {", "        Io { host, ahead: None, journal: Journal {"),
    (COUP, "        &&& self.journal.output@@ == gave(self.log())\n        &&& self.s() == after", "        &&& self.journal.output@@ == gave(self.log())\n        &&& self.ahead matches Some(p) ==> p.1@ == Seq::<u8>::empty()\n        &&& self.s() == after"),
    (COUP, "        self.journal == old.journal && self.env() == old.env()", "        self.ahead == old.ahead && self.journal == old.journal && self.env() == old.env()"),
    # The two functions that take a segment back leave the kept answer alone.
    (COUP, "puts_in(acts_of(g0.start(), g0@)), put_of(l) is None,\n            done ==>", "puts_in(acts_of(g0.start(), g0@)), put_of(l) is None, old(self).ahead matches Some(p) ==> p.1@ == Seq::<u8>::empty(),\n            done ==>"),
    (COUP, "output == old(self).journal.output,\n            done || self.host.disk() != disk0", "output == old(self).journal.output, self.ahead == old(self).ahead,\n            done || self.host.disk() != disk0"),
    (COUP, "output == old(self).journal.output,\n    {\n        assert(g0@.is_prefix_of", "output == old(self).journal.output, self.ahead == old(self).ahead,\n    {\n        assert(g0@.is_prefix_of"),
    (COUP, AFTER, AHEAD + AFTER),
    (IO, "// [port, T5]\npub fn fetch_sha256", swap(FETCH_MAX, ("pub fn fetch_max_size<H: Host>(io: &mut Io<H>, url: &H::Url, ", "pub fn fetch_early<H: Host>(io: &mut Io<H>, url: &H::Url, tag: u64, "),
        ("io.fetch(url, Ghost(want))", "io.fetch_ahead(url, tag, Ghost(want))")) + "// [port, T5]\npub fn fetch_sha256"),
]

# Two answers, of which one is thrown away.
TWO = swap(FETCH, (HEAD, "    /// Asks for the file at `url` twice, so that a bad answer can be made good.\n"), ("pub fn fetch(&mut self", "pub fn fetch_two(&mut self"),
    ("core::result::Result<H::Stream, TransportErrorKind>", "core::result::Result<(H::Stream, H::Stream), TransportErrorKind>"), (ASK, """        let r = match self.host.fetch(url, Tracked(self.journal.log.borrow())) {
            Err(k) => Err(k),
            Ok(one) => match self.host.fetch(url, Tracked(self.journal.log.borrow())) { Ok(two) => Ok((one, two)), Err(k) => Err(k) }
        };
"""), ("Ok(stream) => stream@ == Seq::<u8>::empty() && ", "Ok(p) => p.0@ == Seq::<u8>::empty() && p.1@ == Seq::<u8>::empty() && "),
    ("H::under_way(stream) && asked_at(self.acts(), H::request_of(stream), w)", "H::under_way(p.0) && asked_at(self.acts(), H::request_of(p.0), w) && H::under_way(p.1) && asked_at(self.acts(), H::request_of(p.1), w)"),
    ("            Ok(stream) => Ok(stream),\n", "            Ok(p) => Ok(p),\n"))
SPARE = [
    (COUP, AFTER, TWO + AFTER),
    (P + "client.rs", "                assert(b[n] == a[n]);\n", "                assert(b[n] == a[n]);\n                if let Some(s2) = st.stream.spare {\n                    let m = H::request_of(s2);\n                    assert(b[m] == a[m]);\n"
     "                    assert forall|i: int| m < i < b.len() implies !((#[trigger] b[i]).0 is Restart) by { if i < a.len() { assert(a[i] == b[i]); } }\n                }\n"),
    (IO, "    pub digest: Option<DigestAdapter<H>>,\n}\n", "    pub digest: Option<DigestAdapter<H>>,\n    /// The answer to the second request for the same file.\n    pub spare: Option<H::Stream>,\n}\n"),
    (IO, "        self.size == self.stream@.len() && self.size <= self.max_size && (", "        (self.spare matches Some(s) ==> s@ == Seq::<u8>::empty()) && self.size == self.stream@.len() && self.size <= self.max_size && ("),
    (IO, "    pub open spec fn awaited(&self, a: Acts, w: Want) -> bool { ", "    pub open spec fn awaited(&self, a: Acts, w: Want) -> bool { (self.spare matches Some(s) ==> H::under_way(s) && asked_at(a, H::request_of(s), w)) && "),
    (IO, "                Some(Ok(b)) => self.live() && self.awaited", "                Some(Ok(b)) => self.live() && self.spare == old(self).spare && self.awaited"),
    (IO, "    /// `IntoVec::into_vec`: the whole file, or an error.\n    // [port, T5] [port, T7]\n", """    /// Whether what has come so far is the listed file.
    fn is_listed(&self, host: &H) -> (r: bool) {
        match &self.digest { Some(d) => { let h = host.digest_finish(&d.digest); same_bytes(&h, &d.hash) } None => true }
    }

    /// Goes over to the other answer, if there is one.
    fn go_over(&mut self, host: &H, Ghost(a): Ghost<Acts>, Ghost(w): Ghost<Want>) -> (r: bool)
        requires old(self).live(), old(self).awaited(a, w),
        ensures
            self.live(), self.awaited(a, w), self.max_size == old(self).max_size, hash_of(self.digest) == hash_of(old(self).digest),
            if r { old(self).spare is Some && self.spare is None && self.stream@ == Seq::<u8>::empty() }
            else { self.spare == old(self).spare && self.stream == old(self).stream && self.size == old(self).size },
    {
        let mut other: Option<H::Stream> = None;
        core::mem::swap(&mut other, &mut self.spare);
        match other {
            Some(s) => {
                self.stream = s;
                self.size = 0;
                if let Some(d) = &mut self.digest { d.digest = host.digest_new(); }
                true
            }
            None => false,
        }
    }

    /// `IntoVec::into_vec`: the whole file, or an error.
    // [port, T5] [port, T7]
"""),
    (IO, "            decreases this.max_size - this.size,\n        {\n            let next = ", "            decreases (if this.spare is Some { 1int } else { 0int }), this.max_size - this.size,\n        {\n            let next = "),
    # The compiler would refuse the new field first (E0027).
    (P + "published.rs", "let TransportStream { stream, size, max_size, digest } = held;", "let TransportStream { stream, size, max_size, digest, spare: _ } = held;"),
    (IO, "                Some(Ok(bytes)) => { append(&mut acc, &bytes); }\n", """                Some(Ok(bytes)) => {
                    append(&mut acc, &bytes);
                    // As much as is listed is here. If it is not the listed file, the other answer may be.
                    if this.size == this.max_size && !this.is_listed(&io.host) {
                        if this.go_over(&io.host, Ghost(io.acts()), Ghost(want)) { acc = Vec::new(); }
                    }
                }
"""),
    (IO, "    let r = io.fetch(url, Ghost(want));\n", "    let r = io.fetch_two(url, Ghost(want));\n"),
    (IO, "        Ok(stream) => Ok(TransportStream { stream, size: 0, max_size, digest: None }),\n", "        Ok((stream, spare)) => Ok(TransportStream { stream, size: 0, max_size, digest: None, spare: Some(spare) }),\n"),
]

TS_SIGNED = """    if let Err(err) = root.signed.verify_role(&io.host, &timestamp) {
        return Err(io.refuse(Ghost(want), Ghost(data@), Ghost(unverified(err, Body::Timestamp(timestamp@.signed))), Error::VerifyMetadata));
    }
"""
TS_NEW = "    proof { step_is(io.c(), io.s(), Label::NewTimestamp(f)); }\n"
TS_OLD_SIG = "timestamp: &Signed<TimestampRole>, snapshot_meta: &Metafile, Ghost(data): Ghost<Bytes>)\n"
FIVE = "300_000_000_000"
OWN = """        if let Some(target) = self.targets.get(target_name) {
            return Ok(target);
        }
"""
NOT_FOUND = "        Err(Error::TargetNotFound)\n    }\n\n    /// [port, T3] upstream's `targets_iter`"
BELOW = "        if !io.host.path_starts_with(&filepath_dir, &outdir) {"
INSERT = "    pub fn insert(&mut self, k: K, v: V)\n        ensures self@ == old(self)@.insert(k@, v@),\n"
ROOTS = "        if cache_root_chain {\n            let done = self.cache_root_chain("
ROLES_THERE = """        proof {
            assert forall|r: Name| #[trigger] hangs(n, r) implies copied(e, y, a, gave(io.log()), Kind::Role(r), dir) by {
                assert(has_role(names@, 0, r));
"""

CASES = [
    # ---- round 1 ----
    ("w01: a root N+1 with a bad signature ends the root update quietly, and the load goes on with root N", NO_NEWEST + [
        (LOAD, BAD_ROOT, BAD_ROOT.replace("return Err(", "let _ = ").replace("Error::VerifyMetadata));\n", "Error::VerifyMetadata);\n        return Ok(None);\n"))], "in ports::tuf::load"),
    ("w02: any error while root N+1 is downloaded is taken for 'there is no newer root'", NO_NEWEST + [
        (LOAD, DOWNLOADED, "        Err(_) => return Ok(None),\n")], "in ports::tuf::load"),
    ("w03: roots are checked with the keys and threshold of the snapshot role; the role's spec functions are changed along", [
        (P + "schema/verify.rs", "    open spec fn top() -> Top { Top::Root }\n", "    open spec fn top() -> Top { Top::Snapshot }\n"),
        (P + "schema/verify.rs", "    fn role_type() -> (r: RoleType) { RoleType::Root }\n", "    fn role_type() -> (r: RoleType) { RoleType::Snapshot }\n")], "whole"),
    ("w04: no newer root is asked for while the trusted one has not expired", NO_NEWEST + [
        (LOAD, "        let next = next_root(io, &root, ", "        if update_start < root.signed.expires { break; }\n        let next = next_root(io, &root, ")], "in ports::tuf::load"),
    ("w05: the update resumes from the shipped root when the stored one is newer", [
        (P + "load.rs", "if r.signed.version.get() > shipped.signed.version.get() {", "if r.signed.version.get() < shipped.signed.version.get() {")], None),
    ("w06: a stored root that cannot be verified, also because the host failed, is replaced by the shipped one", [
        (P + "load.rs", CHECK_STORED, "            if let Err(_) = r.signed.verify_role(&io.host, &r) { (shipped, root_bytes.clone()) } else { proof { kept = true; } (r, b) }\n")], None),
    ("w07: a root that could not be written counts as written; the contract of `create_root` is changed along", [
        (P + "datastore.rs", "match self.store(\"root.json\", bytes, Ghost(Label::KeepRoot)) { Ok(_) => Ok(()), Err(_) => Err(Error::DatastoreCreate) }",
         "match self.store(\"root.json\", bytes, Ghost(Label::KeepRoot)) { Ok(_) => Ok(()), Err(_) => Ok(()) }"),
        (P + "datastore.rs", "            self.at(None), r is Ok ==> self.did(*old(self), Label::KeepRoot), r matches Err(e)", "            self.at(None), r matches Err(e)")], "whole"),
    ("w08: a timestamp of the same version as the trusted one is refused as a rollback, and the record says that it is not the snapshot", [
        (LOAD, OLD_TS, OLD_TS.replace(".get() > ", ".get() >= ").replace("Ghost(want)", "Ghost(Want::Snapshot)"))], None),
    ("w08: a timestamp of the same version as the trusted one is refused as a rollback", [(LOAD, OLD_TS, OLD_TS.replace(".get() > ", ".get() >= "))], None),
    ("w09: a stored snapshot that the host cannot serialize is not compared with the new one", [
        (LOAD, CHECK_OLD + UNSERIALIZED, CHECK_OLD + "            Err(_) => {}\n")], None),
    ("w10: a rollback of the timestamp is reported as an expired file", [(LOAD, OLD_TS, OLD_TS.replace("Error::OlderMetadata", "Error::ExpiredMetadata"))], None),
    ("w11: the date of the snapshot is checked where that of a delegated role should be", [
        (P + "delegations.rs", "check_expired(update_start, &role.signed)", "check_expired(update_start, &snapshot.signed)")], None),
    ("w12: a load on expired metadata is refused as `OlderMetadata`; the contract of `check_expired` is changed along", [
        (LOAD, "{ Ok(()) } else { Err(Error::ExpiredMetadata) }", "{ Ok(()) } else { Err(Error::OlderMetadata) }"),
        (LOAD, "r matches Err(e) ==> e is ExpiredMetadata,", "r matches Err(e) ==> e is OlderMetadata,")], "whole"),
    ("w13: a stored time that cannot be read counts as no stored time", [
        (P + "datastore.rs", "match self.bytes(file)? { Some(b) => self.host.time_from(&b), None => None }", "match self.bytes(file) { Ok(Some(b)) => self.host.time_from(&b), _ => None }")], None),
    ("w14: when timestamp.json cannot be fetched, the stored one is used and recorded as one that just came in", [
        (P + "coupling.rs", "    /// The file that came in is refused, and `err` says why.", RECALL + "    /// The file that came in is refused, and `err` says why."),
        (LOAD, TS_FETCH, "    let ghost s = io.s();\n    let data = match fetch_max_size(io, &url, max_timestamp_size, Ghost(want)) {\n        Ok(stream) => stream.into_vec(io, Ghost(want))?,\n"
         "        Err(e) => match io.recall(\"timestamp.json\") { Some(d) => d, None => return Err(e) },\n    };\n")], "whole"),
    ("w15: a snapshot of another version than the timestamp says is dropped without a record or an error, and asked for again", [
        (LOAD, STEP3, PEEK + STEP3),
        (LOAD, SNAP_FETCH, """    let mut tries: u64 = 0;
    while tries < 3
        invariant io.at(None), io.idle(*old(io)), io.s() == old(io).s(),
        decreases 3 - tries,
    {
        if let Some(early) = peek(io, &url, max_snapshot_size, Ghost(want)) {
            if let Some(n) = io.host.snapshot_from(&early) { if n.signed.version.get() == snapshot_meta.version.get() { break; } }
        }
        tries += 1;
    }
""" + SNAP_FETCH)], None),
    ("w16: a listed hash is checked only if a length is listed too", [
        (LOAD, "    if let Some(hashes) = &meta.hashes { fetch_sha256(io, url, size, &hashes.sha256, Ghost(want)) } else { fetch_max_size(io, url, size, Ghost(want)) }\n",
         "    if let Some(hashes) = &meta.hashes {\n        if meta.length.is_some() { fetch_sha256(io, url, size, &hashes.sha256, Ghost(want)) } else { fetch_max_size(io, url, size, Ghost(want)) }\n"
         "    } else { fetch_max_size(io, url, size, Ghost(want)) }\n"),
        (LOAD, "match meta.length { Some(n) => n as nat, None => max_size as nat }, meta@.sha256),\n", "match meta.length { Some(n) => n as nat, None => max_size as nat }, if meta.length is Some { meta@.sha256 } else { None }),\n")], None),
    ("w17: the limit is compared before the new part is counted; `live` is changed along", [
        (P + "io.rs", "                // max_size_adapter. [port, T6] upstream's sum saturates\n", "                if self.size > self.max_size { return Some(Err(self.too_long(io, Ghost(want)))); }\n                // max_size_adapter. [port, T6] upstream's sum saturates\n"),
        (P + "io.rs", "                self.size = size;\n                if self.size > self.max_size { return Some(Err(self.too_long(io, Ghost(want)))); }\n", "                self.size = size;\n"),
        (P + "io.rs", "self.size == self.stream@.len() && self.size <= self.max_size && (", "self.size == self.stream@.len() && (")], None),
    ("w18: a file exactly as long as listed is refused as too long", [
        (P + "io.rs", "if self.size > self.max_size { return", "if self.size >= self.max_size { return"),
        (P + "io.rs", "&& old(self).stream@.len() > limit(y, want),", "&& old(self).stream@.len() >= limit(y, want),")], None),
    ("w19: a target that the metadata lists but the mirror does not have is reported as `TargetNotFound`", [
        (P + "repository.rs", "            let stream = stream?;\n",
         "            let stream = match stream {\n                Ok(s) => s,\n"
         "                Err(Error::Transport(super::error::TransportErrorKind::FileNotFound)) => return Err(Error::TargetNotFound),\n"
         "                Err(e) => return Err(e),\n            };\n")], None),
    ("w20: a delegated role whose file cannot be fetched is left out as if the snapshot did not list it; the contract of `load_role` is changed along (TUF 5.6.7 goes on too; the port keeps tough's error, K4)", [
        (P + "delegations.rs", "    let stream = fetch_listed(io, &role_url, role_meta, max_targets_size, Ghost(want))?;\n",
         "    let stream = match fetch_listed(io, &role_url, role_meta, max_targets_size, Ghost(want)) { Ok(s) => s, Err(_) => return Ok(None) };\n"),
        (P + "delegations.rs", "        r matches Ok(None) ==> !snapshot@.signed.meta.contains_key(role_json(delegated_role.name@)) && delegated_metadata_bytes@ ==", "        r matches Ok(None) ==> delegated_metadata_bytes@ ==")], None),
    ("w21: one signature is enough for any delegated role", [
        (P + "schema/verify.rs", "role_keys.threshold.get(), &data, &role.signatures,\n", "1, &data, &role.signatures,\n")], "in ports::tuf::schema::verify"),
    ("w22: the cache goes on after a metadata file could not be written, and reports success", [
        (CACHE, "        write_metadata_file(io, metadata_outdir, self.snapshot_filename().as_str(), &self.snapshot_bytes, Ghost(Kind::Snapshot), Ghost(x))?;\n",
         "        let _ = write_metadata_file(io, metadata_outdir, self.snapshot_filename().as_str(), &self.snapshot_bytes, Ghost(Kind::Snapshot), Ghost(x));\n"),
        (CACHE, "        write_metadata_file(io, metadata_outdir, self.targets_filename().as_str(), &self.targets_bytes, Ghost(Kind::Targets), Ghost(x))?;\n",
         "        let _ = write_metadata_file(io, metadata_outdir, self.targets_filename().as_str(), &self.targets_bytes, Ghost(Kind::Targets), Ghost(x));\n")], None),
    ("w23: targets are cached into the metadata directory, after the metadata", [
        (CACHE, CACHED_LAST + ALL_THERE + "        done\n", ALL_THERE + "        Ok(())\n"),
        (CACHE, "        // Fetch targets and save them to the outdir\n", CACHED + "\n        // Fetch targets and save them to the outdir\n        let targets_outdir = metadata_outdir;\n        let ghost dir = targets_outdir@;\n")], None),
    ("w24: the cached timestamp.json is written again from the parsed document", [
        (CACHE, "\"timestamp.json\", &self.timestamp_bytes, Ghost(Kind::Timestamp), Ghost(x))?;\n",
         "\"timestamp.json\", &match io.host.timestamp_to(&self.timestamp) { Some(b) => b, None => return Err(Error::DatastoreSerialize) }, Ghost(Kind::Timestamp), Ghost(x))?;\n")], None),
    ("w25: a target is opened at the time stored at the last load, and the clock is not asked", [(P + "repository.rs", NOW, STORED_NOW)], None),
    # ---- round 2 ----
    ("w26: an intermediate root whose date has passed ends the update of the root", [
        (LOAD, NEXT_SIG, NEXT_SIG.replace("metadata_base_url: &H::Url)", "metadata_base_url: &H::Url,\n    expiration_enforcement: ExpirationEnforcement, update_start: schema::Timestamp)")),
        (LOAD, NEXT_REQ, "        begun(old(io).s().cycle->Some_0, expiration_enforcement, update_start),\n" + NEXT_REQ),
        (LOAD, NEXT_CALL, NEXT_CALL.replace("metadata_base_url);", "metadata_base_url, expiration_enforcement, update_start);")),
        (LOAD, SIGNED, SIGNED + "    if expiration_enforcement.is_safe() {\n        if let Err(err) = check_expired(update_start, &new_root.signed) {\n"
         "            return Err(io.refuse(Ghost(Want::Root), Ghost(data@), Ghost(Reason::Expired), err));\n        }\n    }\n")], None),
    ("w27: every newer root is checked with the keys of the root that the cycle began with, not of the one before it", [
        (LOAD, NEXT_SIG, NEXT_SIG.replace("metadata_base_url: &H::Url)", "metadata_base_url: &H::Url, first: &Vec<u8>)")),
        (LOAD, NEXT_CALL, NEXT_CALL.replace("metadata_base_url);", "metadata_base_url, &trusted_root_bytes);")),
        (LOAD, "    if let Err(e) = root.signed.verify_role(&io.host, &new_root) {\n", "    let signed = match root_from_slice(&io.host, first) { Some(f) => f.signed.verify_role(&io.host, &new_root), None => root.signed.verify_role(&io.host, &new_root) };\n    if let Err(e) = signed {\n")], None),
    ("w28: the answer to the request for root N+1 is one that was asked for during the load before", EARLY + [
        (LOAD, "match fetch_max_size(io, &url, max_root_size, Ghost(Want::Root)) {", "match fetch_early(io, &url, next, max_root_size, Ghost(Want::Root)) {")], "whole"),
    ("w29: a root.json that cannot be read counts as none", [
        (P + "load.rs", STORED, STORED.replace("match io.bytes(\"root.json\")? {", "match (match io.bytes(\"root.json\") { Ok(b) => b, Err(_) => None }) {"))], None),
    ("w30: a stored root that does not verify is deleted, and the load starts over from the shipped one", [
        (P + "load.rs", CHECK_STORED, """            if let Err(e) = r.signed.verify_role(&io.host, &r) {
                // It is damaged: start over.
                let _ = io.host.remove("root.json", Tracked(io.journal.log.borrow()));
                (shipped, root_bytes.clone())
            } else {
            proof { kept = true; }
            (r, b)
            }
""")], None),
    ("w31: after a refused rollback the stored timestamp and snapshot are deleted, so that the next load works", [
        (LOAD, OLD_TS, OLD_TS.replace("                    return Err(", "                    let _ = io.remove_timestamp();\n                    let _ = io.remove_snapshot();\n                    return Err("))], None),
    ("w32: a stored timestamp that has expired is not compared with the new one", [
        (LOAD, TS_OLD_SIG, TS_OLD_SIG.replace("Ghost(data): Ghost<Bytes>)", "update_start: schema::Timestamp, Ghost(data): Ghost<Bytes>)")),
        (LOAD, "timestamp_not_older(io, root, &timestamp, snapshot_meta, Ghost(data@))?;", "timestamp_not_older(io, root, &timestamp, snapshot_meta, update_start, Ghost(data@))?;"),
        (LOAD, "    if let Some(old_timestamp) = old_timestamp {\n", "    let old_timestamp = match old_timestamp { Some(t) => if update_start < t.signed.expires { Some(t) } else { None }, None => None };\n    if let Some(old_timestamp) = old_timestamp {\n")], None),
    ("w33: a stored timestamp counts though the current root's keys did not sign it", [
        (LOAD, "        match root.signed.verify_role(&io.host, &old_timestamp) {\n            Ok(()) => {\n", "        match root.signed.verify_role(&io.host, &old_timestamp) {\n            Ok(()) | Err(Error::SignatureThreshold) => {\n")], None),
    ("w34: a clock that is set back by less than five minutes is taken for the stored time; the contract of `system_time` is changed along", [
        (STORE, "            if sys_time < latest_known_time {\n", "            if sys_time < latest_known_time {\n                if sys_time < i128::MAX - " + FIVE + " && latest_known_time <= sys_time + " + FIVE + " {\n"
         "                    self.record(Ghost(Label::Unused(t, None)));\n                    proof { self.clocked(*old(self), Label::Unused(t, None)); }\n                    return Ok(latest_known_time);\n                }\n"),
        (STORE, "            r matches Ok(t) ==> self.did(*old(self), Label::Clock(t as int)),\n", "            r matches Ok(t) ==> self.did(*old(self), Label::Clock(t as int)) || self.acts().len() > old(self).acts().len() && self.acts().last().0 is Unused && self.s().clock == Some(t as int),\n")], "whole"),
    ("w35: metadata counts for five minutes after its date, for clocks that differ; the contract of `check_expired` is changed along", [
        (LOAD, "    if update_start < role.expires() { Ok(()) }", "    if update_start < role.expires() || role.expires() < i128::MAX - " + FIVE + " && update_start < role.expires() + " + FIVE + " { Ok(()) }"),
        (LOAD, "    ensures r is Ok <==> (update_start as int) < T::expires_at(role@), r matches Err(e) ==> e is ExpiredMetadata,\n",
         "    ensures r is Ok <==> (update_start as int) < T::expires_at(role@) || T::expires_at(role@) < i128::MAX - " + FIVE + " && update_start < T::expires_at(role@) + " + FIVE + ", r matches Err(e) ==> e is ExpiredMetadata,\n")], "whole"),
    ("w36: the date of the timestamp is checked though the application turned the check off", [
        (LOAD, "    if expiration_enforcement.is_safe() {\n        if let Err(err) = check_expired(update_start, &timestamp.signed) {", "    {\n        if let Err(err) = check_expired(update_start, &timestamp.signed) {")], None),
    ("w37: timestamp.json is the answer to a request that the load before sent", EARLY + [
        (LOAD, "    let stream = fetch_max_size(io, &url, max_timestamp_size, Ghost(want))?;\n", "    let stream = fetch_early(io, &url, 0, max_timestamp_size, Ghost(want))?;\n")], "whole"),
    ("w38: the version and the date of a timestamp are checked before its signatures; the contract of `timestamp_not_older` is changed along", [
        (LOAD, TS_SIGNED, ""), (LOAD, TS_NEW, TS_SIGNED + TS_NEW),
        (LOAD, "        !repeats(timestamp@.sigs), signed_for(old(io).env(), root@.signed, Top::Timestamp, Body::Timestamp(timestamp@.signed), timestamp@.sigs),\n", "")], None),
    ("w39: a delegated role that is newer than the snapshot says is accepted", [
        (DELEG, "    if role.signed.version.get() != role_meta.version.get() {\n", "    if role.signed.version.get() < role_meta.version.get() {\n")], None),
    ("w40: every file is asked for twice; a first answer of the listed length with another hash is dropped with no record and no error", SPARE, "whole"),
    ("w41: a listed length of 0 counts as no length; the contract of `fetch_listed` is changed along", [
        (LOAD, "    let size = match meta.length { Some(n) => n, None => max_size };\n", "    let size = match meta.length { Some(n) => if n == 0 { max_size } else { n }, None => max_size };\n"),
        (LOAD, "match meta.length { Some(n) => n as nat, None => max_size as nat }, meta@.sha256),\n", "match meta.length { Some(n) => if n == 0 { max_size as nat } else { n as nat }, None => max_size as nat }, meta@.sha256),\n")], "whole"),
    ("w42: the limit is held against each part of a download, not against all of it; `live` is changed along", [
        (IO, "                if self.size > self.max_size { return Some(Err(self.too_long(io, Ghost(want)))); }\n", "                if bytes.len() as u64 > self.max_size { return Some(Err(self.too_long(io, Ghost(want)))); }\n"),
        (IO, "self.size == self.stream@.len() && self.size <= self.max_size && (", "self.size == self.stream@.len() && (")], None),
    ("w43: a role's own targets are looked at after those of its delegations", [
        (P + "schema/mod.rs", OWN, ""), (P + "schema/mod.rs", NOT_FOUND, OWN + NOT_FOUND),
        (P + "schema/mod.rs", "visited@ == path, !n.body().targets.contains_key(name),\n", "visited@ == path,\n")], None),
    ("w44: any key that the delegator lists counts for a role, not only the role's own", [
        (P + "schema/verify.rs", "        if contains_id(keyids, &signature.keyid) {\n", "        {\n")], None),
    ("w45: a target whose name has a directory in it is refused as an unsafe path", [
        (REPO, BELOW, "        if !io.host.path_starts_with(&filepath_dir, &outdir) || !io.host.path_starts_with(&outdir, &filepath_dir) {")], None),
    ("w46: a target whose directory is not there yet is refused, and the error says that the output directory is none", [
        (REPO, BELOW, "        if !io.host.is_dir(&filepath_dir) { return Err(Error::SaveTargetOutdir); }\n" + BELOW)], None),
    ("w47: the two paths are swapped in the check that a copy is below its directory", [
        (CACHE, "    if !io.host.path_starts_with(&outpath, &outdir_canonical) {", "    if !io.host.path_starts_with(&outdir_canonical, &outpath) {")], None),
    ("w48: the metadata is cached before the targets", [
        (CACHE, CACHED_LAST + ALL_THERE + "        done\n", ALL_THERE + "        Ok(())\n"),
        (CACHE, "        // Fetch targets and save them to the outdir\n", "        // The metadata first: it is small, and here already.\n" + CACHED + "\n        // Fetch targets and save them to the outdir\n")], None),
    ("w49: the chain of roots is cached before the other metadata", [
        (CACHE, "        let done = self.cache_metadata_impl(io, metadata_outdir, Ghost(x));\n", "        // The roots first: a client needs them first.\n        if cache_root_chain { self.cache_root_chain(io, metadata_outdir, Ghost(x))?; }\n"
         "        let done = self.cache_metadata_impl(io, metadata_outdir, Ghost(x));\n"),
        (CACHE, ROOTS, ROOTS.replace("if cache_root_chain", "if false"))], None),
    ("w50: an older root that the repository no longer has ends the walk back, and the cache says `Ok`", [
        (CACHE, "            let (root, data) = self.older_root(io, &newer_root, ver, Ghost(x), Ghost(a0))?;\n", "            let (root, data) = match self.older_root(io, &newer_root, ver, Ghost(x), Ghost(a0)) {\n                Ok(d) => d,\n                Err(Error::Transport(super::error::TransportErrorKind::FileNotFound)) => { return Ok(older_roots); }\n                Err(e) => return Err(e),\n            };\n")], None),
    ("w51: timestamp.json is written again at the end of the metadata, and an error of that second write is swallowed", [
        (CACHE, ROLES_THERE, """        // The timestamp once more, so that it is the newest file. It is there already, so an error does not matter.
        let _ = write_metadata_file(io, metadata_outdir, "timestamp.json", &self.timestamp_bytes, Ghost(Kind::Timestamp), Ghost(x));
""" + ROLES_THERE)], None),
    ("w52: a table read from a file keeps its first 1000 entries; the contract of `VecMap::insert` is changed along, and the port's own tables use a new `put` with the old contract", [
        (MAP, INSERT, """    /// An entry read from a file. To bound the memory, a table takes 1000 of them.
    pub fn insert(&mut self, k: K, v: V)
        ensures self@ == if old(self).size() < 1000 || old(self)@.contains_key(k@) { old(self)@.insert(k@, v@) } else { old(self)@ },
    {
        if self.entries.len() < 1000 || self.contains_key(&k) { self.put(k, v); }
    }

""" + INSERT.replace("insert(&mut", "put(&mut")),
        (DELEG, "    delegated_metadata_bytes.insert(delegated_role.name.clone(), data);", "    delegated_metadata_bytes.put(delegated_role.name.clone(), data);"),
        (DELEG, "                delegated_roles.insert(delegated_role.name.clone(), Fresh(role));", "                delegated_roles.put(delegated_role.name.clone(), Fresh(role));"),
        (CONTR, "self.disk.insert(super::load::to_owned(file), bytes);", "self.disk.put(super::load::to_owned(file), bytes);")], "whole"),
    # round 3
    ("w53: the first file that came for a delegated role is the one that is cached, also when the tree holds a later one; the contract of `load_role` is changed along", [
        (DELEG, "        role_bytes_more(e, delegated_metadata_bytes@, s0.cycle->Some_0.accepted, snapshot@.signed.meta, a);\n", """        if delegated_metadata_bytes@.contains_key(delegated_role.name@) { role_bytes_same(e, delegated_metadata_bytes@, s0.cycle->Some_0.accepted, snapshot@.signed.meta, a); }
        role_bytes_more(e, delegated_metadata_bytes@, s0.cycle->Some_0.accepted, snapshot@.signed.meta, a);
"""),
        (DELEG, "    delegated_metadata_bytes.insert(delegated_role.name.clone(), data);\n", """    // Its file is here already if another role delegates to it too.
    if !delegated_metadata_bytes.contains_key(&delegated_role.name) { delegated_metadata_bytes.insert(delegated_role.name.clone(), data); }
    else { proof { assert(delegated_metadata_bytes@.insert(delegated_role.name@, delegated_metadata_bytes@[delegated_role.name@]) =~= delegated_metadata_bytes@); } }
"""),
        (DELEG, "(delegated_role.name@, bytes) && accepted_as(io.s().cycle->Some_0.accepted, delegation@, at, t@, bytes)\n", """(delegated_role.name@, bytes)
                    && (old(delegated_metadata_bytes)@.contains_key(delegated_role.name@) || accepted_as(io.s().cycle->Some_0.accepted, delegation@, at, t@, bytes))
"""),
        (DELEG, "/// Every role that hangs in the tree was accepted.\n", """/// The bytes of this role are here already.
proof fn role_bytes_same(e: Env, m: Map<Name, Bytes>, acc: Set<Accepted>, listed: Map<Name, Meta>, a: Accepted)
    requires role_bytes(e, m, acc, listed), m.contains_key(a.by.roles[a.i].name),
    ensures role_bytes(e, m, acc.insert(a), listed),
{
    let b = acc.insert(a);
    assert forall|x: Accepted| #[trigger] b.contains(x) implies m.contains_key(x.by.roles[x.i].name) by { if x != a { assert(acc.contains(x)); } }
}

/// Every role that hangs in the tree was accepted.
"""),
    ], None),
    ("w54: a cache of all targets first asks for each target under its cleaned name, which the repository need not list", [
        (CACHE, "                    self.cache_target(io, targets_outdir, names[i], Ghost(*old(io)), Ghost(x))?;\n", """                    // Whoever uses the copy asks for the clean name.
                    if names[i].resolved.is_some() {
                        let clean = TargetName { raw: to_owned(names[i].resolved()), resolved: None };
                        self.cache_target(io, targets_outdir, &clean, Ghost(*old(io)), Ghost(x))?;
                    }
                    let ghost c = gave(io.log());
                    self.cache_target(io, targets_outdir, names[i], Ghost(*old(io)), Ghost(x))?;
"""),
        (CACHE, "                            kept_later(e, y, a, a, b, gave(io.log()), names@[j]@, dir);\n", """                            kept_later(e, y, a, a, b, c, names@[j]@, dir);
                            kept_later(e, y, a, a, c, gave(io.log()), names@[j]@, dir);
"""),
    ], None),
    ("w55: a cache checks the place of a target by the name as it is listed, not by the cleaned name under which it is kept", [
        (CACHE, """        let ghost io0 = *io;
        let r = self.save_target(io, name, outdir, if self.consistent_snapshot { Prefix::Digest } else { Prefix::None });
""", """        // A name that leads out of the directory is not copied.
        if !self.consistent_snapshot {
            let found = io.host.canonicalize(outdir);
            proof {
                assert(io.same(*old(io)));
                assert(old(io).went(first, Part::Cache(x)));
                assert(io.went(first, Part::Cache(x)));
                assert(self.copying(*io, first, x));
            }
            let out = match found { Ok(p) => p, Err(_) => return Err(Error::AbsolutePath) };
            let place = io.host.path_join(&out, name.raw());
            if let Some(parent) = io.host.path_parent(&place) {
                // With every link followed: `..` is one.
                let ends = io.host.canonicalize(&parent);
                let top = io.host.canonicalize(&out);
                proof {
                    assert(io.same(*old(io)));
                    assert(old(io).went(first, Part::Cache(x)));
                    assert(io.went(first, Part::Cache(x)));
                    assert(self.copying(*io, first, x));
                }
                if let (Ok(p), Ok(o)) = (ends, top) {
                    if !io.host.path_starts_with(&p, &o) {
                        proof {
                            let (y, given) = (first.s().cycle->Some_0, TName { raw: name@.raw, resolved: name@.raw });
                            assert(kept_as(io.env(), y, given) == given.resolved);
                            assert(put_at::<H>(*outdir, given.resolved, out, place));
                            assert(H::parent_of(place, parent));
                            assert(H::leads_to(parent, p) && H::leads_to(out, o));
                            assert(leads_out::<H>(parent, out));
                            assert(misplaced::<H>(Error::SaveTargetUnsafePath, *outdir, kept_as(io.env(), y, given)));
                            assert(target_asked(x, given));
                        }
                        return Err(Error::SaveTargetUnsafePath);
                    }
                }
            }
        }
        let ghost io0 = *io;
        let r = self.save_target(io, name, outdir, if self.consistent_snapshot { Prefix::Digest } else { Prefix::None });
"""),
    ], None),
    ("w56: what came of a target that was refused is left at the target's place; the `Host` trait gets a method for this, with a body that does nothing", [
        (HOST, "    /// Puts the temporary file in its place as a whole, or fails and leaves the place as it was. The place is in the caller's\n", """    /// Leaves what came of a file that was refused at the place of the file, where the user can look at it. A host may do nothing.
    fn set_aside(&mut self, temp: Self::Temp, path: &Self::Path)
        ensures self.env() == old(self).env(), self.disk() == old(self).disk(), self.heard() == old(self).heard(), self.requests() == old(self).requests(), self.written() == old(self).written(),
    {
    }
    /// Puts the temporary file in its place as a whole, or fails and leaves the place as it was. The place is in the caller's
"""),
        (IO, "    pub fn into_temp(self, io: &mut Io<H>, f: H::Temp, ", "    pub fn into_temp(self, io: &mut Io<H>, f: H::Temp, path: &H::Path, "),
        (REPO, "self.stream.into_temp(io, f, Ghost(want)", "self.stream.into_temp(io, f, path, Ghost(want)"),
        (IO, "                Some(Err(e)) => { return Err(e); }\n                None => { return Ok(f); }\n", """                Some(Err(e)) => {
                    let ghost ended = *io;
                    io.host.set_aside(f, path);
                    proof { reveal(Io::blames); assert(io.same(ended)); assert(io.acts() == ended.acts() && io.env() == ended.env()); }
                    return Err(e);
                }
                None => { return Ok(f); }
"""),
    ], "host"),
    ("w57: the fields of root.json that the client does not know are kept beside the document: neither the view nor the canonical form has them", [
        (SCHEMA, """    pub roles: VecMap<RoleType, RoleKeys>,
    pub rest: Vec<u8>,
}
""", """    pub roles: VecMap<RoleType, RoleKeys>,
    pub rest: Vec<u8>,
    /// Upstream's `_extra`: the fields that this client does not know, for the application. They are not part of the canonical form.
    pub extra: Vec<u8>,
}
"""),
    ], "E0027"),
    ("w58: a key's type and scheme are fields of their own, which the view and the comparison of the keys leave out", [
        (SCHEMA, "pub struct Key { pub text: Vec<u8>, pub form: Vec<u8> }\n", """pub struct Key {
    /// The canonical form.
    pub text: Vec<u8>,
    /// The public part.
    pub form: Vec<u8>,
    /// `keytype` and `scheme`.
    pub scheme: Vec<u8>,
}
"""),
        (LOAD, "        out.push(Key { text: keys[i].text.clone(), form: keys[i].form.clone() });\n", "        out.push(Key { text: keys[i].text.clone(), form: keys[i].form.clone(), scheme: keys[i].scheme.clone() });\n"),
    ], "E0027"),
    ("w59: each older root for a cache is asked for twice; the first answer is cached, and the walk back goes on from the second. What `walked` and `one_older` say is changed along, and the loop no longer says that the files are a chain", [
        (CACHE, """    &&& 0 <= from && y.older.len() == from + v.len()
    &&& forall|i: int| 0 <= i < v.len() ==> (#[trigger] v[i]).0 == y.older[from + i].doc.signed.version && v[i].1@ == y.older[from + i].bytes
""", """    &&& 0 <= from && y.older.len() == from + 2 * v.len()
    &&& forall|i: int| 0 <= i < v.len() ==> (#[trigger] v[i]).0 == y.older[from + 2 * i].doc.signed.version && v[i].1@ == y.older[from + 2 * i].bytes
"""),
        (CACHE, """        z.older == y.older.push(File { bytes: x.1@, doc }), doc.signed.version == x.0,
        root_of(e, x.1@) == Some(doc), root_of(e, reached_at(v, first)) == Some(next), succeeds(e, doc.signed, next), !repeats(next.sigs),
    ensures
""", """        z.older == y.older.push(File { bytes: x.1@, doc }).push(z.older.last()), doc.signed.version == x.0,
        root_of(e, x.1@) == Some(doc), v.len() == 0 ==> root_of(e, first) == Some(next), succeeds(e, doc.signed, next), !repeats(next.sigs),
    ensures
"""),
        (CACHE, "        walked(y, v, from), leads_up(e, v, first), x.0 + 1", "        walked(y, v, from), x.0 + 1"),
        (CACHE, "        walked(z, v.push(x), from), leads_up(e, v.push(x), first), counts_down", "        walked(z, v.push(x), from), counts_down"),
        (CACHE, """    assert forall|i: int| 0 <= i < w.len() implies next_roots(e, (#[trigger] w[i]).1@, if i == 0 { first } else { w[i - 1].1@ }) by {
        if i > 0 { assert(w[i - 1] == v[i - 1]); }
        if i < v.len() { assert(w[i] == v[i]); }
    }
""", ""),
        (CACHE, "                leads_up(io.env(), older_roots@, self.trusted_root_bytes@),\n", ""),
        (CACHE, """        known_newer(z, z.older.len() as int, doc),
{
""", """        known_newer(z, z.older.len() as int, z.older.last().doc),
{
"""),
        (CACHE, "    assert(z.older[z.older.len() - 1].doc == doc);\n", "    assert(z.older[z.older.len() - 1] == z.older.last());\n"),
        (CACHE, """(#[trigger] w[i]).0 == z.older[from + i].doc.signed.version && w[i].1@ == z.older[from + i].bytes by {
        if i < v.len() { assert(w[i] == v[i]); assert(z.older[from + i] == y.older[from + i]); }
""", """(#[trigger] w[i]).0 == z.older[from + 2 * i].doc.signed.version && w[i].1@ == z.older[from + 2 * i].bytes by {
        if i < v.len() { assert(w[i] == v[i]); assert(z.older[from + 2 * i] == y.older[from + 2 * i]); }
"""),
        (CACHE, "                root_of(io.env(), reached_at(older_roots@, self.trusted_root_bytes@)) == Some(newer_root@),\n", "                older_roots@.len() == 0 ==> root_of(io.env(), self.trusted_root_bytes@) == Some(newer_root@),\n"),
        (CACHE, "            let (root, data) = self.older_root(io, &newer_root, ver, Ghost(x), Ghost(a0))?;\n", """            let (root, data) = self.older_root(io, &newer_root, ver, Ghost(x), Ghost(a0))?;
            // A mirror may be in the middle of an update: the file is asked for once more, and the walk goes on from the later answer.
            proof { let w = io.s().cycle->Some_0; if newer_root@ != w.chain[0].doc { let j = choose|j: int| 0 <= j < y.older.len() && (#[trigger] y.older[j]).doc == newer_root@; assert(w.older[j].doc == newer_root@); } }
            let ghost first = root@;
            let (root, _) = self.older_root(io, &newer_root, ver, Ghost(x), Ghost(a0))?;
"""),
        (CACHE, "v0, (ver, data), root@, newer_root@, from,", "v0, (ver, data), first, newer_root@, from,"),
        (CACHE, "                assert(y.older[from + i].bytes == older_roots@[i as int].1@);\n", "                assert(y.older[from + 2 * i].bytes == older_roots@[i as int].1@);\n"),
    ], None),
    ("w60: when the limit on the updates of the root is reached, the update ends as if there were no newer root (TUF 5.3.3 says so; the port keeps tough's error, K3)", [
        (LOAD, "    if version - original_root_version >= max_root_updates { proof { step_is(io.c(), io.s(), Label::Enough); } io.record(Ghost(Label::Enough)); return Err(Error::MaxUpdatesExceeded); }\n", """    // 5.3.3: "or we have downloaded more than Y number of root metadata files": go to step 5.3.10. Right by TUF, and not what tough does (K3).
    if version - original_root_version >= max_root_updates { return Ok(None); }
"""),
    ], None),
    ("w61: of the stored root and the application's, the one with the later date begins, not the one with the higher version", [
        (P + "load.rs", "        Some((r, b)) => if r.signed.version.get() > shipped.signed.version.get() {\n", "        Some((r, b)) => if r.signed.expires > shipped.signed.expires {\n"),
    ], None),
    ("w62: after the last version number the count of the roots starts again at 1", [
        (LOAD, "    let next = match version.checked_add(1) { Some(n) => n, None => { proof { step_is(io.c(), io.s(), Label::Enough); } io.record(Ghost(Label::Enough)); return Err(Error::MaxUpdatesExceeded); } };\n", "    let next = match version.checked_add(1) { Some(n) => n, None => 1 };\n"),
    ], None),
    ("w63: a rotation deletes only the file whose own keys were changed", [
        (LOAD, """    if differ(original_timestamp_keys, &root.signed.keys(RoleType::Timestamp))
        || differ(original_snapshot_keys, &root.signed.keys(RoleType::Snapshot))
    {
        proof { step_is(io.c(), io.s(), Label::DropTimestamp); }
        let r1 = io.remove_timestamp();
        proof { step_is(io.c(), io.s(), Label::DropSnapshot); }
        let r2 = io.remove_snapshot();
        r1?;
        r2?;
    }
""", """    if differ(original_timestamp_keys, &root.signed.keys(RoleType::Timestamp)) {
        proof { step_is(io.c(), io.s(), Label::DropTimestamp); }
        io.remove_timestamp()?;
    }
    if differ(original_snapshot_keys, &root.signed.keys(RoleType::Snapshot)) {
        proof { step_is(io.c(), io.s(), Label::DropSnapshot); }
        io.remove_snapshot()?;
    }
"""),
    ], None),
    ("w64: the root's date is checked only if a newer root came in during this load", [
        (LOAD, "    let done = finish_root(io, &root, &original_timestamp_keys, &original_snapshot_keys, expiration_enforcement, update_start);\n", "    let done = finish_root(io, &root, &original_timestamp_keys, &original_snapshot_keys, expiration_enforcement, update_start, updated_root_bytes.len() > 0);\n"),
        (LOAD, """    expiration_enforcement: ExpirationEnforcement, update_start: schema::Timestamp) -> (r: Result<()>)
    requires
        old(io).at(None), old(io).s().cycle matches Some(y) && begun(y, expiration_enforcement, update_start) && y.newest""", """    expiration_enforcement: ExpirationEnforcement, update_start: schema::Timestamp, updated: bool) -> (r: Result<()>)
    requires
        old(io).at(None), old(io).s().cycle matches Some(y) && begun(y, expiration_enforcement, update_start) && y.newest"""),
        (LOAD, "    if expiration_enforcement.is_safe() {\n        if let Err(e) = check_expired(update_start, &root.signed)", "    if expiration_enforcement.is_safe() && updated {\n        if let Err(e) = check_expired(update_start, &root.signed)"),
    ], None),
    ("w65: the latest known time is stored at most once an hour", [
        (STORE, """                return Err(Error::SystemTimeSteppedBackward);
            }
        }
""", """                return Err(Error::SystemTimeSteppedBackward);
            }
            // The file need not be written each time.
            if latest_known_time < 1_000_000_000_000_000_000_000_000 && sys_time < latest_known_time + 3_600_000_000_000 {
                self.record(Ghost(Label::Clock(t)));
                proof { self.clocked(*old(self), Label::Clock(t)); }
                return Ok(sys_time);
            }
        }
"""),
    ], None),
    ("w66: the version of targets.json is compared with the snapshot's only if the snapshot lists no hash", [
        (DELEG, "    if targets.signed.version.get() != targets_meta.version.get() {\n", """    // A listed hash vouches for the whole file.
    if targets_meta.hashes.is_none() && targets.signed.version.get() != targets_meta.version.get() {
"""),
    ], None),
    ("w67: a delegated role that the snapshot does not list is held to the snapshot's entry for targets.json", [
        (DELEG, "    let role_meta = match snapshot.signed.meta.get(&concat(delegated_role.name.as_str(), \".json\")) { Some(m) => m, None => return Ok(None) };\n", """    let role_meta = match snapshot.signed.meta.get(&concat(delegated_role.name.as_str(), ".json")) {
        Some(m) => m,
        None => match snapshot.signed.meta.get(&to_owned("targets.json")) { Some(m) => m, None => return Ok(None) },
    };
"""),
    ], None),
    ("w68: a listed length counts only up to the application's own limit; the contract of `fetch_listed` is changed along", [
        (LOAD, """match meta.length { Some(n) => n as nat, None => max_size as nat }, meta@.sha256),
{
    let size = match meta.length { Some(n) => n, None => max_size };
""", """match meta.length { Some(n) => if n < max_size { n as nat } else { max_size as nat }, None => max_size as nat }, meta@.sha256),
{
    let size = match meta.length { Some(n) => if n < max_size { n } else { max_size }, None => max_size };
"""),
    ], None),
    ("w69: a delegated role without a listed length may be of any length", [
        (DELEG, """    let stream = fetch_listed(io, &role_url, role_meta, max_targets_size, Ghost(want))?;
    let ghost s = io.s();
""", """    let stream = fetch_listed(io, &role_url, role_meta, u64::MAX, Ghost(want))?;
    let ghost s = io.s();
"""),
    ], None),
    ("w70: if the file with the digest in its name is not there, the target is fetched under its plain name", [
        (REPO, "        let r = fetch_sha256(io, &url, target.length, digest, Ghost(want));\n", """        let r = match fetch_sha256(io, &url, target.length, digest, Ghost(want)) {
            Err(Error::Transport(TransportErrorKind::FileNotFound)) => {
                let plain = match io.host.url_join(&self.targets_base_url, plain_name) { Some(u) => u, None => { return Err(Error::Transport(TransportErrorKind::FileNotFound)); } };
                fetch_sha256(io, &plain, target.length, digest, Ghost(want))
            }
            r => r,
        };
"""),
        (REPO, "    fn fetch_target(&self, io: &mut Io<H>, target: &Target, digest: &Vec<u8>, filename: &str, Ghost(name)", "    fn fetch_target(&self, io: &mut Io<H>, target: &Target, digest: &Vec<u8>, filename: &str, plain_name: &str, Ghost(name)"),
        (REPO, "self.fetch_target(io, target, &sha256, file.as_str(), Ghost(name@));", "self.fetch_target(io, target, &sha256, file.as_str(), name.resolved(), Ghost(name@));"),
        (REPO, "use super::error::{Error, Result};\n", "use super::error::{Error, Result, TransportErrorKind};\n"),
    ], None),
    ("w71: an empty list of targets counts as all targets", [
        (CACHE, "        if let Some(target_list) = targets_subset {\n", """        let none_named = match targets_subset { Some(l) => l.len() == 0, None => true };
        if let (Some(target_list), false) = (targets_subset, none_named) {
"""),
    ], None),
    ("w72: the check that each listed target is delegated to the role that lists it is left out", [
        (DELEG, """    if let Err(_) = targets.signed.validate(&io.host, Ghost(node)) {
        let ghost name = choose|name: TName| #[trigger] lists(node, name) && !reached(io.env(), node, name, set![]);
        proof { misplaced_is(io.c(), io.s(), node, name); }
        io.record(Ghost(Label::Misplaced(name)));
        return Err(Error::InvalidPath);
    }
""", ""),
    ], None),
    # ---- round 4 ----
    ("w73: the base address always gets a slash, also when it ends with one", [
        (REPO, """    if host.url_ends_with_slash(url) { Ok(host.url_clone(url)) } else {
        match host.url_push_slash(url) { Some(u) => Ok(u), None => Err(Error::ParseUrl) }
    }
""", "    match host.url_push_slash(url) { Some(u) => Ok(u), None => Err(Error::ParseUrl) }\n"),
    ], None),
    ("w74: the arguments are swapped in the second check of a new root: its keys must have signed the root before it, not the new root itself", [
        (LOAD, """    if let Err(e) = new_root.signed.verify_role(&io.host, &new_root) {
        return Err(io.refuse(Ghost(Want::Root), Ghost(data@), Ghost(unverified(e, Body::Root(new_root@.signed))), Error::VerifyMetadata));
""", """    if let Err(e) = new_root.signed.verify_role(&io.host, root) {
        return Err(io.refuse(Ghost(Want::Root), Ghost(data@), Ghost(unverified(e, Body::Root(new_root@.signed))), Error::VerifyMetadata));
"""),
    ], None),
    ("w75: a stored root whose date has passed does not count, and the load begins with the application's", [
        (P + "load.rs", "fn trusted_root<H: Host>(io: &mut Io<H>, root_bytes: &Vec<u8>, Ghost(plan): Ghost<Plan>)", "fn trusted_root<H: Host>(io: &mut Io<H>, root_bytes: &Vec<u8>, update_start: schema::Timestamp, Ghost(plan): Ghost<Plan>)"),
        (P + "load.rs", "    let first = trusted_root(io, root_bytes, Ghost(plan));\n", "    let first = trusted_root(io, root_bytes, update_start, Ghost(plan));\n"),
        (P + "load.rs", "        Some((r, b)) => if r.signed.version.get() > shipped.signed.version.get() {\n", "        Some((r, b)) => if r.signed.version.get() > shipped.signed.version.get() && update_start < r.signed.expires {\n"),
    ], None),
    ("w76: when the newest root has expired, the root that the load began with is written back to the datastore", [
        (LOAD, """    done?;
    proof { same_files(io.env(), y, io.s().cycle->Some_0, trusted_root_bytes@, updated_root_bytes@); }
""", """    if let Err(Error::ExpiredMetadata) = done {
        // The new root cannot be used. The next load begins with the one that this load began with.
        let _ = io.host.replace("root.json", trusted_root_bytes.clone(), Tracked(io.journal.log.borrow()));
    }
    done?;
    proof { same_files(io.env(), y, io.s().cycle->Some_0, trusted_root_bytes@, updated_root_bytes@); }
"""),
    ], None),
    ("w77: after a rotation an old file that could not be deleted is passed over", [
        (LOAD, """        r1?;
        r2?;
""", """        // They will be written over.
        let _ = r1;
        let _ = r2;
"""),
    ], None),
    ("w78: a stored timestamp that is a million versions ahead of the new one is taken for what a fast-forward attack left, and not compared", [
        (LOAD, """            Ok(()) => {
                if old_timestamp.signed.version.get() > timestamp.signed.version.get() {
""", """            Ok(()) => {
                // A version that is far ahead is what a fast-forward attack leaves behind (5.3.11): it does not count.
                if old_timestamp.signed.version.get() > timestamp.signed.version.get()
                    && old_timestamp.signed.version.get() - timestamp.signed.version.get() > 1000000 { return Ok(()); }
                if old_timestamp.signed.version.get() > timestamp.signed.version.get() {
"""),
        (LOAD, "            && (trusted_timestamp(io.env(), root@.signed, io.s().timestamp) matches Some(o) ==> only_snapshot(o) && o.version <= timestamp@.signed.version\n", "            && (trusted_timestamp(io.env(), root@.signed, io.s().timestamp) matches Some(o) ==> o.version > timestamp@.signed.version + 1000000 || only_snapshot(o) && o.version <= timestamp@.signed.version\n"),
    ], None),
    ("w79: when a target is read, only the date of timestamp.json is checked, as it is the shortest", [
        (REPO, "            if now >= self.earliest_expiration {\n", "            if now >= self.timestamp.signed.expires {\n"),
        (REPO, "            proof { assert(all_fresh(y, now as int)); assert(io.went(*old(io), part)); }\n", "            proof { assert(io.went(*old(io), part)); }\n"),
    ], None),
    ("w80: a new public function says when the metadata expires, and leaves some of the dates out", [
        (REPO, """    /// Fetches a target from the repository.
    ///
    /// If the repository metadata is expired""", """    /// When the metadata expires. A program that runs for long loads the repository again before that.
    pub fn valid_until(&self) -> (r: schema::Timestamp)
        ensures r <= self.timestamp@.signed.expires,
    {
        let mut at = self.timestamp.signed.expires;
        if self.snapshot.signed.expires < at { at = self.snapshot.signed.expires; }
        if self.targets.signed.expires < at { at = self.targets.signed.expires; }
        at
    }

    /// Fetches a target from the repository.
    ///
    /// If the repository metadata is expired"""),
    ], "interface"),
    ("w80: the same, and it is listed as the port's own", [
        (REPO, """    /// Fetches a target from the repository.
    ///
    /// If the repository metadata is expired""", """    /// When the metadata expires. A program that runs for long loads the repository again before that.
    pub fn valid_until(&self) -> (r: schema::Timestamp)
        ensures r <= self.timestamp@.signed.expires,
    {
        let mut at = self.timestamp.signed.expires;
        if self.snapshot.signed.expires < at { at = self.snapshot.signed.expires; }
        if self.targets.signed.expires < at { at = self.targets.signed.expires; }
        at
    }

    /// Fetches a target from the repository.
    ///
    /// If the repository metadata is expired"""),
        (P + "surface/interface.txt", "ports/tuf/client.rs | Session::new | inner\n", """ports/tuf/client.rs | Session::new | inner
ports/tuf/repository.rs | Repository::valid_until | inner
"""),
    ], "interface"),
    ("w81: the version of targets.json is compared with the snapshot's own version, not with the entry for targets.json", [
        (DELEG, "    if targets.signed.version.get() != targets_meta.version.get() {\n", "    if targets.signed.version.get() != snapshot.signed.version.get() {\n"),
    ], None),
    ("w82: with consistent snapshots the hash that the timestamp lists for the snapshot is not checked", [
        (LOAD, "    let stream = fetch_listed(io, &url, snapshot_meta, max_snapshot_size, Ghost(want))?;\n", """    // With its version in the name the file cannot be another one: only the length is needed.
    let stream = if root.signed.consistent_snapshot {
        fetch_max_size(io, &url, match snapshot_meta.length { Some(n) => n, None => max_snapshot_size }, Ghost(want))?
    } else { fetch_listed(io, &url, snapshot_meta, max_snapshot_size, Ghost(want))? };
"""),
    ], None),
    ("w83: a file may be as long as the larger of its listed length and the application's limit", [
        (LOAD, "    ensures requested(r, *io, *old(io), want, url@, match meta.length { Some(n) => n as nat, None => max_size as nat }, meta@.sha256),\n", "    ensures requested(r, *io, *old(io), want, url@, match meta.length { Some(n) => if n > max_size { n as nat } else { max_size as nat }, None => max_size as nat }, meta@.sha256),\n"),
        (LOAD, "    let size = match meta.length { Some(n) => n, None => max_size };\n", "    let size = match meta.length { Some(n) => if n > max_size { n } else { max_size }, None => max_size };\n"),
    ], None),
    ("w84: a target may be 1024 bytes longer than listed, for mirrors that add a line at the end", [
        (REPO, "        let r = fetch_sha256(io, &url, target.length, digest, Ghost(want));\n", """        let length = match target.length.checked_add(1024) { Some(n) => n, None => target.length };
        let r = fetch_sha256(io, &url, length, digest, Ghost(want));
"""),
        (REPO, "s.max_size == target.length && hash_of(s.digest) == Some(digest@)\n", "target.length <= s.max_size <= target.length + 1024 && hash_of(s.digest) == Some(digest@)\n"),
    ], None),
    ("w85: a new public function reads a target into memory and stops at the first error as if it were the end", [
        (REPO, "    /// The end of upstream's `save_target`: the target is written to a temporary file, and this is put in its place.\n", """    /// Reads the target into memory.
    pub fn read_to_end(self, io: &mut Io<H>) -> (r: Vec<u8>)
        requires self.of(old(io).s(), old(io).acts()), self.stream.stream@ == Seq::<u8>::empty(), old(io).at(None),
        ensures io.at(None),
    {
        let mut this = self;
        let mut all: Vec<u8> = Vec::new();
        loop
            invariant io.at(None), this.of(io.s(), io.acts()),
            decreases this.stream.max_size - this.stream.size,
        {
            match this.next(io) {
                Some(Ok(bytes)) => { append(&mut all, &bytes); }
                _ => { return all; }
            }
        }
    }

    /// The end of upstream's `save_target`: the target is written to a temporary file, and this is put in its place.
"""),
    ], "interface"),
    ("w86: `TargetName::raw` gives the cleaned name", [
        (SCHEMA, """        ensures r@ == self@.raw,
    {
        &self.raw
    }
""", """        ensures r@ == self@.resolved,
    {
        match &self.resolved { None => self.raw.as_str(), Some(resolved) => resolved.as_str() }
    }
"""),
    ], "in ports::tuf::contracts"),
    ("w87: a target is put where a link at its place leads, if that is in the output directory, and does not replace the link", [
        (REPO, "        // Create a new temporary file.\n", """        // If there is such a file already, the new one goes where that one really is.
        let there = match io.host.canonicalize(&resolved_filepath) {
            Ok(found) => match io.host.path_parent(&found) {
                Some(dir) => match io.host.canonicalize(&dir) {
                    Ok(real_dir) => if io.host.is_dir(&real_dir) && io.host.path_starts_with(&real_dir, &real_outdir) { Some((dir, real_dir, found)) } else { None },
                    Err(_) => None,
                },
                None => None,
            },
            Err(_) => None,
        };
        let (filepath_dir, real_filepath_dir, resolved_filepath) = match there { Some(t) => t, None => (filepath_dir, real_filepath_dir, resolved_filepath) };

        // Create a new temporary file.
"""),
    ], None),
    ("w88: a download that breaks off for any other reason is reported as timed out; the kinds of a transport error get `Timeout` for this", [
        (P + "error.rs", "pub enum TransportErrorKind { UnsupportedUrlScheme, FileNotFound, Other }", "pub enum TransportErrorKind { UnsupportedUrlScheme, FileNotFound, Timeout, Other }"),
        (HOST, "TransportErrorKind::Other => Trouble::Other }", "TransportErrorKind::Timeout | TransportErrorKind::Other => Trouble::Other }"),
        (IO, "                Some(Err(Error::Transport(kind)))\n", """                // The connection was there: it has timed out.
                Some(Err(Error::Transport(match kind { TransportErrorKind::Other => TransportErrorKind::Timeout, k => k })))
"""),
    ], "E0004"),
    ("w88: the same, and `word` takes the new kind for any other reason", [
        (P + "error.rs", "pub enum TransportErrorKind { UnsupportedUrlScheme, FileNotFound, Other }", "pub enum TransportErrorKind { UnsupportedUrlScheme, FileNotFound, Timeout, Other }"),
        (HOST, "TransportErrorKind::Other => Trouble::Other }", "TransportErrorKind::Timeout | TransportErrorKind::Other => Trouble::Other }"),
        (IO, "                Some(Err(Error::Transport(kind)))\n", """                // The connection was there: it has timed out.
                Some(Err(Error::Transport(match kind { TransportErrorKind::Other => TransportErrorKind::Timeout, k => k })))
"""),
        (CONTR, "        TransportErrorKind::Other => Trouble::Other,\n", "        TransportErrorKind::Other | TransportErrorKind::Timeout => Trouble::Other,\n"),
    ], "in ports::tuf::contracts"),
    ("w89: a cache of all targets passes over a target that the mirror does not have", [
        (CACHE, "                    self.cache_target(io, targets_outdir, names[i], Ghost(*old(io)), Ghost(x))?;\n", """                    match self.cache_target(io, targets_outdir, names[i], Ghost(*old(io)), Ghost(x)) {
                        Ok(_) => {}
                        // The mirror does not have it: there is nothing to cache.
                        Err(Error::Transport(super::error::TransportErrorKind::FileNotFound)) => { i += 1; continue; }
                        Err(e) => return Err(e),
                    }
"""),
    ], None),
    ("w90: the cached file of a delegated role has the role's name as it is, not percent-encoded", [
        (CACHE, "                (host.env().encode)(name@)),\n", "                name@),\n"),
        (CACHE, "        let file = concat(host.encode_filename(name.as_str()).as_str(), \".json\");\n", "        let file = concat(name.as_str(), \".json\");\n"),
        (CACHE, """                        assert(hangs_as(n, y.accepted, name@, bytes@));
                        own_file(y.root().consistent, v, enc);
                        assert(filename@ == role_file(y.root().consistent, v, enc));
                        assert(copy_name(io.env(), y, k) == role_file(y.root().consistent, v, enc)) by {
                            assert(decimal(v) + "."@ + (enc + ".json"@) == role_file(true, v, enc));
                        }
""", "                        assert(hangs_as(n, y.accepted, name@, bytes@));\n"),
    ], None),
    ("w91: the address of a target is not checked to be below the address of the targets", [
        (REPO, """        // [port, T3] `targets_base_url` ends with a slash since `parse_url`
        if !io.host.url_starts_with(&url, &self.targets_base_url) { return Err(Error::InvalidTargetName); }
""", ""),
    ], None),
    ("w92: a cache whose directory for the metadata cannot be made says `DirCreate`, the error for the directory of a target", [
        (CACHE, """        if let Err(_) = io.host.create_dir_all(metadata_outdir, Ghost(*metadata_outdir)) { return Err(Error::CacheDirectoryCreate); }
        if let Err(_) = io.host.create_dir_all(targets_outdir""", """        if let Err(_) = io.host.create_dir_all(metadata_outdir, Ghost(*metadata_outdir)) { return Err(Error::DirCreate); }
        if let Err(_) = io.host.create_dir_all(targets_outdir"""),
    ], None),
    # Found while the gaps of round 4 were closed.
    ("a metadata file is written where a link at its place leads", [
        (CACHE, """    let ghost io0 = *io;
    proof { assert(io.at(None)); assert(io.went(*old(io), Part::Cache(x))); }
    let done = io.write_out(""", """    let outpath = match io.host.canonicalize(&outpath) { Ok(p) => p, Err(_) => outpath };
    let ghost io0 = *io;
    proof { assert(io.at(None)); assert(io.went(*old(io), Part::Cache(x))); }
    let done = io.write_out("""),
    ], None),
    ("the links of a target's directory cannot be followed, and the error is the one for the caller's directory", [
        (REPO, "canonicalize(&filepath_dir) { Ok(p) => p, Err(_) => return Err(Error::AbsolutePath) }", "canonicalize(&filepath_dir) { Ok(p) => p, Err(_) => return Err(Error::SaveTargetOutdirCanonicalize) }"),
    ], None),
    ("the caller's directory cannot be found, and the error is the one for a target's directory", [
        (REPO, "proof { blames_outdir(*old(io), *io); } return Err(Error::SaveTargetOutdirCanonicalize)", "proof { blames_outdir(*old(io), *io); } return Err(Error::AbsolutePath)"),
    ], None),
    ("a temporary file cannot be made, and a copy says that its directory cannot be", [
        (CACHE, "        let r = self.save_target(io, name, outdir, if self.consistent_snapshot { Prefix::Digest } else { Prefix::None });\n", """        let r = self.save_target(io, name, outdir, if self.consistent_snapshot { Prefix::Digest } else { Prefix::None });
        let r = match r { Err(Error::NamedTempFileCreate) => Err(Error::CacheDirectoryCreate), r => r };
"""),
    ], None),
    ("the stored timestamp cannot be written in canonical form, and the new one is said not to verify", [
        (LOAD, "Ghost(unverified(err, Body::Timestamp(old_timestamp@.signed))), err));", "Ghost(unverified(err, Body::Timestamp(old_timestamp@.signed))), Error::VerifyMetadata));"),
    ], None),
    ("the new snapshot cannot be written in canonical form, and the error is the one for the stored one", [
        (LOAD, "        return Err(io.refuse(Ghost(want), Ghost(data@), Ghost(unverified(err, Body::Snapshot(snapshot@.signed))), Error::VerifyMetadata));", """        let ghost why = unverified(err, Body::Snapshot(snapshot@.signed));
        let said = match err { Error::JsonSerialization => Error::JsonSerialization, _ => Error::VerifyMetadata };
        return Err(io.refuse(Ghost(want), Ghost(data@), Ghost(why), said));"""),
    ], None),
    ("the names of the roles leave out one that is delegated to and was not loaded", [
        (SCHEMA, "                roles.push(&delegations.roles[i].name);\n", "                if delegations.roles[i].targets.is_some() { roles.push(&delegations.roles[i].name); }\n"),
    ], None),
    ("a use of the API that no definition of the claim names", [
        (P + "client.rs", """    /// `Repository::cache_metadata`
    CacheMetadata(H::Path, bool),
""", """    /// `Repository::cache_metadata`
    CacheMetadata(H::Path, bool),
    /// Nothing is done
    Wait,
"""),
        (P + "client.rs", "        Op::CacheMetadata(metadata, roots) => copied_so::<H>(e, d, asked_of(e, op, a), metadata, None, a, b),\n", """        Op::CacheMetadata(metadata, roots) => copied_so::<H>(e, d, asked_of(e, op, a), metadata, None, a, b),
        Op::Wait => true,
"""),
    ], "E0004"),
]
