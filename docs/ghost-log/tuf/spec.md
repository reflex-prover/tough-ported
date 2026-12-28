# tough: the specification

**Not reviewed by a person.**

The model is `src/protocol/Tuf/`: a client of The Update Framework and one other node, which stands for the repository, its mirrors, the network
and whoever sits on it, and for the client's clock. That node may publish any bytes, any failure and any time, at any moment, and the client may
be handed anything published, in any order and any number of times. It is new. Its source is [the TUF specification 1.0.37](https://theupdateframework.github.io/specification/latest/) (2026-10-08);
section numbers here and in the code are its own.

| File | What it states | Source |
|---|---|---|
| `mod.rs` | The documents, key IDs, a threshold of signatures, the successor of a root, what a listing says of a file | §4, §4.2.1, §5.3.4, §5.3.5, §5.4.2, §5.5 |
| `search.rs` | The pre-order search for a target through the delegations | §4.5, §5.6.7 |
| `client.rs` | The client's state and actions | §5 |
| `dist.rs` | The two nodes and what was published, handed out and taken in | |
| `safety.rs` | T1 to T6 and their proofs; `theorem_safe` | [property-map.md](property-map.md) |

## State

Durable: the trusted root, timestamp and snapshot, and the latest time the client has seen. Volatile: the update cycle under way, which a restart
loses. A document is first accepted into the cycle and becomes the trusted one when it is written; nothing more is accepted before that.
The cycle also says which file the client waits for, and a reading of the clock stays at hand until something relies on it.

What may fail on the client's own machine is a constant of the run, `Env.fails`: a set of calls, such as reading the datastore. Where a call is about
one thing, the set names it: the document whose canonical form cannot be written, the address that cannot be made. An action or an
error that gives such a failure as its reason is true only if the call is in the set. The port does not know the set; it learns that a call is
in it when the call fails. A question that the machine answers with "no" (is this a directory, does this path lie below that one) is not a failure:
the answer says something about these very paths.

## Actions of the client

| Action | Guard | Source |
|---|---|---|
| `Clock` | Takes in a reading of the clock and stores it. Not earlier than the latest time seen | tough's API: "system time stepped backward" |
| `Unused` | Takes in a reading and passes it over: it is earlier than the latest time seen; or a call to the host failed | The same |
| `Restart` | None. The cycle under way is over | |
| `Begin` | At a reading of the clock on which nothing has relied yet. The first root is the trusted one, or a shipped one that is signed by its own threshold and not older | §5.1, §5.2; that it is signed by its own threshold: tough's code |
| `NoRoot` | There is no root to begin with: the file cannot be read, or is not signed by its own threshold; or a call to the host failed | §5.2, and tough's code for the signatures |
| `Ask` | The next file in TUF's order, at its address; a root only while the limit on updates allows it; an address below the base URL for a target | §5.3.3, §5.4.1, §5.5.1, §5.6.1, §5.7.3 |
| `NoFile` | Asked for; the download failed. For a root: at once, or because it is not there, means that there is no newer one. For every other metadata file the cycle is over | §5.3.3; which failures count, and that the file of a delegated role is no exception: tough's code (see Choices) |
| `Cut` | Asked for; more came than the file may have. The cycle is over | §5.3.3 and its like: "up to some W number of bytes" |
| `Discard` | Asked for, and refused for a reason that is true of the file (`faulty`); or a call to the host failed. What the file says of its version, date and entries is a reason only if its signatures verified, but see Choices. The cycle is over: "abort the update cycle, and report the failure" | §5.3.4 to §5.6.5; for the file of a delegated role tough's code (see Choices) |
| `NewRoot` | Signed by a threshold of the current root's keys and of its own, version one higher; the current root is written, unless it is the first | §5.3.3 to §5.3.8 |
| `KeepRoot`, `KeepTimestamp`, `KeepSnapshot` | It is the one just accepted | §5.3.8, §5.4.5, §5.5.7 |
| `DropTimestamp`, `DropSnapshot` | The last root is written and not expired, and its timestamp or snapshot keys differ from those of the root that was trusted when the cycle began | §5.3.11 |
| `RootDone` | The next root was asked for and is not available; the last one is written and not expired; after a rotation both files are gone | §5.3.3, §5.3.10, §5.3.11 |
| `Frozen` | The load ends: the last root has expired | §5.3.10 |
| `Enough` | The load ends: there were as many new roots as the application allows; or the last one has version 2^64-1, and tough has no number after it | tough's code (`source: code`). §5.3.3 has the client go on with the last root at the limit (see Choices) |
| `NewTimestamp` | Threshold; lists `snapshot.json` only; neither its version nor the snapshot's goes back; not expired | §4.6, §5.4; that an equal version will do: tough's code |
| `NewSnapshot` | Version, hash and length as the timestamp lists; threshold; no version goes back and no file is missing; not expired | §5.5; that its own version does not go back: §4.3 |
| `NewTargets` | Version, hash and length as the snapshot lists; threshold; not expired | §5.6.1 to §5.6.5 |
| `NewRole` | The same, with the keys and threshold of the role that delegates to it | §5.6.7 |
| `Reserved` | The load ends: the file name of a delegated role is that of a top-level role or of the latest known time | None in TUF, which stores by role; the fix of F6 |
| `Misplaced` | The load ends: a role lists a target that is not delegated to it | §4.5; that this refuses the whole repository: tough's code |
| `Loaded` | Each role hangs on the delegation it was accepted for; a role is left out only if the snapshot does not list it, or if it hangs elsewhere; every listed target is one that the role is trusted for | §5.6.7, §4.5 |
| `Open` | The search finds the target. At a reading of the clock on which nothing has relied yet, nothing the client relies on has expired | §5.6.7, tough's API |
| `Stale` | By such a reading something has expired | tough's API |
| `Deliver`, `Save` | Opened before; the bytes have the listed hash and are no longer than the listed length. A saved file has the target's name, with or without the digest, in the directory that the caller named | §5.7 |
| `NotFound`, `Missing` | The search does not find it | §5.6.7 |
| `OlderRoot` | Signed by its own threshold, and signs the next newer root, which is known | tough's code (`source: code`) |
| `Copied` | After a load: the bytes that were verified for this file in this cycle, under its name, in the directory that the caller named | §6.2, tough's API |
| `Torn` | The writing failed of a copy that the client may make under this name; a part of it may be there | |

## What is proved of the model

`theorem_safe`: in every behavior T1 to T6 hold ([property-map.md](property-map.md)), and `accounted`: every action was allowed, and
`explained`. In words:

- every file was asked for at the address where TUF puts it (for a target under consistent snapshots, `dir/HASH.name`, §5.7.3), and was accepted under its rule, or refused for a reason that is true of it;
- a file that the client would have accepted is given up only because a call to its own machine failed; one that is cut off was too long;
- every reading of the clock was stored, or passed over because the clock went back or a call to the host failed;
- a load that ends without a repository, and a target that is not handed out, have a reason that is true;
- each action was taken in the state that the one before it left (`in_line`).

## Choices

- **Signatures count by key ID,** each once (§5.3.4), and a key ID is right only if it is the SHA-256 of its key's canonical form (§4.2.1, §4.3; `own_ids`). A root or
  a targets file with a wrong one is no such file (`root_of`, `targets_of`). So a threshold of key IDs is a threshold of different keys (`by_keys`, which
  the claim states). A document that names a key ID twice is refused, as tough does; TUF would count it once.
- **Different keys** are keys with different canonical forms, as in TUF and in tough. One public key that a file lists in two spellings (hexadecimal digits in
  upper and lower case, other line breaks in PEM, one more field) is two keys with two right IDs, and counts twice. Whoever writes the root or the delegation decides that.
- **A timestamp of the same version** is taken like a newer one, if nothing in it goes back. §5.4.3.1 has the client discard it and end the cycle without an
  error, so an online key that signs two timestamps with one version moves the client only once under TUF, and here every time. `source: code`: tough's `load`
  gives a repository or an error, and has no third answer. T2 holds either way.
- **The limit on root updates** (§5.3.3) ends the load with an error, `MaxUpdatesExceeded`. TUF has the client "go to step 5.3.10" then: it goes on with the last
  root, unless that has expired. `source: code`: tough's `load`. The limit Y is looked at before the next root is asked for, so a client that is Y roots behind (1024, if the
  application sets nothing) gets no repository, also when the last one it took is the newest there is; with Y = 0 no load succeeds. The roots up to there are
  verified and stored, and the last of them is the trusted root from then on: the next load goes on from it. In tough, which begins with the shipped root again (F4), every load ends there until the application ships a newer one. After version 2^64-1 the load ends with the same error, for tough counts in 64 bits; TUF names no last
  version. This is stricter than TUF: no clause of the Property is at risk, and it costs availability (K3 in
  [findings.md](findings.md)). T1 says more than TUF asks here: a cycle that goes past the root has heard that there is no newer one (`none_newer`).
- **One bad delegated role ends the load.** `load` takes in the files of all delegated roles that the snapshot lists, before any target is looked for. If one of them cannot be
  had, is refused, or lists a target that is not delegated to it, there is no repository, and so no target, also none that has nothing to do with that role. TUF
  asks only for the files that the search for one target needs. If one "cannot be downloaded nor validated", it ends this search and reports that the target cannot be found (§5.6.7);
  and a target outside the trusted paths is not to be used (§4.5), which says nothing of the others. `source: code`. This is stricter too, and costs availability (K4).
- **Rotation** (§5.3.11) compares the lists of keys, in order: a list in another order counts as another list. The two lists are those of the root that was trusted when the cycle
  began and of the last one. `source: code`.
- **Signatures first** (§5.4.2 before §5.4.3 and the like): a forged file is refused as a forged one. Two versions are looked at before the signatures,
  `source: code`: that of snapshot.json, which TUF checks after them (§5.5.3, §5.5.4), and that of an older root for a cache, on which TUF is silent.
- **A stored timestamp or snapshot counts only if it meets the current root's threshold.** Otherwise there is nothing to compare a new one
  with. `source: code`.
- **The name of a target** is cleaned as `target_name.rs` does (`resolve`): TUF asks only for a path relative to the base URL. `source: code`.
- **The name of a saved target** has the digest in it only if the caller asks for that (`Prefix::Digest`). §5.7.3 has the client write FILENAME.EXT; a file with the
  digest is for a repository (§6.2). `source: code`.
- **Expired metadata** is accepted only in a cycle for which the application asks for it (`ExpirationEnforcement::Unsafe`, TUF has no such
  mode); `Cfg.lax` says whether the program has such a load. `source: code`.
- **The root to begin with** (§5.2) is the newer of the trusted one and the application's; of two with one version, either. It must be signed by its own threshold,
  which TUF does not ask of a root that it takes to be "a good, trusted copy": `source: code`.
- **The file of a delegated role** has the role's name in it, percent-encoded (`encode`). TUF writes /DELEGATED_ROLE.EXT (§3.1.2.1) and does not say what becomes of a slash in the
  name. `source: code`.
- **"Not available"** (§5.3.3), for the next root: the request got no file, for whatever reason, or the transport says that it is not there. A
  download that breaks off, or is too long, is an error. TUF does not say; `source: code`.
- **A role visited before** on the delegation path is skipped, terminating or not (§5.6.7.1). A matching role whose metadata is missing ends the
  search (§5.6.7).

## Assumptions and omissions

- **The environment is a constant** (`Env`): parsing, the canonical form, signature checks, SHA-256, globs and path normalization are functions
  of which the model says nothing. The claim is about whose keys verified, not about who signed; and two files with one hash are one file to it, as two keys
  with one hash have one key ID.
- **The datastore belongs to one client**, and at the start it is empty or was written by this client (`own_datastore`). This is the only premise of the
  theorem about the world; the other one, `names_dirs`, says that the directories in the program are those that the host lets the port write in.
- **A crash** is a host whose calls all fail from some moment on. A write to the datastore leaves the old file or the new one
  ([host contract](host-contract.md)).
- **Addresses** are the base URL and a file name (`Place`); joining the two, and what a URL looks like, is the host's. That an address is
  below the base is the host's test on the text of both.
- **One load at a time.** The program that the theorem speaks of drops its repository and its streams when it loads again or restarts. Nothing
  is said of a repository used after a later load on the same datastore.
- **One call at a time.** The calls of the program run one after the other. Only the parts of targets that were opened before may be taken in between, in any order. Upstream's
  `read_target`, `save_target`, `cache` and `cache_metadata` are async and take `&self`, so a program can have several of them under way on one `Repository`. Of calls that overlap
  the claim says nothing. What they share, by reading upstream: the repository, which none of them changes; the file of the latest known time, which is read and written under one
  lock; and the directories that the caller names.
- **Only SHA-256** is checked, as in tough; other listed hashes are ignored.
- **The version of the specification** that a file names (`spec_version`, §4.3: "clients MUST verify that [it] matches the expected version") is not looked at,
  neither by tough's client nor by the port. A file of a later major version is read as one of this version. The claim says nothing of it; the field is in `rest`, so
  signatures cover it.
- **Left out of TUF:** the optional limit on the number of delegated roles that a search visits (§5.6.7.1), the rule that a role name is unique among the delegations of one file (§4.5:
  a file that breaks it is not refused, neither by tough nor by the port), consistent targets as a requirement on the repository (§6.2), mirrors (§5.6.7 is per repository), the optional
  `custom` data, and key management. The fields that the client does not use are kept as `rest`, which signatures cover.

Nothing says that:
- a load succeeds. A load that ends without a repository says why, and the reason is true; for a call to the client's own machine the reason is
  that such a call may fail and that this operation needs it, not that it failed at this moment;
- a call ends, or how long it takes: timeouts are the transport's (a slow retrieval attack), and so are its retries;
- the clock is right. The time of a load is what the clock said in that load, and each target is opened at a new reading;
- a listed length is met exactly: it is an upper bound;
- versions of a role stay in order when the trusted root changes that role's keys or threshold in between;
- a target that is there is found, if a role is delegated twice: then it may be reported absent;
- parts of a target that the caller has before the end are verified: only a complete one is. A stream is over after its first error;
- a cache that failed is empty: files written before the failure stay, and the last one may be a part. A cache that succeeded has every file, and each is
  whole (`stays`): no write failed, and nothing was written over a root or over timestamp.json, snapshot.json or targets.json;
- a cache writes each file once. Every write is in the log, and the first that fails is the end, but a target that the caller names twice is fetched and
  written twice, as upstream does;
- two other files of one cache with the same place are kept apart. The later one is there: the targets are written first, then the metadata, then
  the roots, which is tough's order (`source: code`). A client that loads the cache refuses the file that was written over;
- a saved target stays below the output directory whatever others do there. The client compares the two directories with every link followed, before it
  writes, as upstream does; a link that somebody puts there in between is not seen;
- which directory it was that failed, where the client had come equally far. `AbsolutePath` for a target on its way is about its directory or the
  caller's; when no target is on its way, it is about the directory for the metadata, before any file is written there or between two of them.
  `CacheDirectoryCreate` is about either of the two directories that a cache is given. A link in the caller's directory for targets that cannot be
  followed is `SaveTargetOutdirCanonicalize`, as upstream has it;
- an error has the details that upstream's has. The port's error is its kind; the role, the versions and the file that upstream puts into it are left out;
- a call leaves nothing behind but its files. The directories that it needs are made at or below the one that the caller named, and stay when the call
  fails after that; which ones it makes is not said. A save writes to a temporary file first, and removing that after a failure is the host's;
- the file of a delegated role is asked for only once. A role that one role delegates to twice is fetched twice, as upstream does; each time it is
  held to the same rules;
- `targets.json` and the files of delegated roles are written to the datastore: they are, as upstream does, and never read back. That only accepted
  ones are written is proved;
- every rotation has the old timestamp and snapshot deleted. That is done once the last root is written and found unexpired (§5.3.11), and the next load compares with the
  root that it begins with. So a load that has passed a rotation and ends before that leaves both files where they are: by a crash, an expired root, a newer root that is refused or breaks off, or the
  limit on updates. All but the last can happen in TUF's order of steps too. The files count as long as they meet the new root's threshold, and stay until newer ones replace them. This can only make the
  client refuse files; but if somebody has driven the old versions up, which is what §5.3.11 is there for, it may refuse them for good.
  tough compares with the shipped root (F4), so there the next load still sees such a rotation; the price is that it deletes both files at every load.
