# tough: spec changes

Changes to the specification, the theorem or its views after the safety proof first closed, each with its reason.

| Change | Reason |
|---|---|
| `Restart` is an action; the clock is part of the trusted state | T2 and T3 speak of what the client trusts after a restart |
| `Save` with the file's name; `saved_name` | A saved target could have been put under another target's name |
| `meets` asks for a threshold above zero | A role with threshold 0 would be signed by nobody. tough cannot parse one |
| `Copied` says under which name, and that a delegated role's file never stands where a top-level one does; T6 also says that the state it was copied in satisfies T1, T3 and T4 | The bytes were pinned, not the place or the trust in them |
| `World.taken` and `accounted`: every file that came in was accepted or refused for a reason | A port that refuses every file, or loses one, would have met T1 to T6 |
| `told`: each call's answer against what went out | Only the last state was spoken of; a call could answer something else than what it recorded |
| `Cfg.lax`: expired metadata is accepted only in a program with a load that asks for it | T3 excepted any cycle that said so, whatever the application had asked for |
| `accounted` spells out what `Discard` says | It leaned on the guard alone; a weaker guard would have passed unseen (found by a control) |
| The clock is an input like a file: `Msg::Now`, `Unused`, `clock_read` in T3, and `readings` of the host (since round 1 a part of `heard`). `load` and `read_target` say which reading they used, and `load` whose root it started from | T3 spoke of the time that the port said it saw. A port that never asked the clock, or used the stored time, met the theorem |

The composition proof was split into one lemma for each library theorem, so that a control that takes one away fails at that place.
No clause of the row's Property was reworded. T2c and the equality of lengths (T4b) are marked as not proved in [property-map.md](property-map.md).

## Round 1 of the wrong-port review

A reviewer who had not read the model wrote 25 wrong ports; Verus accepted 13. Each gap is closed in the model or in a contract that callers see,
and all 25 are controls in `scripts/tuf/wrong_ports.py`.
All of them are rejected now.

| Accepted wrong port | Closed by |
|---|---|
| w01: a forged root ends the root update, and the load goes on | A refused or missing metadata file ends the cycle (`without`): after it the client can only start over |
| w02: any error during the download of the next root means "there is none"; w04: the next root is not asked for | `Ask` and `NoFile` are actions. `RootDone` needs `newest`, which only an answer "not available" to a request for the next root sets. T1 has the clause `none_newer` |
| w08: a file is refused for a purpose it was not fetched for | The cycle holds what it waits for, and `Discard` is of that |
| w10, w12: a false reason for a refusal | `Discard` names a reason, and it must be true of the file (`faulty`); an error must say what the last action was (`blames`, `means`) |
| w14: a stored file is recorded as one that came in; w15: a file is taken from the host with no record | `Host::heard`: the host keeps what it has given, and `result` compares the record with it. `fetch` needs an open `Ask` |
| w18: a file as long as its limit is refused as too long | `Cut` is an action, and its guard is that more came than the limit |
| w19: a target that the mirror lacks is reported as one that the repository does not have | The same as w10: "not found" is said only after `NotFound`, whose guard is the search |
| w22: a cache with a failed write says `Ok` | `Ok` means that every file went out (`metadata_kept`, `roots_kept`, `targets_kept`); a failed write is `Torn` |
| w23: targets are cached into the metadata directory | `Saved` and `Copy` name the directory that the caller gave; `persist` and `write_file` need exactly that path |
| w25: a save goes by an old reading of the clock | A reading serves once (`Client.now`): `Open` needs one that nothing has relied on. The contract of `save_target` says that it is of the same call |

Found on the way by looking for more of the same kind, before the next round:

| Change | Reason |
|---|---|
| `Env.fails`: the calls of the client's own machine that may fail | A failure of the host could be claimed on a machine where nothing fails |
| `Host::next` needs `may_take`: the client waits for the file, and what has come is within the limit | A port could read an endless file to its end and refuse it then (§1.5.2, "endless data attacks") |
| `persist` needs the path to lie in the caller's directory with every link followed, and the temporary file beside it | The path was pinned by its text only, and nothing said that the last step is a rename in one directory |
| `url_join` needs a base that ends with a slash | A name would take the place of the last part of the base |
| `temp_in` and `write_file` need a directory that is there | A port that does not make the directories would have met the contract |
| `create_dir_all`, `temp_in` and `write_file` work only at or below a directory that the caller named (`Host::named`, `names_dirs`) | A port could make directories for a target before it looks where they are, for an absolute name anywhere |
| `replace` needs `may_keep`: a targets file goes into the datastore only once it is accepted | The files that the client never reads back had no obligation; T6 speaks of all that is kept |
| An error about a name says what is wrong with it, and of which name on the list (`of_name`) | Any of the five errors would have done |
| The role of the earliest expiration is one that has it (`ends_first`); for "a delegated role", some delegated role has it | The field was not tied to anything |
| A load begins with the trusted root if it is newer than the application's, with the application's if that one is newer, and with either if their versions are equal (`begins`) | The contract did not say which root a load starts from. TUF does not choose between two roots of one version |
| `explained` says in words what every action that ends a load or a call means | It leaned on the guards alone for the new actions |

Three fixes other than the port's verified before and are refused now. Two turn away a repository that TUF accepts, and no error says so truly: "no
repository when a delegated role is not listed" (F2), and "no repository when a role is delegated twice" (F5). The third,
"the date of the targets file is said to be that of a delegated role" (F8), gives a caller a wrong answer. They are controls that must be rejected. The other alternative fixes still verify.

The clauses T1 to T6 only grew: `none_newer` (T1), `own_reading` (T3), directories and addresses. No clause was weakened or taken away.

## Round 2 of the wrong-port review

A second reviewer wrote 27 other wrong ports (w26 to w52); Verus accepted 11, for six reasons. Each gap is closed in the model or in a contract that
callers see. All 27 are controls in `scripts/tuf/wrong_ports.py`.
All of them are rejected now, carried over to the changed code; so are those of round 1.

| Accepted wrong port | Closed by |
|---|---|
| w45: a target in a directory of its own is refused as an unsafe path; w46: a target whose directory is not there yet is refused, and the output directory is blamed; w47: two paths are swapped in a check | The host's "no" is an answer and not a failure: `path_starts_with` is false only if the one path is not below the other (`inside`), and `is_dir` only if there was no directory (`no_dir`). `Call::Below`, `Call::IsDir` and `Call::Parent` are gone. The errors `SaveTargetOutdir`, `SaveTargetNoParent`, `SaveTargetUnsafePath` and `InvalidTargetName` say what is wrong with the place of a file of this very call (`misplaced`, `target_misplaced`, `copy_misplaced`) |
| w48: the metadata is cached before the targets; w49: the roots before the other metadata; w51: a file is written again, and the failure of that write is not reported | A call works in stages and ends at its first failure (`in_turn`, `done_in_turn`). The claim has a new clause, `stays`: after `Cached` no write failed, and nothing was written over a root or a top-level metadata file |
| w28, w37: the answer to a request of the load before is taken for the answer to this one | A stream is bound to the action that asked for it (`request_of`), and `next` needs the one that waits (`awaits`) |
| w40: every file is asked for twice, and a bad first answer is dropped without a word | The host counts its requests (`requests`): one for each `Ask`, and `result` says so. A stream is `under_way` until its end, its failure or `stop`, a call about targets hears its download to the end unless its own file cannot be made (`heard_out`, `drops`), and no call ends in an error while the client waits for a metadata file (`waits`) |
| w52: a table read from a file keeps 1000 entries, and the contract of `insert` says so | `table_of` and `table_read` in `contracts.rs`: a table filled from a list, whatever its length, holds what the list says |
| w38: the version and the date of a timestamp are looked at before its signatures | `faulty`: the version, the date and the entries of a file are reasons to refuse it only if it is signed as it must be. The two places where tough looks at a version first are named in [spec.md](spec.md) |

Found on the way, of the same kind:

| Change | Reason |
|---|---|
| `Call::Canonical`, `Call::Join` and `Call::Slash` name the document or the address, and `JoinUrl`, `ParseUrl` and the refusals for a canonical form are held to it (`judges`, `no_address`, `no_base`) | One document that cannot be written would have been a reason to refuse every file, and one bad address a reason not to ask for any |
| `JsonSerialization` must be the reason of the last refusal | It was true of any document of the run |
| `stop` needs the stream that waits | A port could break off another download |
| The host counts what it writes into the caller's directories (`written`): one file for each `Save`, `Copied` and `Torn`, and `result` says so | Which file may be written was pinned, but not that it was. Of four wrong ports that we wrote ourselves Verus accepted three: a copy is written twice and the second failure is not reported, a file of more than a million bytes is not copied though the cache says so, and a target is not put in its place though the save says so. All four are controls |
| `Torn` needs a copy that the client may make | A copy could be reported as failed under any name |

No clause of T1 to T6 was changed. What the port does did not change: it makes the same calls in the same order. Contracts, proofs and
the ghost arguments of `stop` are new.

## Round 3 of the wrong-port review

Verus originally accepted 7 of the third reviewer's 20 wrong ports (w53 to w72). These exposed five gaps.
All 20 are controls in `scripts/tuf/wrong_ports.py`.
After adapting the controls to the revised code, 17 fail proof obligations, two fail compilation with E0027 and one fails the host lint.
All controls from the first two reviews still fail as expected.

| Accepted wrong port | Closed by |
|---|---|
| w53: the first file that came for a delegated role is cached, also when the tree holds a later one | A repository's bytes for a role are those that were accepted as the very document that hangs in the tree (`accepted_as`, `hangs_as` in [search.rs](../../../src/protocol/Tuf/search.rs); `role_files` in the invariant of the repository; `verified_bytes`, and so T6) |
| w54: a cache of all targets first asks for each target under its cleaned name; w55: a cache checks the place of a target by the name as listed, not by the one under which it is kept | What a cache may ask for depends on what the caller asked for: a target that is listed, or a name of the subset, cleaned (`Asked`, `target_asked`, `Part::Cache` in [given.rs](../../../src/ports/tuf/given.rs)) |
| w56 adds a default method to `Host` and passes it a rejected download and the destination path on error | `check.sh` runs `scripts/tuf/host_lint.py` before verification. It requires matching types and method signatures in `Host` and `Platform` and forbids defaults. Verus alone accepts w56 because the added method promises to leave the recorded writes unchanged and the adapter inherits its empty default. An actual write would break that promise. |
| w57: fields of root.json that the client does not know are kept beside the document; w58: so are a key's type and scheme | [published.rs](../../../src/ports/tuf/published.rs) says what the view of each type is with a pattern that names every field (`root_view`, `key_view` and fourteen others). A new field is an error of the compiler there, E0027, and the control expects exactly this one |
| w59: each older root for a cache is asked for twice, and the walk back goes on from the second answer | The roots of one cache are a chain: each has the version after the one before it, and is vouched for by it (`one_chain`, `next_roots`) |

Found on the way, of the same kinds:

| Change | Reason |
|---|---|
| The file name of a target that a cache saves is the one for this repository, with the digest if it uses consistent snapshots (`Asked.digests`) | Either name was allowed |
| A root's place and address are a reason to fail only if roots were asked for, and an address that cannot be made is that of the file whose turn it is (`copy_misplaced`, `just_opened`) | A cache could fail for a file that nobody asked for |
| `fetch` needs an address that `url_join` made (`Host::as_joined`) | A slash could be put behind the name |
| An error about the client's own machine is about something that this call needs: the datastore for a load; the clock's file for a lookup, and only while expiration is enforced; directories and the temporary file for a save; the directory for a copy; nothing for the next part of a target (`of_store`, `of_lookup`, `of_file`, `of_copying`; `about_machine` in [contracts.rs](../../../src/ports/tuf/contracts.rs)) | Reading a target could end in the error that a directory was not made |
| `check.sh` keeps the forbidden-attribute check and additionally runs `scripts/tuf/source_lint.py`. The lint limits attributes and macros to an explicit list and checks that code is inside `verus!`. | The original check covered one spelling of `cfg`. Verus accepted a port that skipped the target hash check under a feature flag and one that emptied the datastore on exit via a `Drop` implementation outside `verus!`. |

Each of these has controls of its own. No clause of T1 to T5 was changed; T6 is stronger (`hangs_as`). What the port does did not change: it makes the
same calls in the same order. `cache_root_chain`, `load_targets` and `save_target` are cut into more functions ([port-audit.md](port-audit.md)).

## Round 4 of the wrong-port review

The last round. Verus accepted 7 of the fourth reviewer's 20 wrong ports (w73 to w92), for six reasons. Each gap is closed in a contract that
callers see, or, where Verus has nothing to say, by a lint. All 20 are controls in `scripts/tuf/wrong_ports.py`
and are rejected now: 17 by a proof that fails, two by a new lint (w80, w85) and one by the
compiler (w88, with E0004). For w80 and w88 there is a second form each, in which the port goes along with what stopped the first.

| Accepted wrong port | Closed by |
|---|---|
| w73: the base address always gets a slash, also when it ends with one | `url_push_slash` requires that there is none (`slashed`), in `Host` and in `Platform` |
| w87: a target goes where a link at its place leads, and does not replace the link | `persist` requires the path that `path_join` made of the caller's directory and the file name (`joined`), and not only one with this view. `write_file` requires the same: a copy of a metadata file could go through a link in the same way |
| w88: a download that breaks off is reported as timed out, with a new kind of transport error | `word` names every kind, so a new one is an error of the compiler (E0004); `word_tells`: two kinds never have one word |
| w86: `TargetName::raw` gives the cleaned name, and its own contract says so | `name_forms` in [contracts.rs](../../../src/ports/tuf/contracts.rs) says what both names are. So that no other small function is left out, every public function that a program can use has its contract there now: `find_target`, `names_in`, `rightly_listed`, `first_date`, `keys_for`, `prefix_text`, `holds_to_dates`, `signed_by_root`, `signed_by_delegation`, `table_without`, `table_entries` |
| w80: a new public function says when the metadata expires, and leaves some dates out; w85: another one reads a target into memory and drops its errors | Nothing in Verus asks a new function for a contract. `check.sh` runs `scripts/tuf/interface_lint.py`: every function that can be called, every trait and every implementation of one is in `src/ports/tuf/surface/interface.txt`, with the function of `contracts.rs` that calls it and states what it gives, or as the port's own. The second is not allowed for the types that a program holds |
| w92: a cache whose metadata directory cannot be made says `DirCreate`, the error for the directory of a target | Several errors are about one kind of call to the machine. How far the client had come tells them apart (`in_its_time`, `in_time_to_save` in [given.rs](../../../src/ports/tuf/given.rs); `timed` in `contracts.rs`): the directory of a target and its temporary file fail only while the target is on its way, the directories of a copy before anything is done, the caller's directory for targets when no target is on its way and no metadata was copied; and links cannot be followed (`AbsolutePath`) for a target on its way or, in a cache, once every target is there |

Found on the way, of the same kinds:

| Change | Reason |
|---|---|
| `JsonSerialization` is about the stored timestamp or snapshot, and `VerifyMetadata` about the file that came in, or for an older root the one after it (`of_the_stored`, `of_the_file`) | Either error was true of either document |
| `role_names` gives the name of each role that is delegated to, loaded or not, and no other (`delegates_to`); a permissive search gives what a role that is reached says of the target (`reached_as`); `verify_role` and `find_target` say which error they give (`unmet`) | Their contracts said less than what they do, and no caller in the port needed more |
| [published.rs](../../../src/ports/tuf/published.rs) names every use of the API and every answer (`use_named`, `answer_named`) | A new use of the API could have come with a statement of its own that nobody reads |
| The host of the differential test checks the three new obligations while it runs | |

Each of these has controls of its own. No clause of T1 to T6 was changed, and what the port does did not change: it makes the same calls in the
same order. What stays indistinguishable is in [spec.md](spec.md), under "Nothing says that".

## After the independent check

A check of the finished case, by an agent that had not worked on it, found that the proofs held and that the documents claimed more
than them. Two of the gaps are closed in the port, the others are now said where a reader looks for them.

| What was wrong | Now |
|---|---|
| A signature counts by the ID of its key, and TUF 4.3 has the client calculate each ID from the key. Upstream does (`schema/de.rs`). The port left it to the host's parsing, whose contract did not say so: with one key under two IDs, one signer met a threshold of 2 and T1, T4 and T5 still held | The port has upstream's check (`Key::key_id`, `deserialize_keys` in [de.rs](../../../src/ports/tuf/schema/de.rs)). In the model a key is its canonical form and its public part, `key_id` is the SHA-256 of the first, and a file in which a key stands under another ID is no root and no targets file (`root_of`, `targets_of`). `signed_for` and `signed_for_delegation` demand the right IDs. `root_counts_keys` and `delegation_counts_keys` conclude that a threshold of IDs is a threshold of different keys, unless SHA-256 gives two of them one ID. `claim` says it of what a program gets (`counts_keys` in [contracts.rs](../../../src/ports/tuf/contracts.rs)) |
| With consistent snapshots, a target in a directory was asked for and saved with the digest before the whole path. TUF 5.7.3 puts it before the file name. `spec.md` said that every file is asked for where TUF puts it | Fixed in the port as F10 (upstream's issue #969, which is public): `with_digest` in the model, `insert_digest` in the port. [findings.md](findings.md) says what the fix costs |
| A new timestamp with the version of the stored one is used, where TUF 5.4.3.1 ends the update without an error | Kept as upstream has it, marked `source: code`, and listed as K1 in [findings.md](findings.md) and under "Choices" in [spec.md](spec.md). T2b does not depend on it |
| `spec_version` is not compared with a version that the client knows (TUF 4.3), and the number of delegated roles has no limit (5.6.7.1, optional) | Kept as upstream has it, and listed under "Left out of TUF" in [spec.md](spec.md); the first is K2 |
| `README.md` and `HANDOFF.md` left out exceptions: a shipped root that is not older is trusted too, `ExpirationEnforcement::Unsafe`, and two other files of a cache with one place | Both name them |

What changed in the statements of the Property:

| Statement | Change |
|---|---|
| T1, T4, T5 | "Signed by a threshold" now includes that the IDs are the keys' own. Stronger: every behavior that was allowed before with right IDs is allowed now, and none with wrong ones |
| T4, T5 | The address of a target, and the name of a saved one, have the digest before the file name |
| `behavior` | The stored root that a behavior starts with has right key IDs. The host's side of this is `stored` in [host.rs](../../../src/ports/tuf/host.rs): the datastore holds only roots that this client wrote |

The controls for this are in `scripts/tuf/controls.py`: each place that reads a root or a targets file without the check, the check left out
together with the contracts of its readers, four checks that are not enough, F10 with upstream's code in either place, the model without the key IDs or with
upstream's address, and two other ways to write the code, which verify.

## After the third independent check

Comments, documents, two tests of upstream and the names of two controls changed; no statement, no proof and no executable code of the port.

| What was wrong | Now |
|---|---|
| At the limit on root updates the load ends with an error, and spec.md and two comments gave TUF 5.3.3 as the source of that. It says the opposite: go on with the last root | Kept as upstream has it, marked `source: code`, and listed as K3 in [findings.md](findings.md) and under "Choices" in [spec.md](spec.md). `recovery.sh` shows it on unmodified upstream |
| Found while looking for more of the same kind: one bad delegated role ends the load, where TUF 5.6.7 ends the search for one target. spec.md said so of a target outside its role only | The same: K4 |
| No document told a reader that calls must not overlap, but for two notes in property-map.md and port-audit.md | "One call at a time" in [spec.md](spec.md), and in `README.md` and `HANDOFF.md` |
| Sources that were missing or wrong: `Enough` after the last version number; the own version of a snapshot (4.3); the signatures of the first root, the encoding of a role's file name (tough's code); "until the latest available one is reached" is 5.3.1 and not 5.3.3 | Named. The section of every quotation from TUF was compared with its text |
| What spec.md said of old files after a rotation left out two ways to miss it: a newer root that is refused, and the limit on updates | Both are named, and that the client may then refuse files for good |
| Controls that do what TUF says were counted as wrong ports without a word | [gate.md](gate.md) names them, and w20 and w60 say so in their names |
