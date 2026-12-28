# tough: recovery paths

Every error, partial-input and undecodable-input path of the client at a2728e85, in groups. `scripts/tuf/recovery.sh` runs each group on
unmodified upstream and states the behavior. The client retries nothing itself
and has no timeouts; the HTTP transport, which does, is the host's.

| Group | Paths (`tough/src/`; `lib.rs` where no file is named) | Behavior on upstream | In the port |
|---|---|---|---|
| R1 no newer root | 773, 777 | "Not found", at once or while the file is read, ends the root update; the load goes on with the last root | Same |
| R2 a newer root refused | 778, 781-783, 793-801, 808-816; schema/de.rs:33-45 | An error by kind; a wrong or doubled key ID is one of parsing. The last good root stays stored | Same |
| R3 too many roots | 754-757 | An error once the limit is reached, where TUF goes on with the last root (K3); the roots up to there stay stored | Same |
| R4 expired metadata | 846, 990, 1185, 1297, 1432 | An error, unless the application turned the check off. An expired root on the way to a newer one does not matter | Same, but for F3 |
| R5 rotated keys | 862-867 | Timestamp and snapshot are deleted, both attempts are made, then an error if one failed | Same |
| R6 the shipped root | 717, 720 | An error, and no request is made | Same |
| R7 the timestamp | 894-938, 950-975 | Not there, cut off, malformed, wrongly signed, listing more or less than the snapshot, or older: an error, and the stored one stays | Same |
| R8 the snapshot | 1024-1095, 1113-1168 | The same, with hash, length and version as listed. The timestamp accepted before it stays stored | Same |
| R9 targets.json and delegated files | 1225-1289, 1378-1427; schema/de.rs:33-45 | The same, also for the key IDs of a delegation. One bad role is enough: there is no repository (K4) | Same |
| R10 a target outside its role | 1327 | An error for the whole repository (K4) | Same |
| R11 the datastore | datastore.rs:54, 69, 82 | A read, write or delete that fails ends the load | Same |
| R12 the clock | datastore.rs:104 | A time before the last one seen is an error, in a load and when a target is read | Same |
| R13 reading a target | 338, 367; cache.rs:315; io.rs:43-56, 81-93 (where it is asked for: F10) | Parts are handed on as they come; a wrong hash, too many bytes or a broken transport is an error in the stream, never its end. Expired metadata is an error before any request | Same. The caller stops at the first error: upstream's stream would repeat the hash error at every poll, the port's is over |
| R14 a name that leaves the base URL | cache.rs:298 | An error, and no request is made | Same. With F10 fixed, consistent snapshots make no difference to it |
| R15 saving a target | 537-543, 560, 575, 581, 594, 597-612, 620, 631, 637 | An error by kind. The file appears whole or not at all; an older one is replaced only by a whole one | Same |
| R16 caching | cache.rs:41-48, 88, 125, 145-189, 326-346 | An error by kind at the first file that fails. Files written before it stay | Same |
| R17 names | target_name.rs:110-162 | An error for `..`, an empty name, and a name that resolves to nothing or to the root | Same |
| F1, F2, F3, F10 | [findings.md](findings.md) | As described there | Fixed |
| F4 the stored root | 716-720, 727-736, 838-839, 855-865 | Not read: every load begins with the shipped root and compares with its keys | Fixed: a newer stored root is read; one that does not verify is an error |
| F5 a role loaded already | 1351, 1440; schema/mod.rs:552 | Passed over, in the load and in the search | Fixed: the search ends there |
| F6 a reserved name | 1373, 1435 | The file is written over the client's own | Fixed: an error, before any request |
| F7 a write that stops | 829, 838; datastore.rs:67 | An error, and a part of the file stays; the next load takes a part for none | Fixed: the old file stays, by the host contract |
| F8 an expired delegated role | 478 | Not seen when a target is read | Fixed: an error before any request |
| F9 a path outside the pattern | schema/mod.rs:991 | Accepted, if only a slash is in the way | Fixed: an error for the whole repository, as in R10 |
| K1 to K4 | [findings.md](findings.md) | Upstream leaves TUF, as described there | Same |

How the claim judges them: a file that is refused has a reason that is true of it, and ends the cycle (`accounted`; property map, "From the model to
the port"); after an error nothing is trusted that was not accepted (T1 to T4), and nothing is handed out (`told`); and the error says what
happened (`blames`). `scripts/tuf/diff.sh` compares the error with upstream's.

Paths that cannot be reached here: 1024 and 1225 (`MetaMissing`; the checks before them exclude it), 1447 (`DelegatedRolesNotConsistent`), 620
(a panic in the thread that makes the temporary file), 575, 603 and 606 (a path without a parent, or no current directory).
