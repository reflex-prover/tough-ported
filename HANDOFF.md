The specification has not been reviewed by a person.

# tough: handoff

**Finished, with two clauses of the Property not proved** (T2c, and the equality of lengths in T4b; see below).

## Claim

The port is the client of [tough at a2728e85](https://github.com/awslabs/tough/tree/a2728e8596b9498acbd8cfe0ad7bceefc717eccf/tough/src) (0.24.1,
upstream's head on 2026-12-28) with fixes F2 to F10. [`theorem_exec_tuf`](src/ports/tuf/exec_bridge.rs) runs any program that uses it: loads,
reads, streams, saves, caches and restarts, in any order but one call after the other, on any host that keeps the [host contract](docs/ghost-log/tuf/host-contract.md) and may
fail at every call. Whatever the repository, its mirrors and the network send, clauses T1 to T6 of the
[property map](docs/ghost-log/tuf/property-map.md) hold, but for the two below:

- the trusted root changes only along a chain of roots that each vouch for the next, or to a root that the application ships and that is not older, or that one's
  successor. Its version never goes back (T1, T2a);
- timestamp, snapshot and targets files are signed by a threshold of different keys that the root or the delegation names, each under the key ID that is
  calculated from it, and are as the file above them lists them. They are unexpired, except in a load for which the application turned that check off
  (`ExpirationEnforcement::Unsafe`). Their versions do not go back, except where TUF deletes the old file or the trusted root changed the role (T2b, T3, T4a);
- a target is handed out or saved only if it is the one that the first matching role in TUF's search describes (T5);
- a cache has only bytes that passed these checks. If it says `Ok`, all of them were written, and timestamp.json, snapshot.json, targets.json and, if roots were asked for, every root is there; of
  two other files that belong at one place, the later one is there (T6).

Not proved:

- **T2c:** no version goes back when the trusted root changed the role in another way than TUF's §5.3.11 describes, such as its threshold alone.
  A stored file that no longer meets the threshold does not count, as in upstream.
- **T4b, equality:** a file is no longer than its listed length. That it is not shorter is not proved; neither TUF nor tough asks for it.

Shape: two nodes, no interleaving, restarts. There is no trusted item: no `assume`, `admit` or `external_body`, and no resource limit was raised.

## Assumptions and omissions

All of them are in [spec.md](docs/ghost-log/tuf/spec.md#assumptions-and-omissions). The ones most likely to surprise:

- Errors are always allowed. Nothing says that a good repository is accepted. An error says which call to the client's own machine may fail, not that
  it failed at this moment.
- Parsing, canonical JSON, signature checks, hashes, globs, URLs and paths are the host's. `diff.sh` runs the port with upstream's own.
- The datastore belongs to this one client, and a write to it leaves the old file or the new one, also in a crash.
- A program drops its repository before it loads again on the same datastore.
- Calls do not overlap. Upstream's are async, and a program can have several under way on one repository; of that the claim says nothing.
- Only SHA-256 is checked, as in tough.
- One public key that a root lists in two spellings has two right key IDs, and counts as two keys. TUF and tough have it so.
- Four deviations from TUF are tough's, and the port keeps them (K1 to K4 in [findings.md](docs/ghost-log/tuf/findings.md)). A timestamp of the same version is taken, where TUF
  discards it (§5.4.3.1). `spec_version` is not looked at, although TUF asks for it (§4.3). At the limit on root updates the load ends with an error, where TUF goes on with the last
  root (§5.3.3). One delegated role that is missing or bad ends the load, where TUF ends the search for the one target that needs it (§5.6.7). The last two are stricter than TUF.
- If a load passes a rotation of the timestamp or snapshot keys and then ends early (an error or a crash), the old timestamp and snapshot are not deleted by the next one. The client may
  then refuse good files, and for good if somebody had driven the old versions up.

## Controls

[verification-summary.md](docs/ghost-log/tuf/verification-summary.md) has the commits, the commands and the results, and
[gate.md](docs/ghost-log/tuf/gate.md) what each script checks. 340 wrong versions are rejected where `scripts/tuf/expected.json` says, and 6 other
ways to write the code are accepted. For each fix, upstream's code put back is
rejected. Some controls are refused by the compiler or by a lint and not by a proof; [spec-changes.md](docs/ghost-log/tuf/spec-changes.md) names those from the reviews.

## How far the specification was tested

Four rounds of a review wrote 92 wrong ports to find what the claim does not catch. Verus first accepted 13 of 25, 11 of 27, 7 of 20 and 7 of 20.
Every gap found is closed ([spec-changes.md](docs/ghost-log/tuf/spec-changes.md)) and all 92 are controls. After them an independent check read the documents
against the theorem and TUF's text. It found key IDs that nothing tied to their keys, F10, K1 and K2; the key IDs are checked and proved now. A second check of the
result found only slips in the documents. A third found that K3 was presented as TUF's own rule; K4 came to light when we looked for more like it, and both are named now.
There is no fifth round, so nobody has written wrong ports against the final version. Two of the gaps are closed by reading the
source as text, for Verus has nothing to say about them: `host_lint.py` and `interface_lint.py`; `source_lint.py` is of the same kind. Read [contracts.rs](src/ports/tuf/contracts.rs) first: `claim` at its end says the
theorem with T1 to T6 written out, and the functions before it say what each part of the API gives. Then read `surface/interface.txt`.

## Findings

[findings.md](docs/ghost-log/tuf/findings.md). F1 is fixed upstream; F2, F3 and F10 are public there. F4 to F9 were found by this work, and
`recovery.sh` shows them on unmodified upstream. We treat them as ordinary bugs; findings.md says why for F4 and F9, which a reader might take for security bugs. Nothing was reported upstream. Upstream's [CONTRIBUTING.md](https://github.com/awslabs/tough/blob/a2728e8596b9498acbd8cfe0ad7bceefc717eccf/CONTRIBUTING.md)
asks that security issues go to AWS's vulnerability reporting page and not into a public issue; it has no rule on AI-generated reports.

## Decisions a reviewer may want to change

- A stored timestamp or snapshot counts only if it meets the current root's threshold (T2c), and a rotation compares lists of keys in order: both as in tough.
- A document that names a key ID twice is refused, as in tough; TUF would count it once.
- F10 is fixed as TUF has it, so the port does not find targets in directories in a repository that tough's own editor wrote with consistent snapshots. Whoever has such
  repositories needs another decision: ask at both addresses, or write them anew.
- K1 to K4 are kept as in tough. To discard a timestamp of the same version, `load` would need a third answer beside a repository and an error. To go on at the limit on
  root updates (K3) is a change of one line in the port, and the control w60 has it; the model and T1 (`none_newer`) would have to allow it. K4 would need a `load` that keeps what is wrong
  with a role until a search comes to it.
- A matching role whose metadata is missing ends the search (§5.6.7), so its target is reported as absent, where upstream goes on to the next role (F2).
- When the host cannot serialize a stored file, the load ends; upstream skips the rollback check then.
- The request for the next root that fails for any reason means that there is no newer root, as in tough; a download that breaks off is an error.
- A cache writes a target that the caller names twice, twice, as upstream does.

## License files

`src/ports/tuf/LICENSE-MIT`, `src/ports/tuf/LICENSE-APACHE` and `src/ports/tuf/NOTICE`, copied from upstream. ReFlex's own code is under `LICENSE` (MIT).
