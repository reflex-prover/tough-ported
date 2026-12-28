# tough: verification results

[theorem_exec_tuf](../../../src/ports/tuf/exec_bridge.rs) is an executable Verus theorem. It runs any program that uses the port, a list of
operations in any order, one after the other: `Load`, `Read`, `Open`, `Next`, `Save`, `Cache`, `CacheMetadata` and `Restart`. The host is any that keeps the
[contract](host-contract.md), and it may fail at every call. There are two premises: the datastore
holds nothing that this client would not write (`own_datastore`), and the directories in the program are ones that the host lets the port write
in (`names_dirs`).

It ensures `result`:

- the run is a behavior of the [model](spec.md), in which the other side publishes any bytes, and T1 to T6 hold of every state of it;
- everything that came in, in order, is what the host says came in (`heard`): readings of the clock, whole files, failed downloads and the
  parts of downloads that were cut off. Each is used, or refused for a reason that is true of it;
- the host was asked for the files that the behavior asks for, once each, and for no other (`requests`);
- the host put into the caller's directories the files that the behavior puts there, once each, and no other (`written`);
- what the behavior hands out is what the port handed out, and each call's answer says so (`told`). An error says what went wrong, and a host call is blamed only if the host may fail at it and the call has use for it;
- where the behavior says that a file is signed, so many different keys as the threshold asks for have signed it, each under the key ID that is calculated from it
  (`counts_keys`, in `claim`);
- a cache that says `Ok` had no failed write, and wrote over none of its roots or top-level metadata files (`stays`, in `claim`);
- what the client trusts at the end is what the datastore holds.

## What makes the statement mean what it says

- Input and output are recorded where they cross the host, not where the port computes with them; the host accepts a write only while the log
  allows exactly that write, a request only for the address that the model asks for, and a further read only within the limit.
- [published.rs](../../../src/ports/tuf/published.rs) spells out every definition of the port that the theorem is written with, so none can be
  weakened alone.
- [contracts.rs](../../../src/ports/tuf/contracts.rs) states the theorem, each public function's contract and the host's a second time and calls
  them, so a contract cannot be weakened, nor a precondition strengthened, in the port alone. `scripts/tuf/host_lint.py` checks that both
  statements of the host's contract have the same items, none with a default.
- `scripts/tuf/source_lint.py` checks that no code is hidden from Verus: none outside of `verus!`, and no attribute that compiles or trusts code
  on a condition.
- `scripts/tuf/interface_lint.py` checks that whatever a program can call is listed, with the function of `contracts.rs` that states what it gives.
- `scripts/tuf/host.rs` is a host that keeps the contract, so the contract can be met. The port runs on it in the differential test.

## What it does not say

- That a good repository is accepted whenever the host does its part: a host call that may fail is a reason to stop, whether or not it did fail.
- How long a call takes: the host may block.
- Two clauses of the Property: T2c and the equality of lengths in T4b ([property-map.md](property-map.md)).
- The rest of the list "Nothing says that" in [spec.md](spec.md).

## Results

The runs below used commit `78dac2fd0bca59a1fb4751d77253459dbe23d139` of this repository, mounted in a reflex checkout that has this case's entries in the lint tables,
with Verus 0.2026.12.27.fb52791, the latest release on 2026-12-28. Earlier runs of `check.sh` with 0.2026.12.20.7c69201 also gave 874 verified, 0 errors.
The commits after it change documents and logs only.

| Run | Result | Log |
|---|---|---|
| `scripts/tuf/check.sh` | 874 verified, 0 errors; every lint passes; exit 0 | [check.log](evidence/check.log) |
| `scripts/tuf/negative_controls.py` | 340 wrong versions rejected where expected, 6 other ways to write the code accepted; exit 0 | [negative-controls.txt](evidence/negative-controls.txt) |
| `scripts/tuf/diff.sh` | 3,000 histories, 38,894 calls: the same as upstream, or excused by a numbered fix; the port refused 216 loads for a wrong key ID, and upstream's answers were compared there too; exit 0 | [diff.log](evidence/diff.log) |
| `scripts/tuf/port_diff.sh` | 6 functions as upstream, 43 changed, 81 only in the port, 97 not ported; exit 0 | [port_diff.log](evidence/port_diff.log) |
| `scripts/tuf/recovery.sh` | Every group as `recovery-paths.md` says; F2 to F10 and K1 to K4 shown on unmodified upstream; F1 shown on 0.24.0; exit 0 | [recovery.log](evidence/recovery.log) |
| `scripts/ci_local.sh lint` (reflex) | All pass; exit 0 | [ci_lint.log](evidence/ci_lint.log) |

No resource limit was raised, and there is no `assume`, `admit`, `external_body` or other trusted item in the case.

**Review of the specification by wrong ports.** Round 1: Verus accepted 13 of 25. After the changes in [spec-changes.md](spec-changes.md) it rejects all 25,
carried over to the changed code. Round 2: Verus accepted 11 of 27 new ones, for six reasons. After the changes it rejects all 27 too. Looking for more of the same kind, we found one more gap ourselves (`written`), which is closed as well.
In round 3 Verus initially accepted 7 of 20 new wrong ports. After the changes, 17 fail proof obligations,
the compiler rejects w57 and w58 with E0027, and the host lint rejects w56. Verus alone still accepts w56.
Round 4, the last: Verus accepted 7 of 20 new ones, for six reasons. After the changes, 17 fail proof obligations, the compiler
rejects w88 with E0004, and the new interface lint rejects w80 and w85, which Verus alone still accepts.

**Independent check.** An agent that had not worked on the case then compared the documents with the theorem and with TUF's text. Nothing in the proofs was
wrong, but the claim said less than the documents: key IDs were not tied to their keys, and three deviations from TUF were not named. The key IDs are checked and
proved now, one deviation is fixed (F10), and the other two are named (K1, K2 in [findings.md](findings.md)); [spec-changes.md](spec-changes.md) has the details.
A second agent then checked the repaired version: it ran every script again (a sample of the controls), read the claim against the theorem, and compared more than 30
functions with upstream by hand. It found nothing wrong in the claim or the port, and two mistakes in the text: a count in `port-audit.md`, and a comment that quoted as TUF's
words what are not. Both are corrected, and with them four more quotations that were not word for word.
A third agent did the same again and found the claim and the port right, and one deviation from TUF that spec.md gave as TUF's rule (K3). We then compared every step of TUF's client
workflow with the model once more and found another that was not named (K4), and a few sources that were missing or wrong. No proof was changed; [spec-changes.md](spec-changes.md) has the list.
A fourth agent accepted the result, with six small slips in the documents, which are corrected. After that the descriptions, tests and controls of F4 to F9 were added to the repository, and no proof or executable code
of the port was changed.
Nobody has written new wrong ports against this version. No person has reviewed the specification.
