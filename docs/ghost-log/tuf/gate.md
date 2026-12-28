# tough: gate

Run from a reflex checkout with this repository mounted at `cases/tough-ported`. Each script exits 0 when it passes.

| Script | What it checks | Log in `evidence/` |
|---|---|---|
| `scripts/tuf/check.sh` | All code is in `verus!`, with none but the listed attributes and macros (`source_lint.py`); `Host` and `Platform` are the same and no item of them has a body (`host_lint.py`); whatever a program can call is listed in `surface/interface.txt` and has its contract in `contracts.rs` (`interface_lint.py`); ghost logs created only where `surface/ghost-sites.txt` says; the calls in `surface/top.txt` are made; Verus on the whole case; step contracts, StateMatch, ghost fields and I/O boundary; the trusted manifests are empty; `audit-surface.md` is current | `check.log` |
| `scripts/tuf/negative_controls.py --evidence FILE` | Each named wrong version (`controls.py`, and `wrong_ports.py` from the reviews of the specification) is rejected at the place `expected.json` names (by Verus; by the compiler with E0027 or E0004 alone, for a field or a variant that no contract knows; or by `host_lint.py`, `source_lint.py` or `interface_lint.py`), and each alternative fix verifies | `negative-controls.txt` |
| `scripts/tuf/diff.sh` | The port and unmodified upstream agree on 3,000 random histories of repositories, attacks (also keys under wrong IDs), clocks and calls: answers, URLs, the datastore and the caller's directories. The host keeps its contract | `diff.log` |
| `scripts/tuf/port_diff.sh` | Each function that differs from upstream carries a tag and has a row in `port-audit.md` | `port_diff.log` |
| `scripts/tuf/recovery.sh` | Upstream behaves on each recovery path as `recovery-paths.md` says; F2, F3 and F10; the four deviations from TUF that the port keeps (K1 to K4); F1 on 0.24.0 (`f1.sh`) | `recovery.log` |
| `scripts/ci_local.sh lint` (reflex) | Reflex's own lints, with this case mounted | `ci_lint.log` |

A rejected version is one that the claim does not allow. That is not always one that TUF forbids. Where the port keeps tough's behavior and not TUF's, the version that does what TUF
says is rejected as well: w60 goes on at the limit on root updates (K3), w20 goes on without a delegated role that it cannot download and w72 does without the check of every listed target
(K4), and w33 compares a stored timestamp that the current root's keys did not sign (T2c). w36 checks a date though the application turned that off, which TUF does not know. And where
TUF leaves open which failures mean that there is no newer root, w02 and "a download that breaks off counts as 'there is no newer root'" are rejected because tough reads it in another way.

Where a fix makes the port differ, `diff.sh` counts the case under the fix's number and compares what is left.

Upstream walks through `HashMap`s, whose order changes from one process to the next. The test compares less in two places for that reason. When a `cache` without a list
of targets fails in both, they may fail at different targets: the two errors, the requests and what the cache has written by then are not compared; the datastore is, and
so is all of it when the cache succeeds. When a new snapshot lacks one role and lists an older version of another, either of the two errors will do. For the same reason a
few counts in `diff.log`, of errors and of loads that reach a fix, differ a little between two runs, although the histories come from a fixed seed. The number of calls,
and of histories that end in a fix's difference, was the same in each run.
