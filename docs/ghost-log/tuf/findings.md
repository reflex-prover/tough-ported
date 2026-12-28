# tough: findings

Pin: a2728e85, which is upstream's head on 2026-12-28.

| Finding | At the pin | Public reference | In the port |
|---|---|---|---|
| F1: `cache` fetched the metadata again and wrote what it got without a check, so a cached repository could hold files that nobody verified (0.24.0 and before; T6) | fixed | [tough#963](https://github.com/awslabs/tough/pull/963) | as fixed upstream; `f1.sh` shows it on 0.24.0 |
| F2: a delegated role that the snapshot does not list ends the loading of the roles after it, so their targets are silently reported as absent (T5) | yes | [tough#960](https://github.com/awslabs/tough/issues/960), open | the roles after it are loaded; a search ends at the missing one (§5.6.7) |
| F3: metadata that expires at the very moment of the update start is accepted; the standard says its expiration "MUST be higher" (T3) | yes | discussed in [tough#287](https://github.com/awslabs/tough/issues/287) | `<` instead of `<=` |
| [F4](#f4-the-stored-root-is-not-used): every load begins with the root that the application ships, and the newer one that the client has stored is not read. Whoever hides the newer root brings the old one back, and with it keys that were revoked (T2a, T2b) | yes | not reported | a load begins with the stored root if that is newer |
| [F5](#f5-a-role-that-two-delegations-name): if two delegations name one role, it is loaded under the first only. Where the search comes to it by the other, it is passed over, and a later role may answer for its targets (T5) | yes | not reported | the search ends there, and the target is reported as absent |
| [F6](#f6-a-role-with-the-name-of-a-trusted-file): without consistent snapshots, the file of a delegated role called `timestamp`, `snapshot` or `latest_known_time` overwrites the client's own file of that name (T2b, T3) | yes | not reported | such a role is refused, `ReservedRoleName` |
| [F7](#f7-a-write-that-stops-in-the-middle): a write to the datastore that stops in the middle leaves a part of the file, which the next load takes for no file, so an older timestamp is accepted (T2b) | yes | not reported | the host replaces a file as a whole; root.json is not deleted first |
| [F8](#f8-a-delegated-role-that-expires-after-the-load): when a target is read, the dates of the delegated roles are not looked at (T3) | yes | not reported | they count too |
| [F9](#f9-a-wildcard-that-matches-a-slash): `*` and `?` in the paths of a delegation match `/`, against tough's own documentation, so a role trusted for `*.txt` can also give `dir/a.txt` (T5) | yes | not reported | they do not match it |
| F10: with consistent snapshots the client asks for a target at `HASH.dir/name`, and saves it under such a name. TUF puts it at `dir/HASH.name` (§5.7.3: "HASH.FILENAME.EXT"), and so do go-tuf and python-tuf, so targets in directories are not found in their repositories | yes | [tough#969](https://github.com/awslabs/tough/issues/969), open | the digest stands before the file name. The other side of it: a repository with such targets that tough's own editor wrote is laid out in the old way, and the port does not find them. And a target path that begins with `/` (which §4.5 advises against), or whose directories lead out of the base URL, is refused with consistent snapshots as it is without them |

Nothing was reported upstream by this work. Upstream asks that security issues go to AWS's vulnerability reporting page and not into a public issue
([CONTRIBUTING.md](https://github.com/awslabs/tough/blob/a2728e8596b9498acbd8cfe0ad7bceefc717eccf/CONTRIBUTING.md)); nothing was sent there either. We treat all of these as ordinary bugs. F4 and F9 are the two that a reader might take for security
bugs; their sections say what each needs and what it does.

`recovery.sh` shows F4 to F9 on unmodified upstream. The tests run the library with a repository made for them. None was made against Bottlerocket or another
application that uses tough.

## F4: the stored root is not used

`load_root` begins with the root that the application passes in ([lib.rs:716-720](https://github.com/awslabs/tough/blob/a2728e8596b9498acbd8cfe0ad7bceefc717eccf/tough/src/lib.rs#L716-L720)). It writes each newer root to root.json ([lib.rs:829-830](https://github.com/awslabs/tough/blob/a2728e8596b9498acbd8cfe0ad7bceefc717eccf/tough/src/lib.rs#L829-L830), [lib.rs:838-839](https://github.com/awslabs/tough/blob/a2728e8596b9498acbd8cfe0ad7bceefc717eccf/tough/src/lib.rs#L838-L839)) but
never reads that file. It also compares the timestamp and snapshot keys with those of the shipped root ([lib.rs:727-736](https://github.com/awslabs/tough/blob/a2728e8596b9498acbd8cfe0ad7bceefc717eccf/tough/src/lib.rs#L727-L736), [lib.rs:855-865](https://github.com/awslabs/tough/blob/a2728e8596b9498acbd8cfe0ad7bceefc717eccf/tough/src/lib.rs#L855-L865)). So:

- **A root that was replaced comes back.** The client has loaded root 2. If a later load is not shown root 2, it trusts root 1 again, with the keys that root 2 revoked.
- **The rollback check is off after a rotation.** If the timestamp or snapshot keys have changed since the shipped root, each load deletes the stored timestamp and snapshot. An older
  timestamp that the present key signed is then accepted, at every load, until the application ships a newer root.

What it takes to make use of it, each case shown by a test:

| Whoever answers the client's requests also has | What the client accepts |
|---|---|
| the timestamp, snapshot and targets keys that root 2 revoked | a forged target |
| the revoked targets key, and the timestamp and snapshot keys that are in use | a forged target |
| the revoked targets key only | nothing |
| no key, but old files of the repository | the old files, until the old timestamp expires |

All of it ends when the shipped root expires. **Why a reader might call it a security bug:** revoking a key is TUF's answer to a stolen one, and here content that only revoked keys signed is
accepted. **Why we treat it as ordinary:** a forged target needs stolen keys and control of the client's downloads, both before the shipped root expires.

Two more differences between tough and the port follow from the fix. A client that is `max_root_updates` roots behind the shipped one gets `MaxUpdatesExceeded` at every load of tough, until the
application ships a newer root; in the port the next load goes on from the stored root. And if a load passes a rotation and ends early, the next load of tough still sees the
rotation, for it compares with the shipped root; the port does not ([spec.md](spec.md), "every rotation has the old timestamp and snapshot deleted").

## F5: a role that two delegations name

`load_delegations` keeps one set of the roles loaded so far for the whole tree and skips a role that is in it ([lib.rs:1350-1354](https://github.com/awslabs/tough/blob/a2728e8596b9498acbd8cfe0ad7bceefc717eccf/tough/src/lib.rs#L1350-L1354), [lib.rs:1440-1442](https://github.com/awslabs/tough/blob/a2728e8596b9498acbd8cfe0ad7bceefc717eccf/tough/src/lib.rs#L1440-L1442)). The second delegation then has no
targets, and `find_target_from_role` goes on to the next role as if the search had been there ([mod.rs:551-571](https://github.com/awslabs/tough/blob/a2728e8596b9498acbd8cfe0ad7bceefc717eccf/tough/src/schema/mod.rs#L551-L571)).

Say targets.json delegates `a/*` to `a`, then `*.txt` to `x`, then `*.txt` to `y`. If `a` also delegates to `x`, for which it needs only the public keys of `x`, the target `t.txt` of `x` is
no longer found. If the delegation to `x` is terminating, the target is reported as absent; if not, the client gets the `t.txt` of `y`. The repository trusts `y` for that path too, but ranks it
after `x`. The port ends the search at such a delegation, as §5.6.7 does when metadata cannot be had, so it gives no other role's target. It may report a target as absent
that TUF would find.

## F6: a role with the name of a trusted file

A delegated role's file is stored under the name it has in the repository ([lib.rs:1367-1375](https://github.com/awslabs/tough/blob/a2728e8596b9498acbd8cfe0ad7bceefc717eccf/tough/src/lib.rs#L1367-L1375), [lib.rs:1435](https://github.com/awslabs/tough/blob/a2728e8596b9498acbd8cfe0ad7bceefc717eccf/tough/src/lib.rs#L1435)). Without consistent snapshots that is the role's name and `.json`, in the same directory as the files that
the client relies on. The test has a role called `latest_known_time`: its file replaces the latest known time, and the clock can then go back by 100 days unnoticed. A role called `timestamp` or
`snapshot` would replace the file of the rollback check in the same way, but the server then has to answer one address in two ways within a load; that was not tested. The repository has to
delegate to a role of such a name. With consistent snapshots the stored name begins with a version, and nothing is replaced.

## F7: a write that stops in the middle

`Datastore::create` truncates the file and then writes it ([datastore.rs:60-70](https://github.com/awslabs/tough/blob/a2728e8596b9498acbd8cfe0ad7bceefc717eccf/tough/src/datastore.rs#L60-L70)), and root.json is deleted before that ([lib.rs:829-830](https://github.com/awslabs/tough/blob/a2728e8596b9498acbd8cfe0ad7bceefc717eccf/tough/src/lib.rs#L829-L830), [lib.rs:838-839](https://github.com/awslabs/tough/blob/a2728e8596b9498acbd8cfe0ad7bceefc717eccf/tough/src/lib.rs#L838-L839)). After a crash or on a full disk a part of the file can
be left. A load takes a stored timestamp or snapshot that it cannot parse for none, and skips the comparison with it. In the test the timestamp goes back from version 10 to 9. The stored snapshot still
stops an older snapshot, so what one crash allows is small. The test limits the size of a file to show that a part of root.json is left, and cuts timestamp.json in half itself.

## F8: a delegated role that expires after the load

A repository that is loaded keeps the earliest date of root, timestamp, snapshot and targets.json ([lib.rs:401-408](https://github.com/awslabs/tough/blob/a2728e8596b9498acbd8cfe0ad7bceefc717eccf/tough/src/lib.rs#L401-L408)), and `read_target` compares the time with that ([lib.rs:475-483](https://github.com/awslabs/tough/blob/a2728e8596b9498acbd8cfe0ad7bceefc717eccf/tough/src/lib.rs#L475-L483)). The dates of
delegated roles are looked at in the load only. If one of them expires while the application keeps the repository open, its targets are still given; a new load refuses it. The documentation of `read_target` says
that it returns an error "if the repository metadata is expired".

## F9: a wildcard that matches a slash

`PathPattern` is compiled with globset's defaults ([mod.rs:977-983](https://github.com/awslabs/tough/blob/a2728e8596b9498acbd8cfe0ad7bceefc717eccf/tough/src/schema/mod.rs#L977-L983)), where `*` and `?` match `/` too. The documentation of the type says that `"*.tgz"` does not match `"targets/foo.tgz"`
([mod.rs:949-967](https://github.com/awslabs/tough/blob/a2728e8596b9498acbd8cfe0ad7bceefc717eccf/tough/src/schema/mod.rs#L949-L967)), and TUF that a path separator SHOULD NOT be matched by a wildcard (§4.5). So a delegated role can give targets in directories that the pattern was not
meant to cover, if no role before it in the search has them.

**Why a reader might call it a security bug:** the paths of a delegation are the limit of what its publisher may give, and here that limit is wider than documented. **Why we treat it as ordinary:** it takes a
publisher that the repository already trusts for a part of its targets, or that publisher's stolen keys. A repository whose patterns are written for the wider reading loses targets with the port.

## Where the port follows upstream and not TUF

These are no findings of this work's claim: T1 to T6 are true of both. `recovery.sh` shows them on
unmodified upstream (K1 to K4), and [spec.md](spec.md) says what they cost:

| | TUF | tough and the port |
|---|---|---|
| K1 | §5.4.3.1: a new timestamp of the version that is trusted already is discarded, and the update ends without an error | it is taken, if nothing in it goes back |
| K2 | §4.3: "clients MUST verify that" `spec_version` "matches the expected version" | it is not looked at |
| K3 | §5.3.3: a client that has "downloaded more than Y number of root metadata files" goes on with the last root ("go to step 5.3.10") | the load ends with an error, `MaxUpdatesExceeded`, also if that root is the newest |
| K4 | §5.6.7: if metadata that a search needs "cannot be downloaded nor validated", the client ends the search and reports "that the target cannot be found" | `load` takes in every delegated role that the snapshot lists. One that cannot be had, is refused, or lists a target outside its paths ends the load with an error, and no target can be read |

K1 and K2 take what TUF does not; K3 and K4 refuse what TUF does not, and cost availability only.

There are smaller ones, which [spec.md](spec.md) describes under "Choices" and "Assumptions and omissions": only SHA-256 is compared; a file that names a key ID twice is refused and not
counted once; a stored file that the current root's threshold does not cover is not compared (T2c); two versions are looked at before the signatures; a role name may stand twice among the
delegations of one file; a target is saved with its digest in the name if the caller wants that; and the application may turn the check of dates off.

A mistake in the port, found by the differential test and not by the proofs: `cache` without a list of targets left out those of delegated
roles. It is corrected. The claim did not say that a cache is complete; since round 1 of the review it does ([spec-changes.md](spec-changes.md)).
