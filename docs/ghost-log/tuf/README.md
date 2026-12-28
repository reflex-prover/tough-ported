# tough: TUF client

- **Implementation:** [tough](https://github.com/awslabs/tough), commit `a2728e8596b9498acbd8cfe0ad7bceefc717eccf` (2026-12-04, 0.24.1).
- **Component:** the client in `tough/src/`: `lib.rs`, `cache.rs`, `datastore.rs`, `io.rs`, `fetch.rs`, `target_name.rs`, and what it uses of
  `schema/` (`verify.rs`, `mod.rs`, `iter.rs`, `de.rs`: the check of key IDs). The repository editor and signing are not ported.
- **Entry points:** `RepositoryLoader::load`; `Repository::read_target` and the stream it returns, `save_target`, `cache`, `cache_metadata`.
- **Host:** the transport, the datastore directory, the clock, the caller's directories, JSON, SHA-256, signatures, globs, URLs and paths. See
  the [host contract](host-contract.md).
- **Specification:** [spec.md](spec.md). Not reviewed by a person.
- **Claim:** [property-map.md](property-map.md), proved by `theorem_exec_tuf`. Whatever a repository or a network serves, the client's trusted
  metadata moves only as TUF allows, across restarts too, and a target it hands out is the one the trusted delegations name.
- **Results and checks:** [verification-summary.md](verification-summary.md), [gate.md](gate.md).
- **Findings:** [findings.md](findings.md). F4 to F9 are described there for the first time and have not been reported upstream.
