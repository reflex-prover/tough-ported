# Port audit

`scripts/tuf/port_diff.sh` compares every function of the port with the pinned upstream as tokens, after dropping what Verus erases. A
function is upstream's, or it carries a tag for each kind of change and has a row here with the same tags; a function of upstream that the
port lacks has a `not ported` row. Of the compared functions 6 are as upstream, 43 are changed, 81 are only in the port and 97 are not ported. The behavior of both is compared by `scripts/tuf/diff.sh`.

## Kinds of change

- **T1** Maps and sets are vectors with verified look-ups (`map.rs`). Upstream's iteration order over a `HashMap` is arbitrary; the port's
  is the vector's.
- **T2** JSON, canonical JSON, keys, hashes, globs, URLs, paths and times are the host's (`host.rs`, host-contract.md): their types are
  the host's or plain data, and functions take the host.
- **T3** A function is split, or code that upstream repeats is one function, or a step moves where it commutes with its neighbors. The row
  names the place.
- **T4** An error is its kind (`error.rs`): `context(..)?` is a `match`. Log lines are gone. Where upstream goes on after its own
  serializer failed on a stored file, the port ends the load: a failing host is no reason to skip a rollback check.
- **T5** `async` is gone: a load, a read, a save and a cache are each one future that runs its steps in order, and every `.await` is a call
  to the host. Transport and datastore are reached through `Io`, which holds the host and the journal. The stream adapters are one structure.
- **T6** Arithmetic that could overflow is written so that it cannot.
- **T7** The same steps in the Rust that Verus reads: iterator chains and `for` over references as index loops, `format!` as `concat`,
  results collected into the caller's vector.

Fixes are listed in [findings.md](findings.md).

**Read as the same.** The comparison drops `.await` and `async`, and reads `jiff::Timestamp` and `JiffTimestamp` as `Timestamp`.

## Functions that differ

### lib.rs and cache.rs (`load.rs`, `delegations.rs`, `repository.rs`, `cache.rs`)

| Function | Tags | Difference |
|---|---|---|
| `lib.rs: begin` | T5 | the port's own: records that a cycle begins |
| `lib.rs: check_expired` | F3, T4 | the boundary (F3) |
| `lib.rs: check_not_older` | T1, T3, T4, T7 | upstream's code in `load_snapshot`, moved; the last comparison of targets.json is upstream's second one |
| `lib.rs: cloned` | T7 | `Vec::clone` of the key list |
| `lib.rs: delegated_targets` | T1, T2, T3, T4, T5 | step 5.6.7 of `load_targets`: the delegated roles are loaded and hung below targets.json |
| `lib.rs: deliver` | T5 | the port's own: records that the caller has the whole target |
| `lib.rs: differ` | T7 | `Vec`'s `!=`, by index |
| `lib.rs: earliest` | F8, T7 | upstream's code in `load`: the least of the four expirations, by comparisons (T7), and that of the delegated roles (F8) |
| `lib.rs: fetch_listed` | T3, T4, T5 | upstream's code in `load_snapshot`, `load_targets` and `load_delegations`, once |
| `lib.rs: finish_root` | F7, T1, T3, T5 | steps 5.3.10 and 5.3.11 of `load_root`; key lists are compared by index (T1); root.json is not deleted before it is written (F7) |
| `lib.rs: is_reserved` | T7 | the port's own test |
| `lib.rs: load_delegations` | F2, T1, T3, T4, T5, T7 | a role that the snapshot does not list is skipped, and the ones after it are still loaded (F2); what is below a role is loaded before the role is hung in its place (T3) |
| `lib.rs: load_role` | F6, T2, T3, T4, T5 | the body of the first loop of `load_delegations`; the role's bytes are kept after the checks, not before; a reserved file name is an error (F6) |
| `lib.rs: load_root` | F7, T1, T2, T3, T4, T5, T7 | upstream's function in four: `trusted_root`, `next_root` for each version, `finish_root`, and the loop around them; root.json is not deleted before it is written (F7) |
| `lib.rs: load_snapshot` | T1, T2, T3, T4, T5 | the download and the rollback check are functions (`fetch_listed`, `snapshot_not_older`) |
| `lib.rs: load_targets` | T1, T2, T3, T4, T5, T7 | the targets file itself is loaded in `top_targets`; collects the delegated roles' bytes in a map that it returns, as upstream does through a `&mut` |
| `lib.rs: load_timestamp` | T2, T4, T5 | the stored file is compared in `timestamp_not_older` |
| `lib.rs: named_before` | T1 | the port's own: whether a map would already hold the name |
| `lib.rs: next_root` | T2, T3, T4, T5, T6, T7 | one turn of the loop of `load_root`; the bound is a count of updates, and there is no version after the last number (T6). At either the load ends with an error, as upstream has it at the bound (K3) |
| `lib.rs: parse_url` | T2, T4 | the URL is the host's |
| `lib.rs: right_places` | T3, T4, T5 | the end of `load_targets`: `validate`, and the record that the cycle is loaded |
| `lib.rs: snapshot_not_older` | T2, T3, T4, T5 | upstream's code in `load_snapshot`: the stored file is read, parsed and verified by calls to the host, and compared in `check_not_older`; a host that cannot serialize it ends the load (T4) |
| `lib.rs: timestamp_not_older` | T2, T3, T4, T5 | upstream's code in `load_timestamp`: the stored file is read, parsed and verified by calls to the host; a host that cannot serialize it ends the load (T4) |
| `lib.rs: to_owned` | T7 | `str::to_owned` |
| `lib.rs: top_targets` | T1, T2, T3, T4, T5 | the beginning of `load_targets`, steps 5.6.1 to 5.6.6; the download is `fetch_listed`, and targets.json is written to the datastore as other data |
| `lib.rs: trusted_root` | F4, T1, T2, T3, T4, T5, T7 | the beginning of `load_root`; begins with the stored root if that is newer (F4) |
| `lib.rs: write_metadata_file` | T2, T4, T5 | writes with the journal open |
| `lib.rs: ExpirationEnforcement::is_safe` | T7 | upstream's `From<ExpirationEnforcement> for bool` |
| `lib.rs: Repository::cache` | T1, T2, T4, T5, T7 | iterates by index; the names of upstream's `targets_map` are listed, and one that comes twice is taken once |
| `lib.rs: Repository::cache_metadata` | T2, T4, T5 | nothing else |
| `lib.rs: Repository::cache_metadata_impl` | T2, T4, T5, T7 | writes the bytes that the load verified |
| `lib.rs: Repository::cache_root_chain` | T2, T4, T5, T7 | writes the trusted root; the walk back is in `older_roots` and `older_root` |
| `lib.rs: Repository::cache_target` | T5 | nothing else |
| `lib.rs: Repository::delegated_filename` | T2, T7 | `format!` as `file_name` |
| `lib.rs: Repository::fetch_target` | T2, T3, T4, T5 | `targets_base_url` ends with a slash since `parse_url`, so upstream's test for it is gone (T3) |
| `lib.rs: Repository::load` | T2, T4, T5 | begins by recording that an earlier cycle is over; the settings come as a reference |
| `lib.rs: Repository::older_root` | T2, T3, T4, T5 | one turn of the loop of `cache_root_chain`: the download and upstream's three checks (its version, its own signatures, and that it signs the next newer root); `cache_root_chain` writes |
| `lib.rs: Repository::older_roots` | T2, T3, T4, T5 | the loop of `cache_root_chain` |
| `lib.rs: Repository::output_filename` | F10, T3, T7 | the beginning of `save_target`: the name of the file, with the digest before its last part (F10) or without; `format!` as `insert_digest` |
| `lib.rs: Repository::metadata_and_roots` | T3, T5 | the end of `cache` and of `cache_metadata`, which upstream writes out twice |
| `lib.rs: Repository::in_time` | T3, T4, T5 | the beginning of `read_target`: the check that the metadata has not expired |
| `lib.rs: Repository::read_target` | T2, T3, T4, T5 | the check of the expiration is `in_time`; answers through the journal; the stream comes with its target's name |
| `lib.rs: Repository::save_target` | T2, T4, T5, T7 | the directories and the temporary file are the host's; its beginning and its end are `output_filename` and `into_file` (T3); `find_target` is called as upstream does for the digest prefix |
| `lib.rs: Repository::snapshot_filename` | T7 | `format!` as `file_name` |
| `lib.rs: Repository::target_digest_and_filename` | F10, T7 | the digest stands before the last part of the path (F10); `format!` as `insert_digest` |
| `lib.rs: Repository::targets_filename` | T7 | `format!` as `file_name` |
| `lib.rs: TargetStream::into_file` | T3, T4, T5 | the end of `save_target`: the temporary file is written and put in its place |
| `lib.rs: TargetStream::into_vec` | T5 | `IntoVec::into_vec` of the stream that upstream returns |
| `lib.rs: TargetStream::next` | T5 | `poll_next` of the stream that upstream returns, and the answer that the target is complete |

### datastore.rs

| Function | Tags | Difference |
|---|---|---|
| `datastore.rs: Io::bytes` | T2, T4, T5 | a file that is not there is `None`, as upstream's `NotFound` |
| `datastore.rs: Io::create_root` | F7, T3, T4, T5 | `create` for root.json; the host replaces the whole file (F7) |
| `datastore.rs: Io::create_snapshot` | T3, T4, T5 | `create` for snapshot.json |
| `datastore.rs: Io::create_targets` | T3, T4, T5 | `create` for a targets file, which the client never reads back |
| `datastore.rs: Io::create_timestamp` | T3, T4, T5 | `create` for timestamp.json |
| `datastore.rs: Io::remove_snapshot` | T3, T4, T5 | `remove` for snapshot.json |
| `datastore.rs: Io::remove_timestamp` | T3, T4, T5 | `remove` for timestamp.json |
| `datastore.rs: Io::system_time` | T2, T4, T5 | the lock is gone (T5) |

### io.rs, fetch.rs and transport.rs (`io.rs`)

| Function | Tags | Difference |
|---|---|---|
| `io.rs: append` | T7 | `Vec::extend` |
| `io.rs: fetch_max_size` | T4, T5 | upstream's `max_size_adapter` is the structure's fields |
| `io.rs: fetch_sha256` | T5 | upstream's `DigestAdapter::sha256` is the structure's fields |
| `io.rs: TransportStream::into_temp` | T3, T4, T5 | the loop of upstream's `save_target` that writes the stream to the temporary file |
| `io.rs: TransportStream::into_vec` | T5, T7 | `try_fold` as a loop |
| `io.rs: TransportStream::poll_next` | T4, T5, T6 | upstream's two adapters in one: size first, then digest, as upstream nests them; the sum cannot overflow (T6) |
| `io.rs: TransportStream::too_long` | T3, T4, T5 | the port's own: the end of a download that is too long. Upstream drops the stream; here the journal says so |

### schema/ and target_name.rs

| Function | Tags | Difference |
|---|---|---|
| `schema.rs: check_threshold` | T1, T2, T3, T4, T7 | the loop of upstream's two `verify_role` functions, once |
| `schema.rs: clean_name` | T2, T3, T4 | the normalized path is the host's; the test of its first character is made for every name (T3) |
| `schema.rs: contains_id` | T1 | `Vec::contains` |
| `schema.rs: deserialize_keys` | T2, T3, T7 | de.rs. The host gives the list of keys, and refuses one that names an ID twice (T2); all key IDs are checked when the list is there, and upstream checks each as it comes (T3). Either way the file is refused |
| `schema.rs: Delegations::verify_role` | T2, T3, T4, T7 | finds the role by index; the loop is `check_threshold` |
| `schema.rs: Key::key_id` | T2 | upstream's, in key.rs: the canonical JSON of the key is the host's, and is hashed here |
| `schema.rs: PathHashPrefix::matches_target_name` | T2 | the digest is the host's |
| `schema.rs: PathPattern::matches_target_name` | F9, T2 | the glob is the host's; a wildcard does not match a slash (F9) |
| `schema.rs: PathSet::matches_target_name` | T2, T7 | iterates by index |
| `schema.rs: Role::canonical_form` | T2 | JSON is the host's (T2) |
| `schema.rs: Role::expires` | T2 | a declaration |
| `schema.rs: Role::role_type` | T2 | upstream's constant `TYPE` |
| `schema.rs: RoleType::same` | T1 | upstream derives `Eq` |
| `schema.rs: Root::canonical_form` | T2 | JSON is the host's (T2) |
| `schema.rs: Root::keys` | T3, T7 | upstream's `KeysIter`, collected |
| `schema.rs: Root::role_type` | T2 | upstream's constant `TYPE` |
| `schema.rs: Root::verify_role` | T2, T3, T4 | the loop is `check_threshold` |
| `schema.rs: root_from_slice` | T2, T3 | `serde_json::from_slice` for a root: the host's JSON, then `deserialize_keys`, which upstream runs inside of it |
| `schema.rs: Snapshot::canonical_form` | T2 | JSON is the host's (T2) |
| `schema.rs: Snapshot::role_type` | T2 | upstream's constant `TYPE` |
| `schema.rs: TargetName::new` | T2 | takes a `String` |
| `schema.rs: TargetName::resolved` | T7 | `as_str` written out |
| `schema.rs: TargetName::same` | T3 | upstream derives `Eq` |
| `schema.rs: Targets::canonical_form` | T2 | JSON is the host's (T2) |
| `schema.rs: Targets::earliest_expiration` | F8 | new: the earliest date of a file and of the roles below it |
| `schema.rs: Targets::find_target` | T1, T2 | nothing else |
| `schema.rs: Targets::find_target_from_role` | F2, F5, T1, T2, T4, T7 | iterates by index; a role whose file is not there, or was loaded under another delegation, ends the search (F2, F5) |
| `schema.rs: Targets::role_names` | T7 | appends to the caller's list |
| `schema.rs: Targets::role_type` | T2 | upstream's constant `TYPE` |
| `schema.rs: Targets::target_names` | T3, T7 | upstream's `targets_iter`, collected |
| `schema.rs: targets_from_slice` | T2, T3 | the same for a targets file and the keys that it delegates to |
| `schema.rs: Targets::validate` | T2, T7 | iterates by index |
| `schema.rs: TimestampRole::canonical_form` | T2 | JSON is the host's (T2) |
| `schema.rs: TimestampRole::role_type` | T2 | upstream's constant `TYPE` |

### Files of the port's own

| File | Tags | What it stands for |
|---|---|---|
| `error.rs` | F6, T4 | an error is its kind: the texts, sources and backtraces are gone. One kind is new, `ReservedRoleName` (F6) |
| `map.rs` | T1 | `HashMap`, `HashSet` and `BTreeSet` as vectors with verified look-ups |
| `text.rs` | T7 | string operations that vstd has no specification for, written as loops over characters |

## Not ported

| Of upstream | | Reason |
|---|---|---|
| `lib.rs: encode_filename` | not ported | the host's (host-contract.md) |
| `lib.rs: ExpirationEnforcement::default`, `lib.rs: ExpirationEnforcement::from`, `lib.rs: Limits::default`, `lib.rs: bool::from` | not ported | conversions and defaults of the settings: the port's caller gives them in full |
| `lib.rs: Repository::all_targets`, `lib.rs: Repository::delegated_role`, `lib.rs: Repository::root`, `lib.rs: Repository::snapshot`, `lib.rs: Repository::targets`, `lib.rs: Repository::timestamp` | not ported | accessors: the fields are public in the port |
| `lib.rs: RepositoryLoader::datastore`, `lib.rs: RepositoryLoader::expiration_enforcement`, `lib.rs: RepositoryLoader::limits`, `lib.rs: RepositoryLoader::load`, `lib.rs: RepositoryLoader::new`, `lib.rs: RepositoryLoader::transport` | not ported | the builder: the port's `RepositoryLoader` is a plain structure; transport and datastore are the host's |
| `datastore.rs: DatastorePath::path`, `datastore.rs: Io::create`, `datastore.rs: Io::new`, `datastore.rs: Io::read`, `datastore.rs: Io::remove`, `datastore.rs: Io::write` | not ported | the directory and its locks: the host's files, and one sequential program |
| `io.rs: is_dir`, `io.rs: is_file`, `io.rs: max_size_adapter`, `io.rs: IntoVec::into_vec` | not ported | the adapters' constructors and file tests: fields of `TransportStream`, and the host's |
| `io.rs: DefaultTransport::default`, `io.rs: DefaultTransport::fetch`, `io.rs: DefaultTransport::handle_http`, `io.rs: DefaultTransport::new`, `io.rs: DefaultTransport::new_with_http_settings`, `io.rs: FilesystemTransport::fetch`, `io.rs: FilesystemTransport::open`, `io.rs: Transport::fetch`, `io.rs: TransportError::fmt`, `io.rs: TransportError::kind`, `io.rs: TransportError::new`, `io.rs: TransportError::new_with_cause`, `io.rs: TransportError::source`, `io.rs: TransportError::url`, `io.rs: TransportErrorKind::fmt`, `io.rs: TransportStream::sha256` | not ported | the transports: the host's |
| `schema.rs: DelegatedRole::keys`, `schema.rs: Delegations::key_id`, `schema.rs: Delegations::new`, `schema.rs: Delegations::target_is_delegated`, `schema.rs: PathHashPrefix::new`, `schema.rs: PathPattern::new`, `schema.rs: PathPattern::value`, `schema.rs: Root::key_id`, `schema.rs: Snapshot::new`, `schema.rs: Target::from_path`, `schema.rs: Targets::add_target`, `schema.rs: Targets::clear_targets`, `schema.rs: Targets::delegated_role`, `schema.rs: Targets::delegated_role_mut`, `schema.rs: Targets::delegated_targets`, `schema.rs: Targets::delegated_targets_mut`, `schema.rs: Targets::new`, `schema.rs: Targets::parent_of`, `schema.rs: Targets::remove_target`, `schema.rs: Targets::signed_delegated_targets`, `schema.rs: Targets::targets_map`, `schema.rs: Targets::update_targets`, `schema.rs: TimestampRole::new` | not ported | for building and editing metadata, or accessors: the client does not call them |
| `schema.rs: DelegatedTargets::deref`, `schema.rs: DelegatedTargets::deref_mut`, `schema.rs: PathHashPrefix::from_str`, `schema.rs: PathPattern::deserialize`, `schema.rs: PathPattern::eq`, `schema.rs: PathPattern::from_str`, `schema.rs: PathPattern::serialize`, `schema.rs: TargetName::deserialize`, `schema.rs: TargetName::from_str`, `schema.rs: TargetName::serialize`, `schema.rs: TargetName::try_from` | not ported | conversions and JSON: the host's, or not used by the client |
| `schema.rs: DelegatedTargets::expires`, `schema.rs: DelegatedTargets::filename`, `schema.rs: DelegatedTargets::role_id`, `schema.rs: DelegatedTargets::version`, `schema.rs: Role::filename`, `schema.rs: Role::role_id`, `schema.rs: Role::version`, `schema.rs: Root::filename`, `schema.rs: Root::version`, `schema.rs: Signed::delegated_targets`, `schema.rs: Signed::targets`, `schema.rs: Snapshot::filename`, `schema.rs: Snapshot::version`, `schema.rs: Targets::filename`, `schema.rs: Targets::version`, `schema.rs: TimestampRole::filename`, `schema.rs: TimestampRole::version` | not ported | used by the editor only, or a plain field |
| `schema.rs: KeysIter::next`, `schema.rs: Targets::targets_iter` | not ported | collected: `Root::keys`, `Targets::target_names` |
| `editor/` | not ported | the publisher's side: writing and signing repositories |
| `sign.rs` | not ported | signing |
| `key_source.rs` | not ported | signing keys |
| `http.rs` | not ported | the HTTP transport, its retries and range requests: the host's |
| `urlpath.rs` | not ported | file URLs, for the transports and the editor |
| `schema.rs: extra_skip_type` | not ported | JSON (host): the fields that the client does not know |
| `schema/ser.rs` | not ported | JSON (host) |
| `schema/decoded.rs` | not ported | hex and PEM in JSON (host) |
| `schema/key.rs` | not ported | keys, their canonical form and signature schemes (host); but for `Key::key_id`, see above |
| `schema/spki.rs` | not ported | key encodings (host) |
| `schema/error.rs` | not ported | errors of the above |

## The drivers

Not port code, and not compared: `host.rs` (the host contract), `coupling.rs` (the journal: every crossing goes through it), `given.rs` (what a
call gives out, as a specification), `client.rs` (the application that calls the API in any order), `exec_bridge.rs` (the theorem),
`contracts.rs` and `published.rs` (the contracts and definitions said a second time).
