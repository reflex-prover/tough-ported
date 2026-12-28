# tough: host contract

What the port leaves to others: the trait `Host` in [host.rs](../../../src/ports/tuf/host.rs), said a second time as `Platform` in
[contracts.rs](../../../src/ports/tuf/contracts.rs); `scripts/tuf/host_lint.py` checks that no item of either has a body, so an implementer has to give each. Any call that can fail may fail, and go on failing. `Env.fails` is the set of the calls that
may; a failure says that its call is in the set, for a canonical form and an address with the document or the address that it was about. Nothing is assumed of the repository, its mirrors or the network.

| Provider | Contract | Checked by |
|---|---|---|
| The other side | Nothing: any bytes, in any order, any number of times | |
| JSON (`serde_json`, the types' `Deserialize`) | What a file says is a function of its bytes; a freshly parsed targets file has no loaded roles. What `*_to` writes reads back as the same document. A list of keys is a map: a file that names one key ID twice in a list is malformed. Upstream's parser is stricter than TUF in three more places: it refuses a root without `consistent_snapshot`, `hashes` without `sha256`, and a delegated role with neither `paths` nor `path_hash_prefixes`. Nothing is assumed of whether the key IDs are right: the port checks them ([de.rs](../../../src/ports/tuf/schema/de.rs)) | `diff.sh`, on every document it serves or stores. It makes files with a key under a made-up ID, under its own and a made-up one, and twice under its own; its host reads the keys without upstream's check, so that it is the port's that refuses the first two |
| A key (`Key`) | `text` is its canonical JSON (§4.2.1), of which the key ID is the SHA-256. `form` is what tough's `==` compares when it looks for a rotation: the type, the scheme, the octets of the public key, and other fields | `diff.sh` compares the hash of each `text` with upstream's `key_id` |
| Canonical JSON (`olpc-cjson`) | A function of the document, extra fields included | `diff.sh`, through the signatures |
| Signatures (`aws-lc-rs`) | Whether a signature verifies is a function of the key, the data and the signature | `diff.sh` |
| SHA-256, hex | Functions of the octets, whatever the pieces they come in | `diff.sh` |
| Globs (`globset`) | Whether a pattern matches is a function of pattern and path; a wildcard does not match `/` (§4.5) | `diff.sh` |
| `encode_filename`, `normalize` (`typed-path`) | Functions of the name | `diff.sh` |
| The datastore directory | Nobody else writes there. `replace` leaves the old file or the new one, `remove` the old file or none, also after an error or a crash. `read` says what is there | `diff.sh` compares its files with upstream's after every call |
| The clock | Any value at any time, added to `heard` | `diff.sh` sets it back and forth |
| The transport | A stream gives what it gives; a part is not empty; at its end the file is what its parts add up to. `heard` is a ghost list of what it has given: a file when it ends, a failure, and a download that the client breaks off (`stop`); only these calls and the clock add to it. `requests` is a ghost list of the addresses that it was asked for; only `fetch` adds to it. A stream answers the last request at the moment it is given (`request_of`), and is under way until its end, its failure or `stop` | |
| URLs (`url`) | A base address that ends with a slash and a name make the address of that file (`Place`: the base and the names). `below`, whether an address begins with the base, is a function of both. `as_joined` says that an address was made by `url_join`; one that `url_push_slash` made is a base and nothing to fetch | `diff.sh` compares every URL asked for |
| The caller's directories | `persist` puts a whole file in its place or fails; `write_file` may leave a part of the file when it fails. `written` is a ghost list of the files that were put there, each with its place and what is in it, or that its writing failed; only these two calls add to it, and a failed `persist` does not. `canonicalize` gives the same path with every link followed (`leads_to`), `path_join` the place of a name in a directory (`joined`), `path_parent` the directory of a path, or that it has none, `path_starts_with` whether one path is another or below it (`inside`), also when the answer is no. `is_dir` says that there was a directory when it looked (`is_there`), or that there was none (`no_dir`); one that was there, or was made, stays there | `diff.sh`, `recovery.sh` |
| The start of a run | `own_datastore`: the datastore is empty, or this client wrote it. Precisely: no stored timestamp or snapshot names a key ID twice, and tough never writes one that does | premise of the theorem |
| The application | It ships its trusted roots, and it knows whether it asks for expired metadata. It drops a repository and its streams before the next load on the same datastore | the driver `Session` keeps to it |
| Allocation | Succeeds | |

A crash is a host whose calls all fail from some moment on, so the theorem covers a crash at every call. A new process on the same directory is
the operation `Restart`.

Every call that reaches outside takes the log, and is allowed only while the log says so:

| Call | Required |
|---|---|
| `fetch` | The open segment is `Ask`, for exactly this address (`may_ask`), and `url_join` made it (`as_joined`) |
| `next` | The client waits for the file, the stream is the answer to the request that the log has for it, it is under way, and what has come of it is within its limit (`may_take`) |
| `stop` | The same, but for the limit (`awaits`) |
| `replace`, `remove` | The open segment allows exactly the new content of the datastore (`may_store`). Beside the four files of the trusted state only a targets file goes in that was accepted in this cycle, under its name (`may_keep`) |
| `persist` | The open segment hands out exactly this target, under this name in the caller's directory (`may_save`). The path is that name joined to that directory (`joined`), so a link that is there is replaced and not followed. The place is in that directory or below it with every link followed, and the temporary file lies beside it |
| `create_dir_all`, `temp_in`, `write_file` | At or below a directory that the caller named (`named`; the premise `names_dirs` of the theorem says that the directories in the program are such) |
| `write_file` | The open segment hands out exactly this copy (`may_copy`), its directory is there, and the path is its name joined to that directory (`joined`) |
| `url_join` | The base ends with a slash: otherwise the name would take the place of its last part |
| `url_push_slash` | The address ends without one: with two it is another address |

A temporary file is the host's to remove when the port drops it. `scripts/tuf/host.rs` is the host of the differential test. It implements the trait with upstream's own types and functions, and checks the
obligations above while it runs.

Not ported: the editor and signing (`editor/`, `sign.rs`, `key_source.rs`), the HTTP and file transports (`http.rs`, `transport.rs`, `urlpath.rs`), logging, the texts of
errors, and what the host's JSON and signatures use: `schema/key.rs` (but for `key_id`), `schema/decoded.rs`, `schema/ser.rs`, `schema/spki.rs`, and in
`schema/de.rs` the walk over a JSON map (its check of the key IDs is ported). [port-audit.md](port-audit.md) lists every function.
