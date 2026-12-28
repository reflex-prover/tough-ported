# tough: coupling

The client holds one ghost journal, in `Io` ([coupling.rs](../../../src/ports/tuf/coupling.rs)): the log, what came in (files, parts of files that were
cut off, failures and readings of the clock), and the messages that went out. Every action is one closed segment of the log: its trigger, one `Set` of the whole state, its message if it has one, and the close.
`Io` wraps the host, so no code of the port reaches the network, the datastore or the caller's directories past the journal.

| Obligation | Where it stands |
|---|---|
| StateMatch | `Io::at`: the log's trusted state is what the datastore's files say (`on_disk`). `Repository::inv`: a loaded repository holds the files and documents of the current cycle; `TargetStream::of`: an open stream belongs to a target that was looked up, has not ended, and answers a request for it that was made in this cycle |
| IOMatch | `Io::at`: what came in is what the log takes, plus the one input in hand; it is what the host heard (`Host::heard`); what went out is what the log gives; the host was asked for the files that the log asks for, once each (`Host::requests`), and has written for the caller the files that the log puts there, once each (`Host::written`) |
| LogLegal | `record`, `store`, `unstore`, `answer`, `persist`, `write_out`: each needs the guard of its action |
| Growth | `Io::follows` in every contract; `Io::went` says to which part of the work (a load, a target, a copy) the new actions belong |
| Composition | `theorem_exec_tuf` in [exec_bridge.rs](../../../src/ports/tuf/exec_bridge.rs): the client's log and that of a publisher of exactly what came in are a run (`theorem_exec_run`), so a behavior of the system that ends as the log does (`theorem_compose`), and that is safe (`theorem_safe`) |

## When an action is recorded

| Kind | Order |
|---|---|
| The client asks for a file | The segment `Ask` is opened, the host is asked for exactly that address, and it is closed. The download that the host gives is bound to this action (`request_of`). What comes of it answers the action, up to its end, its failure or `stop` |
| A file arrives | It is in hand from the end of the download until an action takes it: accepted, delivered, saved, or `Discard` with the reason |
| A download fails, or is too long | The failure, or the part that the client has, is in hand until `NoFile` or `Cut` takes it |
| The clock is read | The reading is in hand until it is stored (`Clock`), or passed over with the reason (`Unused`) |
| A write to the datastore | The segment is opened first, the host is asked for exactly the change that it allows, then it is closed. If the host fails and the file has not changed, the segment is taken back (`close_or_undo`) |
| A file for the caller | The same; a failure takes the segment back. What had come in is then given up with the reason (`Discard`), and a copy that failed is recorded as `Torn`, which the guard allows only for a copy that the client may make |
| An answer | Recorded with the return value: a complete target, or "not there" |
| A load, a read or a copy ends in an error | The reason is the last action (`Discard`, `NoFile`, `Cut`, `Stale`, `Frozen`, `Enough`, `NoRoot`, `Misplaced` and the like), unless a call to the client's own machine failed, or a place is no good, while no metadata file was awaited. A target that was asked for is heard to its end first, unless its own file cannot be made or written (`drops`) |

A restart reads the datastore again (`Io::new` begins the log at what it says; `Restart` ends a cycle within a run). The log needs no truncation: at every host call the
datastore holds the state of the log, or that of its open segment.

## Not recorded

- Parts of a target before its end. `told` says what the caller was given of each stream.
- The targets files that the client writes to the datastore and never reads (`store_other`).
- A call to the client's own machine that failed while nothing was in hand: the error names the call (`Env.fails`), and no action does.
