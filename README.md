# tough, ported for ReFlex

The tough case of [ReFlex](https://github.com/reflex-prover/reflex). It has three parts:
- a Verus port of the client of [tough at a2728e85](https://github.com/awslabs/tough/tree/a2728e8596b9498acbd8cfe0ad7bceefc717eccf/tough/src)
  (0.24.1), Bottlerocket's implementation of The Update Framework (TUF);
- a specification of a TUF client that faces an adversarial repository;
- the proofs, scripts and evidence.

**What is verified.** For any bytes from the repository or the network, any program that uses the client's API, one call after the other, and a crash at any call to
the host:
- the trusted root changes only along the chain of signatures that TUF asks for, or to a root that comes with the application and is not older; its version never goes
  back;
- timestamp, snapshot and every targets file are signed by a threshold of different keys, each under the key ID that is calculated from it, and agree with the file
  that lists them. They are unexpired, unless the application turned that check off. Their versions never go back, except where TUF deletes the old file or
  the trusted root changed the role;
- a target is handed out or saved only if it is the one that the first matching role in TUF's search describes;
- a cached repository has only bytes that passed these checks (of two files that belong at one place, the later one is there).

The port carries fixes, so this is a claim about the corrected port, not about upstream as it stands. Errors are always allowed: nothing says
that a good repository is accepted. The specification has not been reviewed by a person.
[property-map.md](docs/ghost-log/tuf/property-map.md) has the claim clause by clause, with the two that are not proved, and
[spec.md](docs/ghost-log/tuf/spec.md) the assumptions and omissions.

The [findings](docs/ghost-log/tuf/findings.md) say which bugs of tough the port fixes. Six of them, F4 to F9, are described there for the first time and have not been reported upstream.

Start with the [case documentation](docs/ghost-log/tuf/README.md).

## Verify

This repository is a submodule of reflex at `cases/tough-ported`. The proofs use ReFlex's framework (`src/protocol/ghost_log_*.rs`) and its
review tools from the reflex checkout around them, so run everything from there. Use the latest stable Verus, installed as reflex's
[`docs/quickstart.md`](https://github.com/reflex-prover/reflex/blob/main/docs/quickstart.md) describes.

```bash
git clone --recurse-submodules https://github.com/reflex-prover/reflex
cd reflex
export VERUS_BIN=/path/to/verus
cases/tough-ported/scripts/tuf/check.sh
cases/tough-ported/scripts/tuf/diff.sh
cases/tough-ported/scripts/tuf/port_diff.sh
cases/tough-ported/scripts/tuf/recovery.sh
python3 cases/tough-ported/scripts/tuf/negative_controls.py
```

Reflex's crate and CI do not include this case, so these scripts are its only checks. `check.sh` also runs reflex's ghost-field and
I/O-boundary lints on it.

## Licenses

ReFlex's code is under the [MIT license](LICENSE). The files under `src/ports/tuf/` are adapted from tough and stay under its licenses, MIT or
Apache-2.0 ([`LICENSE-MIT`](src/ports/tuf/LICENSE-MIT), [`LICENSE-APACHE`](src/ports/tuf/LICENSE-APACHE), [`NOTICE`](src/ports/tuf/NOTICE)).
