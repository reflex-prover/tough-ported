#!/usr/bin/env bash
# Recovery-path witnesses on unmodified tough, independent of the Verus port.
set -euo pipefail
cd "$(dirname "$0")/../.."
export CARGO_TARGET_DIR=${CARGO_TARGET_DIR:-$PWD/scripts/tuf/target}
scripts/fetch_tuf.sh
cargo +1.100.1 run --locked --manifest-path scripts/tuf/Cargo.toml --bin recovery
scripts/tuf/f1.sh
