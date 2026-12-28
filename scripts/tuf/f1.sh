#!/usr/bin/env bash
# F1 on the release before upstream's fix (0.24.0): the witness must fail there, with its own words. recovery.sh runs it on the pin, where it passes.
set -euo pipefail
cd "$(dirname "$0")"
old=$(mktemp -d)
trap 'rm -rf "$old"' EXIT
git init -q "$old/tuf"
git -C "$old/tuf" fetch -q --depth 1 https://github.com/awslabs/tough.git 98d8eb8b2ce63515d9b4981c938ef6453c5b5771
git -C "$old/tuf" checkout -q --detach FETCH_HEAD
cp recovery.rs repo.rs "$old/"
sed -e 's|../../third_party/tuf/|tuf/|' -e '/^name = "diff"$/,/^path/d' Cargo.toml | awk '/^\[\[bin\]\]$/ { getline n; if (n == "") next; print; print n; next } { print }' > "$old/Cargo.toml"
cp "$old/tuf/Cargo.lock" "$old/Cargo.lock"
out=$(CARGO_TARGET_DIR="${CARGO_TARGET_DIR:-$PWD/target}/old" cargo +1.100.1 run -q --manifest-path "$old/Cargo.toml" --bin recovery -- F1 2>&1) && { echo "$out"; echo "the witness passes on 0.24.0" >&2; exit 1; }
grep -F "the cache holds a root file that nobody verified" <<< "$out" || { echo "$out"; exit 1; }
echo "F1: shown on $(git -C "$old/tuf" rev-parse HEAD) (0.24.0)"
