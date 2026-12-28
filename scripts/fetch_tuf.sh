#!/usr/bin/env bash
# Fetch upstream by the pinned commit.
set -euo pipefail
cd "$(dirname "$0")/../third_party"
url=$(sed -n 's/^url=//p' tuf.lock)
commit=$(sed -n 's/^commit=//p' tuf.lock)
[[ -d tuf/.git ]] || git init -q tuf
if [[ $(git -C tuf rev-parse HEAD 2>/dev/null || true) != "$commit" ]]; then
    git -C tuf fetch -q --depth 1 "$url" "$commit"
    git -C tuf checkout -q --detach FETCH_HEAD
fi
git -C tuf diff --quiet HEAD -- || { echo "Modified upstream tree" >&2; exit 1; }
echo "tough @ $(git -C tuf rev-parse HEAD)"
