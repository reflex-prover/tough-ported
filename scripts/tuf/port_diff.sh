#!/usr/bin/env bash
# Every function of the port is upstream's token for token, or tagged and listed in port-audit.md.
set -euo pipefail
source "$(dirname "$0")/reflex.sh"
cd "$CASE"
scripts/fetch_tuf.sh
python3 -I scripts/tuf/port_diff.py third_party/tuf/tough/src
