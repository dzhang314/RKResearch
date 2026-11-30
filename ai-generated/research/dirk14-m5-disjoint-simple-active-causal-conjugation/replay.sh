#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
r="../dirk14-m5-disjoint-simple-active-one-missing-ratio/replay.py"
printf "%s  %s\\n" c081f4c97c1496f7163bfdb6457b841ecb8702284ff0af158c1c918f7e4cd3d0 "$r" | sha256sum -c -
python3 -B "$r"
