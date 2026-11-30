#!/usr/bin/env bash
set -euo pipefail
here=$(cd -- "$(dirname -- "$0")" && pwd)
old="$here/../dirk14-m5-disjoint-quartic-reverse-fourth"
(cd "$old"
 printf '%s  %s\n' 77b1a373db7636be9f803fcc5be8fff3bf93cd881472f16f186abcafaf1f90cb SHA256SUMS | sha256sum -c --strict
 sha256sum -c --strict SHA256SUMS
 python3 -B replay.py)
