#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
r="../dirk14-m5-disjoint-invariant-quintic-constant-remainder/replay.py"
printf "%s  %s\\n" 9b8ab309685ff30362da45caf7e2eaf21e99813beb9fadad202c20ed6fda3f26 "$r" | sha256sum -c -
python3 -B "$r"
