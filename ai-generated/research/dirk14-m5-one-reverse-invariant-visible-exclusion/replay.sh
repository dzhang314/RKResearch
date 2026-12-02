#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
python3 -B replay.py
cd ..
for d in dirk14-m5-corefree-cubic-hiding dirk14-m4-invariant-fourth-corefree-active-zero \
  dirk14-m5-corefree-complete; do
  printf '\n--- %s ---\n' "$d"
  (
    cd "$d"
    sha256sum -c SHA256SUMS
    if [[ "$d" = dirk14-m5-corefree-complete ]]; then bash replay.sh; else python3 -B replay.py; fi
  )
done
