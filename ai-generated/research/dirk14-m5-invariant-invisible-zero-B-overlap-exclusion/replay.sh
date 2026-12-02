#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
python3 -B replay.py
for p in dirk14-m4-dormant-fifth-gaussian-exclusion \
         dirk14-m4-all-active-seventh-exclusion \
         dirk14-m4-repeated-fifth-seventh-exclusion; do
  (
    cd "../$p"
    echo "== $p =="
    sha256sum -c SHA256SUMS
    python3 -B replay.py
  )
done
