#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
python3 -B replay.py
for p in dirk14-m5-invisible-class-reflected-contacts \
         dirk14-m5-invisible-early-pole-exclusion \
         dirk14-m5-invisible-middle-pole-cubic-list \
         dirk14-m5-invisible-later-pole-first-diagonal \
         dirk14-m5-invisible-later-pole-exclusion \
         dirk14-m5-invisible-very-late-first-five \
         dirk14-m5-invisible-between-two-three \
         dirk14-m5-invisible-between-one-exclusion \
         dirk14-m5-invisible-through-sixth-no-head \
         dirk14-m5-invisible-between-four-diagonal; do
  (
    cd "../$p"
    echo "== $p =="
    sha256sum -c SHA256SUMS
    python3 -B replay.py
  )
done
