#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
python3 -B replay.py
cd ..
for d in dirk14-m5-corefree-{cubic-hiding,hidden-rank-branches,affine-pole-residual} \
  dirk14-m4-rank-three-corefree-{rational-head,active-pole-exclusion,exactly-five-heads,two-core-exclusion}; do
  printf '\n--- %s ---\n' "$d"
  (
    cd "$d"
    sha256sum -c SHA256SUMS
    if [[ -f replay.py ]]; then
      python3 -B replay.py
    fi
  )
done
