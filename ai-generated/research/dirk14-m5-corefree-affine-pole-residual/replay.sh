#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
for d in dirk14-m5-corefree-local-grade-nine-refund dirk14-m5-corefree-cubic-hiding \
  dirk14-m5-corefree-hidden-rank-branches dirk14-m4-invariant-fourth-five-head \
  dirk14-m4-invariant-fourth-physical-prefix dirk14-m4-invariant-fourth-corefree-active-zero \
  dirk14-m4-corefree-first-five-exclusion dirk14-m4-corefree-affine-sixth-exclusion \
  dirk14-m4-rank-three-corefree-{anchored-quartic,omitted-clock}; do
  printf '\n--- %s ---\n' "$d"
  (
    cd "$d"
    sha256sum -c SHA256SUMS
    if [[ -f replay.py ]]; then
      python3 -B replay.py
    fi
  )
done
