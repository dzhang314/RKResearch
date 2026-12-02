#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
for d in dirk14-m5-corefree-cubic-hiding \
  dirk14-m4-invariant-fourth-corefree-active-zero \
  dirk14-m4-rank-three-fifth-ingress \
  dirk14-m4-rank-three-corefree-{rational-head,one-core-no-pole-exclusion,active-pole-exclusion,anchored-quartic,omitted-clock,head-count,minimal-prefix,four-head-pencil-exclusion,exactly-five-heads,two-core-exclusion}; do
  printf '\n--- %s ---\n' "$d"
  (
    cd "$d"
    sha256sum -c SHA256SUMS
    if [[ -f replay.py ]]; then
      python3 -B replay.py
    fi
  )
done
