#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
for packet in \
    dirk14-m4-rank-three-corefree-rational-head \
    dirk14-m4-rank-three-corefree-exactly-five-heads \
    dirk14-m4-rank-three-corefree-two-core-exclusion \
    dirk14-m4-rank-three-corefree-one-core-no-pole-exclusion \
    dirk14-m4-rank-three-corefree-active-pole-exclusion
do
    (cd "$here/../$packet" && sha256sum -c SHA256SUMS && python3 -B replay.py)
done
