#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
for packet in \
    dirk14-m4-rank-three-corefree-anchored-quartic \
    dirk14-m4-rank-three-corefree-omitted-clock \
    dirk14-m4-rank-three-corefree-minimal-prefix \
    dirk14-m4-rank-three-corefree-four-head-pencil-exclusion \
    dirk14-m4-rank-three-corefree-exactly-five-heads \
    dirk14-m4-rank-three-corefree-two-core-exclusion
do
    (cd "$here/../$packet" && sha256sum -c SHA256SUMS && python3 -B replay.py)
done
