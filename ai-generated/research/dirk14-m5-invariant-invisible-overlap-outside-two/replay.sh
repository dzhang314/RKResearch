#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
python3 -B replay.py
for prior in dirk14-m4-corefree-affine-sixth-exclusion dirk14-m4-repeated-fifth-seventh-exclusion; do
  (
    cd "../$prior"
    sha256sum -c SHA256SUMS
    python3 -B replay.py
  )
done
