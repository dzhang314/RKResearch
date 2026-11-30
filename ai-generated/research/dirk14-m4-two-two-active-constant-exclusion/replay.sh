#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
python3 -B verify_inputs.py
python3 -B replay.py
(
  cd ../dirk14-m4-two-two-offgrid-no-head-exclusion
  sha256sum -c SHA256SUMS
  bash replay.sh
)
