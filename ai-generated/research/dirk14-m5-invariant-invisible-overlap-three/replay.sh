#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
python3 -B replay.py
(
  cd ../dirk14-m4-corefree-first-five-exclusion
  sha256sum -c SHA256SUMS
  python3 -B replay.py
)
