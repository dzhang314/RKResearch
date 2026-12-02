#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
(
  cd ../dirk14-m4-all-active-seventh-exclusion
  sha256sum -c SHA256SUMS
  python3 -B replay.py
)
