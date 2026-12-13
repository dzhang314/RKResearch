#!/usr/bin/env bash
set -euo pipefail
test "$#" -eq 0
here="$(cd "$(dirname "$0")" && pwd)"
(
  cd "$here"
  sha256sum --check --strict --status SHA256SUMS
)
export PYTHONHASHSEED=0
export PYTHONDONTWRITEBYTECODE=1
exec timeout -s KILL 15s python3 -B "$here/first3.py"
