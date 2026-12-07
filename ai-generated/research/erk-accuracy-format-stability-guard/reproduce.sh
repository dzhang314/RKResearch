#!/usr/bin/env bash
set -euo pipefail
here="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)"
research="${1:-$(cd -- "$here/.." && pwd)}"
export PYTHONDONTWRITEBYTECODE=1
export OPENBLAS_NUM_THREADS=1
python3 "$here/verify_origin.py" --repo "$research"
python3 "$here/guard.py" --repo "$research" --expected "$here/expected.json"
