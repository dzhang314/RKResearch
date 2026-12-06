#!/usr/bin/env bash
set -euo pipefail
HERE="$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)"
R="${1:-$(dirname "$HERE")}"
R="$(CDPATH= cd -- "$R" && pwd)"
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1
PYTHON="${PYTHON:-python3}"
"$PYTHON" "$HERE/revalidate.py" --repo "$R" --expected "$HERE/expected.json"
