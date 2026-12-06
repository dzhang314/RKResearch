#!/usr/bin/env bash
set -euo pipefail
HERE="$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)"
R="${1:-$(dirname "$HERE")}"
R="$(CDPATH= cd -- "$R" && pwd)"
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1
PYTHON="${PYTHON:-python3}"
TMP="$(mktemp -d)"
trap 'rm -rf -- "$TMP"' EXIT
"$PYTHON" "$HERE/replay.py" --repo "$R" --out "$TMP/nonpolynomial.json.gz"
"$PYTHON" "$HERE/verify.py" "$TMP/nonpolynomial.json.gz"
"$PYTHON" "$HERE/flat-control.py"
