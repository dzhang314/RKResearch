#!/usr/bin/env bash
set -euo pipefail
HERE="$(cd "$(dirname "$0")" && pwd)"
R="$(cd "${1:-$(dirname "$HERE")}" && pwd)"
B="$(cd "${2:-$R/erk-accuracy-memory-electrodiffusion-holdout}" && pwd)"
C="$(realpath "${3:-$R/erk-accuracy-high-order-long-adaptive/controller.py}")"
TMP="$(mktemp -d)"
trap 'rm -rf "$TMP"' EXIT
cp "$HERE"/{design.py,design.json,input-hashes.json,predict.py,measure.py,analyze.py,global_prediction.py,SECONDARY-DESIGN.md,SECONDARY-DESIGN.sha256,EXPECTED.sha256} "$TMP/"
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1
cd "$TMP"
sha256sum -c SECONDARY-DESIGN.sha256
python -u predict.py --repo "$R" --models "$B"
cmp PREDICTION-FREEZE.sha256 "$HERE/PREDICTION-FREEZE.sha256"
sha256sum -c PREDICTION-FREEZE.sha256
python -u measure.py --repo "$R" --models "$B" --controller "$C"
python analyze.py --repo "$R" --models "$B"
python global_prediction.py --repo "$R" --models "$B"
sha256sum -c EXPECTED.sha256
