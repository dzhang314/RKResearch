#!/usr/bin/env bash
# Fresh independent replay without modifying the archived experiment.
set -euo pipefail
HERE="$(cd "$(dirname "$0")" && pwd)"
(cd "$HERE" && sha256sum -c SHA256SUMS)
DEST="$(mktemp -d "${TMPDIR:-/tmp}/rk-near-precision.XXXXXXXX")"
cp "$HERE"/{design.json,models.json,tableaux.json.gz,DESIGN.sha256,EXPECTED.json,families.py,rkstep.py,truth.py,algebra.py,scalar_grouped.py,symbolic.py,run.py,analyze.py,extras.py,verify.py} "$DEST/"
cd "$DEST"
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1
sha256sum -c DESIGN.sha256
python truth.py
python algebra.py
python scalar_grouped.py
python symbolic.py
python run.py --models 0 6 1 7 2 > run-a.log & PA=$!
python run.py --models 3 8 4 9 5 > run-b.log & PB=$!
wait "$PA"; wait "$PB"
python analyze.py
python extras.py
python verify.py
echo "Full regenerated evidence: $DEST"
