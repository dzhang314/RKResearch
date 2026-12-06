#!/bin/sh
set -eu
BASE=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
SOURCE=$(CDPATH= cd -- "${1:-$BASE/..}" && pwd)
export OPENBLAS_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
export PYTHONPATH="$SOURCE/erk-accuracy-analytic-nonpolynomial-holdout${PYTHONPATH:+:$PYTHONPATH}"
(cd "$SOURCE" && sha256sum -c "$BASE/INPUTS.sha256")
cd "$BASE"
python -B transport_panel.py --source "$SOURCE" --write
python -B transport_structural.py --source "$SOURCE" --write
python -B verify_chart_example.py
python -B replay.py
