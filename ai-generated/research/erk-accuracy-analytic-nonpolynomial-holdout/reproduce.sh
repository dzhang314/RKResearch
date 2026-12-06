#!/bin/sh
set -eu
BASE=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
SOURCE=$(CDPATH= cd -- "${1:-$BASE/..}" && pwd)
export OPENBLAS_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
(cd "$SOURCE" && sha256sum -c "$BASE/INPUTS.sha256")
cd "$BASE"
python -B models.py
python -B analytic_program.py --workers 2 > references.log
python -B analytic_audit.py --source "$SOURCE" --write
python -B analytic_run.py --method-source "$SOURCE/erk-accuracy-memory-electrodiffusion-holdout" --write
python -B replay.py
