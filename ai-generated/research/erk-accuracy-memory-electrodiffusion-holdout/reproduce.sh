#!/bin/sh
set -eu
BASE=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
SOURCE=$(CDPATH= cd -- "$1" && pwd)
cd "$BASE"
export OPENBLAS_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
(cd "$SOURCE" && sha256sum -c "$BASE/INPUTS.sha256")
sha256sum -c SHA256SUMS
python models.py
python audit.py --source "$SOURCE"
python prepare.py --source "$SOURCE"
python program.py --workers 2
python run.py local --workers 3
python run.py global --workers 3
python run.py gather
python physical_compare.py --workers 3
python guard_diagnostic.py
python global_interval.py --workers 3
python analyze.py
python replay.py
sha256sum -c SHA256SUMS
