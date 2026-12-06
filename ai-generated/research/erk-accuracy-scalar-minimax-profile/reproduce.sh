#!/usr/bin/env bash
set -eo pipefail
R=$(realpath "$1")
extra=()
if [ "$#" -ge 2 ]; then extra=(--lane "$(realpath "$2")"); fi
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1
export PYTHONPATH="$R/erk-accuracy-external-exact-high-orders:$PYTHONPATH"
python test.py
python rk4_scalar_infimum.py
python prepare.py --repo "$R" "${extra[@]}"
python optimize.py
python compare.py --repo "$R" "${extra[@]}"
python panel_summary.py
sha256sum -c REPRODUCE.sha256
