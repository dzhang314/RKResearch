#!/usr/bin/env bash
set -eo pipefail
R=$(realpath "$1")
if [ "$#" -ge 2 ]; then S=$(realpath "$2"); else S="$R/erk-accuracy-canonical-conditioning-empirical"; fi
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1
export PYTHONPATH="$R/erk-accuracy-scalar-minimax-profile:$R/erk-accuracy-external-exact-high-orders:$PYTHONPATH"
python verify.py
python prepare.py --repo "$R" --conditioning-source "$S"
python leakage_compare.py --conditioning-source "$S"
python ode_compare.py --repo "$R" --conditioning-source "$S"
sha256sum -c REPRODUCE.sha256
