#!/usr/bin/env bash
set -euo pipefail
R=$(realpath "$1")
if [ "$#" -ge 2 ]; then TS=$(realpath "$2"); else TS="$R/erk-accuracy-tree-conditioning-empirical"; fi
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1
export PYTHONPATH="$R/erk-accuracy-scalar-minimax-profile:$R/erk-accuracy-external-exact-high-orders:${PYTHONPATH:-}"
python verify.py
python prepare.py --repo "$R"
python grade_balance.py --repo "$R" --tree-source "$TS"
python empirical.py --repo "$R"
python summarize.py
sha256sum -c REPRODUCE.sha256
