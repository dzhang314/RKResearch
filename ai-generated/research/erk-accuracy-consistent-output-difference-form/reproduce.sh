#!/usr/bin/env bash
set -eo pipefail
R=$(realpath "$1")
if [ "$#" -ge 2 ]; then B=$(realpath "$2"); else B="$R/erk-accuracy-consistency-preserving-rounding"; fi
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1
export PYTHONPATH="$R/erk-accuracy-scalar-minimax-profile:$R/erk-accuracy-external-exact-high-orders:$PYTHONPATH"
python verify.py
python empirical.py --repo "$R" --balanced "$B"
python summarize.py
python compact.py --repo "$R" --balanced "$B"
python compact.py --repo "$R" --balanced "$B" --restore
sha256sum -c REPRODUCE.sha256
