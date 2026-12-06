#!/usr/bin/env bash
set -eo pipefail
R=$(realpath "$1")
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1
export PYTHONPATH="$R/erk-accuracy-scalar-minimax-profile:$PYTHONPATH"
python verify.py
python prepare.py --repo "$R"
python compare.py --repo "$R"
python summarize.py
sha256sum -c REPRODUCE.sha256
