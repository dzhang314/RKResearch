#!/usr/bin/env bash
set -eo pipefail
R=$(realpath "$1")
if [ "$#" -ge 2 ]; then W=$(realpath "$2"); else W="$R/erk-accuracy-fixed-rhs-work"; fi
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1
python analyze.py --repo "$R" --work "$W"
sha256sum -c REPRODUCE.sha256
