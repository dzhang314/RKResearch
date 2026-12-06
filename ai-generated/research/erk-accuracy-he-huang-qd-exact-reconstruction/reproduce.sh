#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
if [ "$#" -ge 1 ]; then prior="$1"; else prior=../erk-accuracy-geometric-continuum-holdout; fi
if [ "$#" -ge 2 ]; then external="$2"; else external=../erk-accuracy-external-exact-high-orders; fi
prior="$(realpath "$prior")"
external="$(realpath "$external")"
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1
export PYTHONPATH="$external:$(printenv PYTHONPATH || true)"
sha256sum -c INPUTS.sha256
python qd.py 4 6 8 10 12
python audit-qd.py
python empirical-qd.py --prior "$prior" --external "$external"
sha256sum -c REPRODUCE.sha256
