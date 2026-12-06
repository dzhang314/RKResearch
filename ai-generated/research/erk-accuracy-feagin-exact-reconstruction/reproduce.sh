#!/usr/bin/env bash
set -euo pipefail
# Run in a disposable copy to regenerate output files without altering evidence.
cd "$(dirname "$0")"
base=../erk-accuracy-geometric-continuum-holdout
ext=../erk-accuracy-external-exact-high-orders
qd=../erk-accuracy-he-huang-qd-exact-reconstruction
if [ "$#" -ge 1 ]; then base="$1"; fi
if [ "$#" -ge 2 ]; then ext="$2"; fi
if [ "$#" -ge 3 ]; then qd="$3"; fi
base="$(realpath "$base")"
ext="$(realpath "$ext")"
qd="$(realpath "$qd")"
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1
export PYTHONPATH="$ext:$qd:$(printenv PYTHONPATH || true)"
sha256sum -c INPUTS.sha256
python feagin.py
python audit-feagin.py
sha256sum -c P10-RESIDUALS.sha256
# The rank-six deficiency on the twelve-order chart is intentional.
code=0
python feagin12.py || code=$?
test "$code" = 2
python complete12.py
python symmetry-certificate.py --order 10
python symmetry-certificate.py --order 12
python interval-profile.py
python empirical-feagin.py --prior "$base" --external "$ext" --qd "$qd"
sha256sum -c REPRODUCE.sha256
