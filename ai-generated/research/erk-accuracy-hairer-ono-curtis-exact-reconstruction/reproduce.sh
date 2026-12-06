#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
base=../erk-accuracy-geometric-continuum-holdout
ext=../erk-accuracy-external-exact-high-orders
qd=../erk-accuracy-he-huang-qd-exact-reconstruction
fe=../erk-accuracy-feagin-exact-reconstruction
if [ "$#" -ge 1 ]; then base="$1"; fi
if [ "$#" -ge 2 ]; then ext="$2"; fi
if [ "$#" -ge 3 ]; then qd="$3"; fi
if [ "$#" -ge 4 ]; then fe="$4"; fi
base="$(realpath "$base")"; ext="$(realpath "$ext")"; qd="$(realpath "$qd")"; fe="$(realpath "$fe")"
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1
export PYTHONPATH="$fe:$qd:$ext:$(printenv PYTHONPATH || true)"
sha256sum -c INPUTS.sha256
python reconstruct.py
python reconstruct12.py
python reconstruct-curtis.py
python solve-curtis-free.py
python interval-audit10.py
python audit12.py
python audit-curtis.py
python empirical.py --prior "$base" --external "$ext" --qd "$qd" --feagin "$fe"
python sensitivity.py --prior "$base"
sha256sum -c REPRODUCE.sha256
