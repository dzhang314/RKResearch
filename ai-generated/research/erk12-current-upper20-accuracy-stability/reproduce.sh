#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
src=../erk12-f9-offmesh-interleaved-repeat-twelve
base=../erk-accuracy-geometric-continuum-holdout
ext=../erk-accuracy-external-exact-high-orders
qd=../erk-accuracy-he-huang-qd-exact-reconstruction
fe=../erk-accuracy-feagin-exact-reconstruction
ha=../erk-accuracy-hairer-ono-curtis-exact-reconstruction
if [ "$#" -ge 1 ]; then src="$1"; fi
if [ "$#" -ge 2 ]; then base="$2"; fi
if [ "$#" -ge 3 ]; then ext="$3"; fi
if [ "$#" -ge 4 ]; then qd="$4"; fi
if [ "$#" -ge 5 ]; then fe="$5"; fi
if [ "$#" -ge 6 ]; then ha="$6"; fi
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1
export PYTHONPATH="$(realpath "$ext"):$(printenv PYTHONPATH || true)"
python refine_root.py --source "$(realpath "$src")"
python interval_profile.py
python stability.py
python empirical.py --prior "$base" --external "$ext" --qd "$qd" --feagin "$fe" --hairer "$ha"
sha256sum -c REPRODUCE.sha256
