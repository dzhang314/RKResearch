#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
src=../erk11-seventeen-double-real
base=../erk-accuracy-geometric-continuum-holdout
ext=../erk-accuracy-external-exact-high-orders
cat=../erk-accuracy-equal-stability-polynomial-high-orders
geom=../erk12-current-upper20-accuracy-stability
if [ "$#" -ge 1 ]; then src="$1"; fi
if [ "$#" -ge 2 ]; then base="$2"; fi
if [ "$#" -ge 3 ]; then ext="$3"; fi
if [ "$#" -ge 4 ]; then cat="$4"; fi
if [ "$#" -ge 5 ]; then geom="$5"; fi
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1
export PYTHONPATH="$(realpath "$ext"):$(printenv PYTHONPATH || true)"
python refine.py --source "$(realpath "$src")"
python interval_profile.py --catalog "$cat"
python stability.py --geometry-base "$geom"
python empirical.py --prior "$base" --external "$ext" --catalog "$cat"
sha256sum -c REPRODUCE.sha256
