#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
if [ "$#" -gt 0 ]; then prior="$1"; else prior=../erk-accuracy-geometric-continuum-holdout; fi
prior="$(realpath "$prior")"
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1
sha256sum -c INPUTS.sha256
python tables.py --stepanov "$prior/../erk10-stepanov-five-opening/stepanov15-source.txt"
python audit.py
python replay.py
python profiles.py
python experiment-design.py --prior "$prior"
python experiment.py --prior "$prior"
python compare.py --prior "$prior"
python two-scale.py --prior "$prior"
sha256sum -c REPRODUCE.sha256
