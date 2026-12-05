#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
dir=$(mktemp -d)
trap 'rm -rf -- "$dir"' EXIT
cp "$here"/{core.py,profiles.py,truth.py,rkstep.py,jets.py,run.py,analyze.py,finite.py,design.json,models.json,tableaux.json.gz,reused-truth.json.gz,DESIGN.sha256,EXPECTED.sha256} "$dir"/
cd "$dir"
sha256sum -c DESIGN.sha256
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1
python truth.py
python profiles.py
python jets.py
python run.py
python analyze.py
python finite.py
sha256sum -c EXPECTED.sha256
