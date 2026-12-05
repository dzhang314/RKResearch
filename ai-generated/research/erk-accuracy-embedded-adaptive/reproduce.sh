#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
dir=$(mktemp -d)
trap 'rm -rf -- "$dir"' EXIT
cp "$here"/{core.py,rkstep.py,truth_base.py,reference.py,pair.py,profiles.py,local.py,adaptive.py,analyze.py,validate.py,tableaux.json,models.json,design.json,DESIGN.sha256,EXPECTED.sha256} "$dir"/
cd "$dir"
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1
sha256sum -c DESIGN.sha256
python profiles.py
python reference.py
python local.py
python adaptive.py
python analyze.py
python validate.py
sha256sum -c EXPECTED.sha256
