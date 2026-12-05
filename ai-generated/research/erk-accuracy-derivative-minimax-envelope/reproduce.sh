#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
cp "$here"/{core.py,rkstep.py,polynomial.py,bounds.py,analyze.py,panels.json.gz,source-manifest.json,design.json,DESIGN.sha256,EXPECTED.sha256} "$work"/
cd "$work"
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1
sha256sum -c DESIGN.sha256
python bounds.py
python analyze.py
sha256sum -c EXPECTED.sha256
