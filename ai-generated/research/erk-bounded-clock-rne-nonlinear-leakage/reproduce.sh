#!/bin/sh
set -eu
BASE=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
SOURCE=$(CDPATH= cd -- "${1:-$BASE/..}" && pwd)
export OPENBLAS_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
(cd "$SOURCE" && sha256sum -c "$BASE/INPUTS.sha256")
cd "$BASE"
sha256sum -c SOURCE.sha256
node verify.js | python -B -c 'import json,sys; assert json.load(sys.stdin)==json.load(open("expected.json")); print("PASS exact rational RNE replay")'
python -B verify_mpfr.py --source "$SOURCE"
