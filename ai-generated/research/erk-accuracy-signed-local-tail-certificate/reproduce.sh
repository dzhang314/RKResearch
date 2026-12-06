#!/usr/bin/env bash
set -euo pipefail
HERE="$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)"
R="${1:-$(dirname "$HERE")}"
R="$(CDPATH= cd -- "$R" && pwd)"
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1
PYTHON="${PYTHON:-python3}"
TMP="$(mktemp -d)"
trap 'rm -rf -- "$TMP"' EXIT
# Model shards avoid holding the entire raw packet in memory or committing
# a redundant multi-megabyte numerical archive.
files=()
for name in gle-exponential-memory bouc-wen-positive-branch moving-mesh-equidistribution periodic-ionic-electrodiffusion nonlocal-aggregation-gradient; do
  out="$TMP/$name.json.gz"
  "$PYTHON" "$HERE/signed_tail.py" --repo "$R" --models "$name" --out "$out"
  files+=("$out")
done
"$PYTHON" "$HERE/posterior.py" --repo "$R" --out "$TMP/posterior.json.gz"
"$PYTHON" "$HERE/verify.py" --primary "${files[@]}" --posterior "$TMP/posterior.json.gz"
