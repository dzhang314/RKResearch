#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
cd "$work"
export PYTHONDONTWRITEBYTECODE=1
python "$here/realize.py" > tableaux.json
python "$here/verify.py" tableaux.json > verification.json
python "$here/hilbert_check.py" tableaux.json > hilbert-verification.json
python "$here/realize.py" --grade 6 > tableaux-grade6.json
python "$here/verify.py" tableaux-grade6.json > verification-grade6.json
python "$here/hilbert_check.py" tableaux-grade6.json > hilbert-verification-grade6.json
sha256sum -c "$here/EXPECTED.sha256"
