#!/usr/bin/env bash
# Copy the small packet to disposable scratch; reuse upstream data in place.
set -euo pipefail
here="$(cd -- "$(dirname -- "$0")" && pwd)"
if [[ $# -gt 1 ]]; then echo "usage: bash reproduce.sh [derivative-envelope-directory]" >&2; exit 2; fi
if [[ $# -eq 1 ]]; then
  src="$(cd -- "$1" && pwd)"
elif [[ -d "$here/../erk-accuracy-derivative-minimax-envelope" ]]; then
  src="$(cd -- "$here/../erk-accuracy-derivative-minimax-envelope" && pwd)"
else
  echo "Pass the previously published derivative-envelope directory." >&2; exit 2
fi
(cd "$here" && sha256sum -c SHA256SUMS)
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
cp "$here"/*.py "$here"/*.json "$here"/*.json.gz "$here"/DESIGN.sha256 "$here"/REPRODUCE.sha256 "$work/"
cd "$work"
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1
python -B prepare.py --source "$src"
python -B sign_gram.py
python -B grade5_signs.py
python -B bundle.py
python -B analyze.py --source "$src"
sha256sum -c REPRODUCE.sha256
echo "All regenerated outputs matched. All exact certificates verified."
