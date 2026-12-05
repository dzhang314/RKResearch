#!/usr/bin/env bash
set -euo pipefail
here="$(cd -- "$(dirname -- "$0")" && pwd)"
if [[ $# -gt 1 ]]; then echo "usage: bash reproduce.sh [prior research directory]" >&2; exit 2; fi
src="$(cd -- "${1:-$here/..}" && pwd)"
(cd "$here" && sha256sum -c SHA256SUMS)
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
cp "$here"/*.py "$here"/DESIGN.sha256 "$here"/REPRODUCE.sha256 "$work/"
cd "$work"
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1
python -B models.py
python -B prepare.py --source "$src"
sha256sum -c DESIGN.sha256
python -B reference.py
python -B jets.py
python -B sample.py
python -B analyze.py
python -B audit.py --source "$src"
python -B overhead.py
sha256sum -c REPRODUCE.sha256
echo "All deterministic outputs reproduced; timing independently rerun."
