#!/usr/bin/env bash
set -euo pipefail
if [[ $# -lt 1 || $# -gt 2 ]]; then
  echo "usage: bash selector.sh RK_REPO [standard|direct]" >&2
  exit 2
fi
here=$(cd -- "$(dirname -- "$0")" && pwd)
root=$(cd -- "$1" && pwd)
mode=${2:-standard}
(cd -- "$here" && sha256sum --quiet -c SHA256SUMS)
export PYTHONDONTWRITEBYTECODE=1 PYTHONHASHSEED=0
exec timeout 30s python3 "$here/selector.py" "$root" "$mode"
