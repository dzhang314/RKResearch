#!/usr/bin/env bash
set -euo pipefail
if [[ $# != 1 ]]; then
  printf '%s\n' 'usage: bash replay.sh REPO_ROOT' >&2
  exit 2
fi
repo="$(cd -- "$1" && pwd -P)"
bundle="$(cd -- "$(dirname -- "$0")" && pwd -P)"
(cd "$bundle" && sha256sum -c --status SHA256SUMS)
exec timeout --signal=TERM --kill-after=2s 12s python3 -I -B "$bundle/selector.py" "$repo"
