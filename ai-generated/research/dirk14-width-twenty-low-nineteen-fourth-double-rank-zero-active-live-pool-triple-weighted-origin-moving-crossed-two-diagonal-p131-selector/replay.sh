#!/bin/bash
set -euo pipefail
test "$#" -eq 1
here="$(CDPATH= cd -- "$(dirname -- "$0")" && pwd -P)"
repo="$(CDPATH= cd -- "$1" && pwd -P)"
(cd -- "$here"; sha256sum --check --quiet SHA256SUMS)
exec timeout --signal=TERM --kill-after=1s 12s python3 -I -B "$here/selector.py" "$repo" "$here"
