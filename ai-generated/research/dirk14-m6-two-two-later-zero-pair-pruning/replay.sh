#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
python -B verify_inputs.py
found=""
IFS=: read -r -a roots <<< "${RK_M5_INPUT_ROOTS:-..}"
for root in "${roots[@]}"; do
  f="$root/../lean/DIRK-ORDER-FOURTEEN.md"
  if [ -f "$f" ] && [ "$(sha256sum "$f" | cut -d' ' -f1)" = "83e6610d2fb7c3f62fa9c44729e9d23c7c235350de5e8771b4923f2be4a053cd" ]; then
    found=yes
    break
  fi
done
test "$found" = yes
echo "Canonical ordered-field nineteen-stage floor source pinned."
python -B gate.py "$@"
