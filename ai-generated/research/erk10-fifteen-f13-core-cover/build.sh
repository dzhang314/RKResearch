#!/usr/bin/env bash
# Run from this packet. Uses only one stock Lean installation and the Python stdlib.
set -eu
L=${LEAN:-lean}
here=$(cd "$(dirname "$0")" && pwd)
out=${1:?Supply an empty temporary output directory}
mkdir -p "$out"
out=$(cd "$out" && pwd)
python3 -B "$here/generate.py" --literal "$here/../erk10-fifteen-small-prime-split/tableaux-13.json" --out "$out"
cp "$here/ERK13CoverCore.lean" "$out"
cd "$out"
export LEAN_PATH="$out" L
"$L" --version
"$L" -j1 -o ERK13CoverData.olean ERK13CoverData.lean
"$L" -j1 -o ERK13CoverCore.olean ERK13CoverCore.lean
grep -E 'Cover(Act|Pay|Grade|Join)[0-9]' modules.txt | xargs -P "${JOBS:-1}" -I@ bash -c '"$L" -j1 -o "$1.olean" "$1.lean"' _ @
for m in ERK13CoverGradeDone ERK13CoverActDone ERK13CoverPayDone ERK13CoverJoinDone ERK13CoverExact; do
  "$L" -j1 -o "$m.olean" "$m.lean"
done
test -s ERK13CoverExact.olean
echo 'PASS: all 74 generated/cache/cover modules; universal order-through-ten and the failing eleven-bush.'
