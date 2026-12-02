#!/usr/bin/env bash
set -euo pipefail
here=$(cd -- "$(dirname -- "$0")" && pwd); lean=$1; prior=$2; temp=$3
mkdir -p "$temp"; temp=$(cd "$temp" && pwd); test -z "$(ls -A "$temp")"
base=RKCert/ReviewedNative; mkdir -p "$temp/$base"; cd "$temp"; export LEAN_PATH="$temp:$prior"
"$lean" --version
for f in IntegerPolyRootReplay IntegerPolyPacking IntegerPackedQuotientDecode CubicTowerProductGate SDIRK9DualFitPilotAtoms00 SDIRK9DualFitPilotAtoms01 SDIRK9DualFitPilotHardAxis; do
  cp "$here/../../lean/$base/$f.lean" "$base/$f.lean"
  timeout --kill-after=2s 30s "$lean" -j1 --root=. -o "$base/$f.olean" "$base/$f.lean"
done
cp "$here/PilotConsumer.lean" PilotConsumer.lean
timeout --kill-after=2s 30s "$lean" -j1 --root=. PilotConsumer.lean
