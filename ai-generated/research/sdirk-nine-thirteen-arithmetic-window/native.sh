#!/usr/bin/env bash
set -euo pipefail
dir=$(cd -- "$(dirname -- "$0")" && pwd); lean=$1; prior=$2; temp=$3
mkdir -p "$temp"; temp=$(cd "$temp" && pwd); test -z "$(ls -A "$temp")"
base=RKCert/ReviewedNative; mkdir -p "$temp/$base"; cd "$temp"
export LEAN_PATH="$temp:$prior"
"$lean" --version
for f in IntegerPolyRootReplay IntegerPolyPacking SDIRK9ActualChainNinePack{0,1,2}; do
  cp "$dir/../../lean/$base/$f.lean" "$base/$f.lean"
  timeout --kill-after=2s 30s "$lean" -j1 --root=. -o "$base/$f.olean" "$base/$f.lean"
done
cp "$dir/Consumer.lean" Consumer.lean
timeout --kill-after=2s 30s "$lean" -j1 --root=. Consumer.lean
