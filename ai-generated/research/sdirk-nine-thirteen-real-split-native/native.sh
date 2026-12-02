#!/usr/bin/env bash
set -euo pipefail
here=$(cd -- "$(dirname -- "$0")" && pwd); lean=$1; prior=$2; temp=$3
mkdir -p "$temp"; temp=$(cd "$temp" && pwd); test -z "$(ls -A "$temp")"
base=RKCert/ReviewedNative; mkdir -p "$temp/$base"; cd "$temp"; export LEAN_PATH="$temp:$prior"
"$lean" --version
for f in DirectedRatBox SDIRK9ActualRealData SDIRK9ActualRealParameters; do
  cp "$here/../../lean/$base/$f.lean" "$base/$f.lean"
  timeout --kill-after=2s 30s "$lean" -j1 --root=. -o "$base/$f.olean" "$base/$f.lean"
done
cp "$here/Consumer.lean" Consumer.lean
timeout --kill-after=2s 30s "$lean" -j1 --root=. Consumer.lean
