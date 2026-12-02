#!/usr/bin/env bash
set -euo pipefail
base=$(cd -- "$(dirname -- "$0")" && pwd); lean=$1; prior=$2; temp=$3
mkdir -p "$temp"; temp=$(cd "$temp" && pwd); test -z "$(ls -A "$temp")"
f=RKCert/ReviewedNative/TerminalProfileGauge
mkdir -p "$temp/RKCert/ReviewedNative"
cp "$base/../../lean/$f.lean" "$temp/$f.lean"; cp "$base/PublicConsumer.lean" "$temp/PublicConsumer.lean"
export LEAN_PATH="$temp:$prior"; cd "$temp"
"$lean" --version
timeout --kill-after=2s 30s "$lean" -j1 --root=. -o "$f.olean" "$f.lean"
timeout --kill-after=2s 30s "$lean" -j1 --root=. PublicConsumer.lean
