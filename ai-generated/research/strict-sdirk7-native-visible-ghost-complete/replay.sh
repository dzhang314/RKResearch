#!/usr/bin/env bash
set -euo pipefail
[[ $# == 3 ]] || { echo 'usage: replay.sh stock|native|compiled ABS_LEAN ABS_OUTPUT' >&2; exit 2; }
mode=$1 lean=$2 out=$3
cd -- "$(dirname -- "$0")"
mkdir -p -- "$out"
export LEAN_PATH="$out${LEAN_PATH:+:$LEAN_PATH}"
case "$mode" in
stock) files=(SDIRKSevenVisibleGhostExactProgram SDIRKSevenVisibleGhostExactData)
  [[ ${VG_NO_LEAF:-0} == 1 ]] || files+=(SDIRKSevenVisibleGhostExactLeaf);;
native) files=(SDIRKSevenVisibleGhostTapeSound SDIRKSevenVisibleGhostExactSound SDIRKSevenVisibleGhostEndpoint);;
compiled) files=(SDIRKSevenVisibleGhostEndpointCompiled);;
*) exit 2;;
esac
"$lean" --version
for f in "${files[@]}"; do
  echo "$f"
  time timeout --kill-after=2s "${VG_TIMEOUT:-95}s" "$lean" -j1 -M2200 -o "$out/$f.olean" "$f.lean"
done
