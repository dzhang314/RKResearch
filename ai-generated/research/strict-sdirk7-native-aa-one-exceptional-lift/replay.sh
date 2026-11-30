#!/usr/bin/env bash
set -euo pipefail
if (($# != 3)); then echo 'usage: replay.sh stock|native|compiled ABS_LEAN ABS_OUTPUT_DIR' >&2; exit 2; fi
mode=$1
lean=$2
out=$3
cd -- "$(dirname -- "$0")"
mkdir -p -- "$out"
export LEAN_PATH="$out${LEAN_PATH:+:$LEAN_PATH}"
case "$mode" in
stock) mods=(SDIRKSevenAAQuarticProjectionProgram SDIRKSevenAAOneExceptionalTapeProgram
  SDIRKSevenAAOneExceptionalData SDIRKSevenAAOneExceptionalResidueProgram);
  if [[ ${AA_EXC_NO_LEAVES:-0} != 1 ]]; then
    mods+=(SDIRKSevenAAOneExceptionalProjectionLeaf SDIRKSevenAAOneExceptionalResidueLeaf)
  fi;;
native) mods=(SDIRKSevenAAQuarticProjectionSound SDIRKSevenAAOneExceptionalGeometry
  SDIRKSevenAAOneExceptionalProjection SDIRKSevenAAOneExceptionalResidueSound
  SDIRKSevenAAOneExceptionalLift SDIRKSevenAAOneExceptionalEndpoint);;
compiled) mods=(SDIRKSevenAAOneExceptionalEndpointCompiled);;
*) echo "unknown mode: $mode" >&2; exit 2;;
esac
"$lean" --version
for m in "${mods[@]}"; do
  echo "$m"
  time timeout --kill-after=2s "${AA_EXC_TIMEOUT:-155}s" "$lean" -j1 -M"${AA_EXC_MEMORY_MB:-2200}" \
    -o "$out/$m.olean" "$m.lean"
done
