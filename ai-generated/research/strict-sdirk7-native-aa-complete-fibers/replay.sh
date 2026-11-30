#!/usr/bin/env bash
# LEAN_PATH must contain the already checked predecessor modules.
set -euo pipefail
here="$(cd -- "$(dirname -- "$0")" && pwd)"
cd "$here"
mode="${1:?supply stock or native}"; lean="${2:?supply the absolute Lean path}"
build="${3:?supply a separate absolute build directory}"
mkdir -p "$build"
export LEAN_PATH="$build${LEAN_PATH:+:$LEAN_PATH}"
run() {
  local m=$1 limit=$2
  printf ' %s\n' "$m"
  time timeout --kill-after=2s "$limit" "$lean" -j1 -M"${AA_LEAN_MEMORY_MB:-2100}" \
    -o "$build/$m.olean" "$m.lean"
}
stock() {
  run "$1" "${AA_LEAF_TIMEOUT:-150}s"
}
native() {
  run "$1" "${AA_NATIVE_TIMEOUT:-90}s"
}
case "$mode" in
stock)
  "$lean" --version
  stock SDIRKSevenAALocalHornerProgram
  for g in Small MedA MedB D175 D283 D1012; do stock "SDIRKSevenAALocalHornerData$g"; done
  for m in PackedConvolution BalancedPack FastResidueProgram AAFastResidueData AAFastCubicProgram AANormBanksShared AACubicWithOps AAFullLocalData; do
    stock "SDIRKSeven$m"
  done
  stock SDIRKSevenAALocalHornerSmallLeaf
  stock SDIRKSevenAAFastMediumWholeLeaf
  stock SDIRKSevenAABanksCubicLowLeaf
  for i in 14 15 16; do
    if [ "${AA_SKIP_DEG1012:-0}" = 1 ] && [ "$i" = 16 ]; then continue; fi
    stock "SDIRKSevenAALocalFastWhole${i}Leaf"
  done
  for i in {7..16}; do
    if [ "${AA_SKIP_DEG1012:-0}" = 1 ] && [ "$i" = 16 ]; then continue; fi
    stock "SDIRKSevenAALocalFastCubic${i}Leaf"
  done
  ;;
native)
  "$lean" --version
  for m in AALocalHornerSound AALocalHornerJoin PackedConvolutionSound FastResidueSound AALocalFastHornerSound AACubicWithOpsSound AAExactLocalJoin AAAllFiberReplays AAAllFiberReplaysCompiled AACompleteReplayCompiled; do
    native "SDIRKSeven$m"
  done
  ;;
*) printf 'unknown mode %s\n' "$mode" >&2; exit 2;;
esac
