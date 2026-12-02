#!/usr/bin/env bash
set -euo pipefail
here=$(cd -- "$(dirname -- "$0")" && pwd)
lean=$(realpath "$1"); prior=$2; mkdir -p "$3"; work=$(cd "$3" && pwd)
test -z "$(ls -A "$work")"
base=RKCert/ReviewedNative
mkdir -p "$work/$base" "$work/log"; cd "$work"; export LEAN_PATH="$work:$prior"
"$lean" --version
compile() {
  local name=$1 source=$2
  cp "$source" "$base/$name.lean"
  if ! timeout --kill-after=2s 30s "$lean" -j1 --root=. -o "$base/$name.olean" "$base/$name.lean" > "log/$name.txt" 2>&1; then
    cat "log/$name.txt" >&2; printf 'failed or timed out: %s\n' "$name" >&2; return 1
  fi
  if grep -Eq 'warning:|error:|sorryAx' "log/$name.txt"; then cat "log/$name.txt" >&2; return 1; fi
  cat "log/$name.txt"
}
for f in IntegerPolyRootReplay IntegerPolyPacking IntegerPackedQuotientDecode CubicTowerProductGate SDIRK9DualFitPilotAtoms{00..07} IndexedBilinearReceipts SDIRK9GradedAtoms{00..02} SDIRK9GradedPrimitiveWindows SDIRK9GradedCanonicalTerms; do
  compile "$f" "$here/../../lean/$base/$f.lean"
done
for ((i=0;i<=102;i++)); do
  printf -v f 'SDIRK9GradedArithmetic%02d' "$i"
  compile "$f" "$here/../../lean/$base/$f.lean"
done
compile SDIRK9GradedAllArithmetic "$here/../../lean/$base/SDIRK9GradedAllArithmetic.lean"
compile SDIRK9GradedAllArithmeticAudit "$here/Consumer.lean"
