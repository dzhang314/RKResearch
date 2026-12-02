#!/usr/bin/env bash
set -euo pipefail
here=$(cd -- "$(dirname -- "$0")" && pwd)
base=RKCert/ReviewedNative
lean=$(realpath "$1")
primitives=$(realpath "$2"); mathlib=$3
mkdir -p "$4"; work=$(cd "$4" && pwd)
test -z "$(ls -A "$work")"
mkdir -p "$work/$base" "$work/log"
# Lean may select a single root for the RKCert prefix. Mirror only the
# explicitly named, independently rebuilt primitive ancestors. Never reuse
# earlier role proofs, graded structures, or fresh consumers.
ancestors=(IntegerPolyRootReplay IntegerPolyPacking IntegerPackedQuotientDecode CubicTowerProductGate
  SDIRK9DualFitPilotAtoms{00..07} IndexedBilinearReceipts SDIRK9GradedAtoms{00..02}
  SDIRK9GradedPrimitiveWindows SDIRK9GradedCanonicalTerms)
for ((i=0;i<=102;i++)); do printf -v f 'SDIRK9GradedArithmetic%02d' "$i"; ancestors+=("$f"); done
ancestors+=(SDIRK9GradedAllArithmetic)
for f in "${ancestors[@]}"; do
  for suffix in .olean .olean.private .olean.server .ir .ir.sig; do
    src="$primitives/$base/$f$suffix"; test -s "$src"; ln -s "$src" "$work/$base/$f$suffix"
  done
done
cd "$work"; export LEAN_PATH="$work:$mathlib"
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
for f in IndexedRationalReceipt SDIRK9GradedRoleProgram SDIRK9GradedRoleCoverage SDIRK9GradedActualSymbols SDIRK9GradedActualShares SDIRK9GradedActualPayment SDIRK9GradedActualChecks; do
  compile "$f" "$here/../../lean/$base/$f.lean"
done
while read -r hash f size remainder; do
  if [ "$hash" = original ]; then break; fi
  [[ "$hash" =~ ^[[:xdigit:]]{64}$ && "$f" =~ ^SDIRK9Graded[A-Za-z0-9]+$ && "$size" =~ ^[0-9]+$ && -z "$remainder" ]]
  source="$here/../../lean/$base/$f.lean"
  printf '%s  %s\n' "$hash" "$source" | sha256sum --check --status
  compile "$f" "$source"
done < "$here/structure-exact.txt"
for f in SDIRK9GradedActualValues SDIRK9GradedRoleDischarge; do compile "$f" "$here/../../lean/$base/$f.lean"; done
compile SDIRK9GradedRoleDischargeAudit "$here/Consumer.lean"
