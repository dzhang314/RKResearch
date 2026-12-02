#!/usr/bin/env bash
# Verify working-tree packets bytes plus old mathematical arithmetic without modifying them.
set -euo pipefail
cd "$(dirname "$0")"
mode="${1:-normalized}"
case "$mode" in normalized|exact) ;; *) echo "usage: bash cold-replay.sh [normalized|exact]" >&2; exit 2;; esac
normalize() {
  python3 -B -c '
import sys
groups = [
  ["Exact stdout: finite modular + integer Horner and division + FLINT",
   "Exact stdout: finite modular + integer Horner and division (optional FLINT not present)"],
  ["Modular + integer Bareiss + Euclid + FLINT",
   "Modular + integer Bareiss + Euclid (optional FLINT absent)"],
  ["Modular determinant + independent integer Bareiss + polynomial Euclid + integer FLINT",
   "Modular determinant + independent integer Bareiss + polynomial Euclid (optional FLINT absent)"],
]
change = {s + "\n": r[0].rsplit(" + ",1)[0] + " [optional FLINT variant]\n" for r in groups for s in r}
for line in sys.stdin:
    sys.stdout.write(change.get(line,line))
'
}
compare() {
  local expected="$1" actual="$2"
  if [ "$mode" = exact ]; then diff -u "$expected" <(printf '%s\n' "$actual")
  else diff -u <(normalize < "$expected") <(printf '%s\n' "$actual" | normalize)
  fi
}
python3 -B verify_inputs.py | diff -u inputs.receipt.txt -
p=../dirk14-m5-disjoint-local-short-complete
(cd "$p"; python3 -B verify_inputs.py | diff -u inputs.receipt.txt -)
p=../dirk14-m5-disjoint-local-saturated-transfer
(cd "$p"; bash replay.sh | diff -u inputs.receipt.txt -)
p=../dirk14-m5-two-reverse-zero-forward-exclusion
python3 -B "$p/replay.py" | diff -u "$p/replay.log" -
p=../dirk14-m5-two-reverse-one-forward-zero-pool-exclusion
actual=$(bash "$p/replay.sh")
awk 'NR==1{next} /^\$ lean /{exit} {print}' "$p/RECEIPT.txt" | diff -u - <(printf '%s\n' "$actual")
for n in dirk14-m5-two-reverse-one-forward-nonlocal-cubic dirk14-m5-two-reverse-one-forward-overlap-mismatch; do
  p="../$n"
  actual=$(python3 -B "$p/replay.py")
  awk 'NR==1{next} /^Lean \(version/{exit} {print}' "$p/REPLAY.txt" | diff -u - <(printf '%s\n' "$actual")
done
for n in dirk14-m5-overlap-terminal-identity dirk14-m5-overlap-nonidentity-physical-split; do
  p="../$n"
  actual=$(bash "$p/replay.sh")
  compare "$p/exact.receipt.txt" "$actual"
  printf '%s: original arithmetic receipt matched (%s mode)\n' "$n" "$mode"
done
printf 'Both M5 joins, saturated transfer, literal two-cut cofactor and original overlap arithmetic matched.\n'
