# Exact replay of the SDIRK8 marked right defect, limb one

The independent original strict and marked `colCross` replay agrees in all
17 retained integer coefficients with the frozen premix and the previously
certified right mass. This compares the marked word `[some 0]` against
`[none]`, not against the empty word. The replay emits only the 15 defect
coefficients and 17 raw marked coefficients of radical limb one. The receipt
records all 44 pinned inputs and the bounded operation counts.

This is an exact arithmetic replay. The emitted Lean module only records
the two arrays. Identifying both arrays with the original Lean expressions
is a separate obligation, as are the other limbs, physical suffixes and
signed incidence. This does not prove the ten-stage exclusion.

Reproduce from the repository root with a fresh output path:

```sh
repo=$(pwd -P)
out=$(mktemp -d)
driver=ai-generated/research/sdirk8-w0-i3-right-defect-one
sha256sum -c "$driver/SOURCE_ORDER.sha256"
(ulimit -v 262144; ulimit -t 10; exec timeout --kill-after=1s 10s \
   python3 -I -B "$driver/exact-w0-i3-right-defect-one.py" --repo "$repo" \
   --out "$out/replay" --selector w0-right-defect-one)
cmp "$driver/receipt.json" "$out/replay/receipt.json"
cmp "$driver/ORDER.sha256" "$out/replay/ORDER.sha256"
```
