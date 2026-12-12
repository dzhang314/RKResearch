# A unit minor for the center-one SDIRK8 residue

At the original monic complement root, the first Lean module identifies four times the actual omitted-row-three minor with the independently calculated 33-coefficient candidate. It uses the six actual row reads and seven exact polynomial checks: three products of two rows, three products with the remaining row, and the final signed sum. The second module checks a Bézout identity for the candidate. If its inverse is `v` and the actual minor is `m`, then `(4m)v = 1`, so `4v` is an inverse of `m`. This does not require dividing by 4.

Both modules were checked with stock Lean 4.36.0. This proves a unit minor at the complement root; the connection to the original tableau and the lift are separate.

From this directory, use a fresh temporary directory to replay the source generation:

```sh
set -eu
sha256sum -c SHA256SUMS
work=$(mktemp -d)
timeout --signal=KILL 10s bash -c 'ulimit -v 262144 || exit; exec python3 -I -B "$@"' _ \
  "$PWD/generate-center-one-final-scaled.py" "$(git rev-parse --show-toplevel)" \
  "$PWD/../sdirk8-center-one-scaled-target-audit/receipt.json" "$work/scaled"
cmp "$work/scaled/receipt.json" scaled-receipt.json
(cd "$work/scaled"; sha256sum -c LEAN-ORDER.sha256)
leaf=SDIRK8CleanOpeningArchiveVerticalCenter1FinalScaledMinor
cmp "$work/scaled/$leaf.lean" "../../lean/RKCert/ReviewedNative/$leaf.lean"
python3 -I -B materialize-unit.py "$work/unit.lean"
cmp "$work/unit.lean" "../../lean/RKCert/ReviewedNative/${leaf}Unit.lean"
```
