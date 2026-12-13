# Exact coefficient comparison for the quadratic SDIRK8 second residual

This independent exact integer replay compares all 116 coefficients of the joined bare second residual with the unchanged original fraction table. It checks both the outside-scale formula and an independent cross multiplication by the original denominator. The run used 534 bounded scalar products, no packed products or divisions, and a maximum of 1342 bits.

From the repository root, use a fresh, absent output directory outside the checkout:

```sh
repo=$(pwd -P)
tmp=$(mktemp -d)
(cd "$repo"; ulimit -v 262144; timeout --signal=KILL 10s python3 -I -B \
  "$repo/ai-generated/research/sdirk8-w0-r2-linear-fit/exact-w0-r2-linear-fit.py" \
  --repo "$repo" --out "$tmp/result" --selector w0-r2-linear-fit)
cmp "$tmp/result/receipt.json" "ai-generated/research/sdirk8-w0-r2-linear-fit/receipt.json"
```

The Lean pointwise-to-list interface is independent of this receipt. This packet does not claim that all coefficient comparisons or the complete ten-stage exclusion have been checked in Lean.
