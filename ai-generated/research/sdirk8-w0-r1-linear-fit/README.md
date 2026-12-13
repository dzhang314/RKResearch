# Exact coefficient comparison for the quadratic SDIRK8 first residual

This integer replay compares 116 coefficients of the original first residual against the pinned target. It compares the outside-scale form directly, then independently folds raw powers of the radical variable and cross-multiplies by the original fraction denominator. The run used 1,773 scalar multiplications, no packed operations or divisions, and a maximum of 1,275 bits. No coefficient data was generated.

From the repository root, use a fresh, absent output directory outside the checkout.
```sh
repo=$(pwd -P)
tmp=$(mktemp -d)
(cd "$repo"; ulimit -v 262144; timeout --signal=KILL 10s python3 -I -B \
  "$repo/ai-generated/research/sdirk8-w0-r1-linear-fit/exact-w0-r1-linear-fit.py" \
  --repo "$repo" --out "$tmp/result" --selector w0-r1-linear-fit)
cmp "$tmp/result/receipt.json" "ai-generated/research/sdirk8-w0-r1-linear-fit/receipt.json"
```

The accompanying Lean pilot verifies one scalar identity. The separate receipt is not a Lean proof of the other 115 identities or the ten-stage exclusion.
