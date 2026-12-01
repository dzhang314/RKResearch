# Actual living-row scalar primitives in the entirely raw ERK12 chart

When the original grade-six pure space F6 is supported on
original zero output weights, every living original row has the
exact denominator-cleared action on clock monomials of degrees
0 through 5. This is the standard stage monomial defect in the
true pure bank, not an ordinary order condition imposed on any
reduced or retained tableau.

In particular the first chronologically nonzero original clock
cannot be living, since its own exact quadratic primitive would
have no earlier nonzero donor. For a strict width-eighteen tableau
of ordinary HasOrder 12, the separately paid nonzero second
physical clock therefore implies b(1 : Fin 18) = 0 in the entirely
raw chart. Only this last corollary uses characteristic zero and
original HasOrder, through no literal duplicate at the stage floor.

This is a scoped chronological reduction, not an exclusion of
all entirely raw, stable raw, or width-eighteen tableaux.

## Rebuild

Lean 4.36.0, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
Set LEAN_PATH for the exact public original-rank ingress and
the independent packet `ERK12WidthEighteenDistinctIncoming`.

```sh
sha256sum -c SHA256SUMS
out=$(mktemp -d)
timeout --kill-after=2s 30s "$LEAN" -j1 -M2200 \
  -o "$out/ERK12WidthEighteenMinimumEntireRawLivePrimitives.olean" \
  ERK12WidthEighteenMinimumEntireRawLivePrimitives.lean
```

Worker wall time 1.61 seconds. All three theorem axiom lists
are exactly `[propext, Classical.choice, Quot.sound]`.
