# Exact signed Lobatto score grid for the original entirely raw terminal axis

Let a strict characteristic-zero field tableau of width eighteen
have ordinary HasOrder 12, minimum pure sextic dimension six,
literal E6 axis at its actual last-active index, and entirely raw
F6. These are exactly the stated guards, not general order-twelve
tableau conclusions.

The existing original terminal model pays the single living unit
stage with weight 1/42 and locates all other living abscissae at
zero or at roots of the fixed degree-five polynomial
D(x) = 132x^5 - 330x^4 + 300x^3 - 120x^2 + 20x - 1.
The present module upgrades this support inclusion to the exact
set of **nonzero signed pooled** off-unit abscissae: every member
of {0} union the roots of D actually scores, and there are exactly
six such labels. It uses the field-uniform six-score lower bound
and polynomial exhaustion for the nonzero degree-at-most-six
polynomial x D(x). It does not assume numerical root ordering
or sign of any individual weight, or claim distinct stage labels
inside an actual clock fibre. This is not an exclusion of the
entirely raw literal-axis branch.

## Rebuild

Exact Lean 4.36.0, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
Direct public prerequisites are
`ERK12WidthEighteenMinimumLiteralAxisEntireRaw` (published at
`8fcb474f`) and `ERK12WeightXOneMinusXFixedFive`.
With their exact objects and prerequisites on LEAN_PATH:

```sh
sha256sum -c SHA256SUMS
out=$(mktemp -d)
timeout --kill-after=2s 30s "$LEAN" -j1 -M2200 \
  -o "$out/ERK12WidthEighteenMinimumLiteralAxisExactGrid.olean" \
  ERK12WidthEighteenMinimumLiteralAxisExactGrid.lean
```

Original successful direct check: 2.16 seconds. The exported
theorem prints exactly `[propext, Classical.choice, Quot.sound]`.
