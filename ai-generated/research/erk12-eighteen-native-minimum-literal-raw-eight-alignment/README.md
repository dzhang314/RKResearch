# The original literal exact-eight entirely raw ERK12 chart is aligned

Start from a strict original width-eighteen characteristic-zero
field tableau of ordinary HasOrder 12. Assume minimum pure sextic
rank, entirely raw F6, a literal E6 axis at the actual last-active
row, and exactly eight original internal zero weights.

The native theorem `actual_minimum_literal_entire_raw_eight_alignment`
proves that the original first reflected residual is zero.
Under nonalignment the actual E7, E8, and E9 advances are all
clock-tight. The true living-only E6 dual is invariant and hence
lies in the two-dimensional Ann(E9). If physical origin is live,
this contradicts its exact dimension three. If origin is raw,
its exact dimension two makes it the whole Ann(E9), so the
literal origin axis is in E9.

There is genuinely a living row at numerical clock zero: the
actual literal exactly raw F6 signed-score grid scores zero, so
one of its original weight contributions is nonzero. At true
E6, this row and literal origin have identical reads from every
vector: pure F6 is both anchored at origin and raw at the living
row, and the scalar reads agree since both clocks are zero.
Multiplication by the original clock preserves this equality;
the previously checked tight advances transport it to E7,
then E8, then E9. The unpaid physical origin axis would violate
it. No duplicate physical row is merged here.

This excludes the nonaligned subcase of the literal exact-eight
entirely raw chart. The aligned exact-eight chart, all higher
counts, and the broader real width-eighteen native result remain
separate.

## Rebuild

Lean 4.36.0, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
The direct public sources are in PUBLIC_IMPORTS.tsv. The existing
`ERK12WidthEighteenMinimumNonalignedTight` was rebuilt in the
worker's private output from its unmodified canonical source, not
copied into or changed by this packet.

```sh
sha256sum -c SHA256SUMS
out=$(mktemp -d)
timeout --kill-after=2s 30s "$LEAN" -j1 -M2200 \
  -o "$out/ERK12WidthEighteenMinimumLiteralRawEightNonalignment.olean" \
  ERK12WidthEighteenMinimumLiteralRawEightNonalignment.lean
```

Worker wall 2.65 seconds; both endpoints print exactly
`[propext, Classical.choice, Quot.sound]`. There is one harmless
unused-section-variable warning on the reusable equal-read helper.
