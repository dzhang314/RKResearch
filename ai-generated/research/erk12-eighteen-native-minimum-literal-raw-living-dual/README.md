# True living-only dual of the original entirely raw ERK12 literal chart

In the original minimum pure sextic-rank chart with a literal E6
axis at the actual last-active coordinate and entirely raw F6,
the true Ann(E6) rows supported on living original stages form a
clock-invariant space. The pointwise literal unit-model identity
on living coordinates forces the seventh clock monomial to pair
to zero with every such supported row, by the previously proved
exact leading-power identity. All lower clock monomials and the
raw pure sextic give the remaining paid conditions. This is not
clock invariance of the full Ann(E6), nor assumed reverse order.

The same supported-row space has exact dimension 11 minus the
original number of zero weights. The proof uses the paid
literal-axis raw-origin-free numerical sextic, the entirely raw
F6 condition, and the literal ghost mask rank account.

These statements are original width-eighteen characteristic-zero
field results. They require neither reverse alignment nor an
assumption on the number of weights, but retain the stated true
literal-axis and entirety-raw hypotheses.

## Rebuild

Lean 4.36.0, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
Direct public prerequisites are
`ERK12WidthEighteenMinimumLiteralAxisEntireRaw` and
`ERK12WidthEighteenMinimumUnitAxis`.

```sh
sha256sum -c SHA256SUMS
out=$(mktemp -d)
timeout --kill-after=2s 30s "$LEAN" -j1 -M2200 \
  -o "$out/ERK12WidthEighteenMinimumLiteralRawLivingDual.olean" \
  ERK12WidthEighteenMinimumLiteralRawLivingDual.lean
```

Worker wall time 1.78 seconds; both theorem endpoints print only
`[propext, Classical.choice, Quot.sound]`.
