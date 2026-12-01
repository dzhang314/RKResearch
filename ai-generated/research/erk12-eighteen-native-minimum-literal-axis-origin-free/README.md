# The original ERK12 terminal axis and the raw-origin debit

This is an original HasOrder slice at width eighteen,
not an exclusion of the general terminal-axis or all-raw chart.

1. For a strict original order-twelve tableau, if the numerical
   raw sextic has greater rank than the actual pure raw sextic,
   `actual_raw_six_unit_origin_of_rank_debit` selects a genuine
   original numerical vector supported only on zero weights, with
   literal physical origin one and exactly the shifted Legendre
   degree-six model modulo the true pure space. It uses no rank,
   alignment, visibility, or terminal hypothesis other than the debit.
2. A paid literal E6 axis at the *actual last active* index forces
   its clock to be one. This follows from the first reflected
   row paired with that axis and strict causality of its transpose
   contribution there, not from global alignment. The literal axis
   has the original anchored XD model scaled by 42 times its output
   weight. At minimum sextic rank 6 the entire F6 vanishes at that
   index. The paid raw Legendre origin vector would vanish there
   as well, but its Legendre model takes value one. Hence the
   raw numerical sextic equals the raw pure sextic. When the raw
   quintic-to-sextic kernel is stable, the previously checked debit
   now bounds the total count of original zero weights by six.
3. If the original F6 is entirely raw, the normalization pays
   the actual last-active weight exactly 1/42, and every living
   row reads the XD model exactly as that literal terminal axis.
   In particular there is no other living unit row; every
   other living abscissa is 0 or a zero of
   D(x) = 132x^5 - 330x^4 + 300x^3 - 120x^2 + 20x - 1.
   This is a support inclusion, not yet exhaustion of all six
   off-unit signed score labels or distinct physical living rows.

Theorems apply over characteristic-zero fields except the
pointwise axis-clock implication, which holds over any field as
stated. No equality between the genuine last active index and the
physical end is assumed or established here. Ordinary order on any
modified tableau is not inferred.

## Rebuild

Lean 4.36.0, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`,
including the published residual raw census at `5d860d49`. The direct
source imports, in dependency order, are in SOURCE_ORDER.tsv.
Set LEAN_PATH to the required project and Mathlib outputs, then run:

```sh
sha256sum -c SHA256SUMS
out=$(mktemp -d)
export LEAN_PATH="$out:$LEAN_PATH"
for module in ERK12WidthEighteenRawOriginSelection \
    ERK12WidthEighteenMinimumLiteralAxisOriginFree \
    ERK12WidthEighteenMinimumLiteralAxisEntireRaw; do
  timeout --kill-after=2s 30s "$LEAN" -j1 -M2200 -o "$out/$module.olean" "$module.lean" || exit $?
done
```

Worker wall times: 2.66, 1.37, and 1.72 seconds respectively.
Every printed theorem depends only on
`[propext, Classical.choice, Quot.sound]`. The final source has
one harmless unused-section-variable warning on a private helper.
