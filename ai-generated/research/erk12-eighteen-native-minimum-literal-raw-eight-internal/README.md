# Eight internal physical zeros in the entirely raw ERK12 literal-axis slice

In the original strict width-eighteen ordinary HasOrder 12
tableau, assume the minimum grade-six pure rank, an actual
last-active E6 axis, and entirely raw F6. The checked theorem
`actual_minimum_literal_entire_raw_at_least_eight_internal`
then requires at least eight original zero-weight coordinates
**other than physical origin**. This eliminates at most seven
internal zeros within this precise branch. It does not exclude
eight or more, nor the separate native complement.

The exact original six nonunit signed scores allow selection of
three distinct nonzero living clocks at strictly increasing
physical times. Each selected stage is the first with a
nonzero clock not among the earlier selected clocks. Thus every
living predecessor before the third has clock zero or one of
the first two selected labels, including any duplicate physical
read of either label. The same three exact degree-at-most-five
clock inputs vanish on all those masked-out predecessors and at
literal origin, keeping every earlier internal raw tap.

Their cleared primitive table has nonzero determinant because
the three clocks are nonzero and pairwise distinct. Consequently
the map from the internal original raw coordinate space to the
three actual physical A-reads is onto. Its kernel contains the
true five-dimensional F5 because A advances F5 into the entirely
raw F6; it is not identified with a space on a shortened
tableau. Rank-nullity pays 3+5 internal coordinates. The first
module provides this rank conclusion conditionally on the
literal chronological row facts; the second earns those facts
from the already verified literal signed-score grid.

## Rebuild

Lean 4.36.0, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
Use exact public external prerequisites per SOURCE_ORDER.tsv
and the separately frozen determinant / actual raw columns
packet. The ordinary-width definition and six-score theorem are
unchanged. Compile the new pair into a fresh output directory
with their prerequisite objects on LEAN_PATH:

```sh
sha256sum -c SHA256SUMS
out=$(mktemp -d)
export LEAN_PATH="$out:$LEAN_PATH"
for m in ERK12WidthEighteenMinimumEntireRawDonorRank \
    ERK12WidthEighteenMinimumLiteralRawEightInternal; do
  timeout --kill-after=2s 30s "$LEAN" -j1 -M2200 -o "$out/$m.olean" "$m.lean" || exit $?
done
```

Worker wall times 2.52 and 2.00 seconds; both theorem endpoints
print exactly `[propext, Classical.choice, Quot.sound]`.
