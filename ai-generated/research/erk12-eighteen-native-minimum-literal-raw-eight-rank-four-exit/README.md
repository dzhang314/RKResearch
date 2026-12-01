# The literal exact-eight entirely raw ERK12 chart has full primitive rank five

This scoped native result starts from an original strict width-eighteen
characteristic-zero field tableau of ordinary HasOrder 12, with minimum
pure sextic rank six, entirely raw F6, an actual last-active E6 axis,
and exactly eight original internal zero weights.

The actual first residual is already zero. Suppose the genuine fourth
primitive reverse flag had rank only four. Its paid quadratic h band
would then have all four its measured dimensions and at least five
distinct active reflected labels. The actual raw projection of Ann(E6)
has rank at most three (the raw numerical sextic is pure, and there are
at most nine total zero weights). Therefore the four-dimensional h band
exhausts the raw projection of the entire h multiplier range.

The total active h labels are at most ten: at most three on original
raw coordinates and at most seven on actual living clocks from the
literal entirely raw grid. Consequently any entire-range h multiplier
can be represented through degree nine; its constant mass vanishes by
the genuine h annihilation of E9. A living-supported member of that
range then kills the scalar E6 basis by polynomial multiplication,
and the entirely raw F6 by its physical support. Subtract an actual
paid h-band vector with equal raw read to put every full multiplier
in Ann(E6). Five genuine h labels force equality with that full
five-dimensional dual, in contradiction to its already proved clock
noninvariance.

The new endpoint is
`actual_minimum_literal_entire_raw_eight_primitive_rank_five`.
It rules out primitive rank four, not full primitive rank five.
The original exact-eight literal entirely raw chart itself, higher
counts and the complete native width-eighteen result remain open.

## Rebuild

Lean 4.36.0 and Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
Exact direct requirements and order are in SOURCE_ORDER.tsv.
With project and Mathlib dependencies on LEAN_PATH, run:

```sh
sha256sum -c SHA256SUMS
out=$(mktemp -d)
export LEAN_PATH="$out:$LEAN_PATH"
for m in ERK12WidthEighteenQuadraticRangeMass \
    ERK12WidthEighteenAlignedPrimitiveFourBand \
    ERK12WidthEighteenMinimumLiteralRawEightFullMultiplier; do
  timeout --kill-after=2s 30s "$LEAN" -j1 -M2200 -o "$out/$m.olean" "$m.lean" || exit $?
done
```

Worker wall times 1.77, 1.23 and 2.10 seconds. Every printed
axiom list is `[propext, Classical.choice, Quot.sound]`.
