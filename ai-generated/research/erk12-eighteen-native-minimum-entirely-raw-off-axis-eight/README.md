# Entirely raw ERK12: eight internal zeros and actual equality timing

Let the original width-eighteen tableau be strict and have ordinary
HasOrder 12 over a characteristic-zero field. Suppose the entire
original grade-six pure space F6 is raw, i.e. vanishes on every
original nonzero-weight coordinate. No literal terminal axis,
reverse alignment, pure rank, or numerical clock grid is assumed
by the final endpoint.

The actual signed-score lower bound gives at least six distinct
nonunit output score labels after reflecting back to original
clocks. The chrono-selector earns three distinct nonzero living
labels at strictly increasing original physical times. All live
predecessors before the third have clock zero or one of the
first two labels, with duplicate reads allowed. The prior native
three-donor rank theorem then pays at least eight nonorigin raw
coordinates for this full entirely-raw chart.

At exactly eight internal raw coordinates, the three-read
nullspace is the original F5. A largest raw stage at or after
the third living nonzero label would then be an actual pure
quintic axis. Its strict A-advance, pure sextic and thus raw, would
only see later living rows and must therefore be zero. The
existing exact dead raw column theorem rejects that actual
width-seventeen ordinary deletion. Thus every raw coordinate,
including original origin if raw, is strictly before the third
distinct nonzero living label. That row has zero-based Fin
index at least eleven: eight internal raw coordinates, literal
origin and the two earlier distinct nonzero living rows all
precede it.

The actual endpoint is
`actual_entirely_raw_eight_with_third_living_timing`.
This is not an exclusion of exactly eight internal zeros or of
higher raw counts; it is not the complete native width-eighteen
contradiction. The project mathematical real lower bound is
unchanged.

## Rebuild

Lean 4.36.0, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
External public prerequisites are in SOURCE_ORDER.tsv, including
the separately frozen DonorKernel module and existing
MinimumNoDeadSource original tableau deletion. The ExactGrid
module is imported only for the physical signed-score set
definition; its literal-grid theorem is not used in this proof.

```sh
sha256sum -c SHA256SUMS
out=$(mktemp -d)
export LEAN_PATH="$out:$LEAN_PATH"
for m in ERK12WidthEighteenMinimumEntireRawEightTiming \
    ERK12WidthEighteenMinimumEntireRawOffAxisEight; do
  timeout --kill-after=2s 30s "$LEAN" -j1 -M2200 -o "$out/$m.olean" "$m.lean" || exit $?
done
```

Worker wall times 1.98 and 1.89 seconds. All printed
theorem dependencies are exactly
`[propext, Classical.choice, Quot.sound]`.
