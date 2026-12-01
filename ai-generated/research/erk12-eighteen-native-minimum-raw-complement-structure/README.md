# Two original raw-branch structural cuts for real ERK12 width eighteen

These checked conditional endpoints work over characteristic-zero
fields. Both start from the original strict width-eighteen tableau
and ordinary HasOrder 12 at the minimum pure sextic rank 6. They do
not establish the full real width-eighteen exclusion.

- `actual_minimum_entire_raw_internal_floor`: if the entire F6 is
  raw, there are at least seven internal original zero weights. The
  rank-six actual F6 is already anchored at physical origin and lies
  in its literal internal raw coordinate space. Six internal ghosts
  would make these submodules equal and force clock invariance of F6,
  contrary to the already checked pure sextic escape. No terminal
  axis or alignment premise is used.
- `actual_minimum_saturated_original_mask_paid_kernel`: whenever
  the original raw coordinate capacity is saturated, the physical
  raw projection of Ann(E6) has rank k5. Those annihilator rows
  vanishing on all raw coordinates are exactly the paid BF5.
- `actual_minimum_stable_seven_saturated_origin`: if the true raw
  quintic-to-sextic intersection is stable and exactly seven original
  weights vanish, saturation is forced. The raw numerical sextic has
  rank four, the masked original dual has rank three, its living-only
  kernel is exactly BF5, and the original physical origin is raw.
  An actual raw numerical column normalized to unit origin has the
  fixed shifted Legendre degree-six model modulo F6. The previously
  proved literal-axis origin-free gate separately rules that axis
  out in this guarded branch; this module does not settle the
  remaining delayed or nonaligned cases.

## Rebuild

Lean 4.36.0, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
Run with the public prerequisite objects, including the exact
raw-coordinate budget, residual raw strata, and raw origin
selection, on LEAN_PATH.

```sh
sha256sum -c SHA256SUMS
out=$(mktemp -d)
export LEAN_PATH="$out:$LEAN_PATH"
for m in ERK12WidthEighteenMinimumEntireRawInternalFloor \
    ERK12WidthEighteenMinimumSaturatedRawMask; do
  timeout --kill-after=2s 30s "$LEAN" -j1 -M2200 -o "$out/$m.olean" "$m.lean" || exit $?
done
```

Both modules printed only `[propext, Classical.choice, Quot.sound]`.
Worker wall times 1.44 and 1.48 seconds. No broad build or new
arithmetic verification is required.
