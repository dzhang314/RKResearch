# Paid reverse-axis test in the minimum three-unit chart

The checked original width-18 result is conditional only on the separately
specified fixed scalar law `ReflectedLobattoOmittedPrimitiveLaw K`, in
addition to original `HasOrder 12`, strictness, `f6=6`, the actual last
active stage, `MinimumAlignedDelayed`, `MinimumDelayedVisibleGrowth`, and
the three actual living unit peers. It concludes existence of four distinct
h-active living off-unit clocks. It does not yet prove the scalar law or a
lower bound.

An original h-silent nonunit coordinate axis is genuinely in E6 by the
actual ann(E6) split. For a living such coordinate, the reflected polynomial
X times the hull of its actual off-unit living successor clocks has degree
at most four if there are at most three such successors. Its literal
strict transpose read at the coordinate is zero: successors are raw, unit,
or killed by a genuine selected factor. The corresponding primitive read
is paid by original order (6 + 4 + 2 = 12); cancelling the nonzero actual
output weight yields the forbidden reflected primitive zero. Among six
off-unit living coordinates, the last four by **physical stage order**
have at most three such successors. Their clock labels are distinct by
the existing actual living census.

Build directly, serially, from the pinned Lean 4.36.0 / Mathlib environment
of the predecessor three-unit Lobatto grid packet:

1. `ERK12WidthEighteenMinimumThreeUnitReverseAxis.lean`
   (grid and public `RKCert.ReviewedNative.ReverseClockGain`).
2. `ERK12WidthEighteenMinimumThreeUnitFourActives.lean`
   (previous source, `Mathlib.Data.Finset.Sort` and
   `Mathlib.Order.Interval.Finset.Fin`).

The worker's exact source checks were 3.69 s and 1.44 s, both `-j1`.
All printed axiom lists are just propext, Classical.choice, Quot.sound.
First file has one benign unused-section-variable linter warning.
