# ERK12 width eighteen: rank-three post-opening event budget

This works with original physical stages, not a quotient's row numbers.
Assume a strict explicit Fin18 tableau with ordinary order twelve, pure
grade-six rank seven, all quintics raw, a retained measured cut with no
unretained earlier rows, and an actual late pure spill. Assume the
leading head length is three and the unit sextic numerator is zero
modulo the raw anchored core and the late spill. The characterization
of the five fixed roots and their eventual observations is explicit in
the first theorem's parameters.

The paid local budget forces at least one completion, because at most
three nonmodel head marks can occur. Select the first exact physical
completion and use its true input state to fix the nonzero model slopes.
Then select the actual fifth opening, no later than that input state.
The previously free model gives at most two earlier head marks. Its
own opening adds no nonmodel mark, and no model tie has failed by the
selected stop. Therefore at most two fixed events occur at that stop.
At the measured cut, completed model labels and marked nonmodel labels
are disjoint and contribute at least four fixed events. The second
theorem selects two new single-row physical events after the actual
fifth opening, with unchanged event sets on the intervening plateaus.

Endpoints: `actual_qzero_rank_three_postopen_frame` and
`sharp_rank_three_postopen_two_actual_events`. These are chronology and
count results only; not a rank-three exclusion, not an ordinary order
claim on a quotient, and not a new stage bound.

Direct public imports, in dependency order, are
`ERK12WidthEighteenQZeroMeasuredEventBudget` and
`ERK12WidthEighteenClockEventGeometry`. Compile the source in the
pinned project overlay (Lean 4.36.0, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`)
using `lean -j1 -M2200 -o /private/output/ERK12WidthEighteenQZeroR3PostOpeningBudget.olean ERK12WidthEighteenQZeroR3PostOpeningBudget.lean`.
The direct check completed in 12.791 seconds and printed only
`[propext, Classical.choice, Quot.sound]` for both endpoints.
