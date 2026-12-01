# Positive single shadow and the dormant-stage obstruction

The field-generic exact primitive identity is

    J[X (X − a)^2](x) = x^2 ((a − 2x/3)^2/2 + x^2/36).

It is strictly positive when x is nonzero in an ordered field, without
requiring x or a to be in the unit interval.

The actual chronological leaf subtracts the clock-weighted indicator of
the original stable core from the polynomial test. This exactly clears
all true core-supported coordinates. If every earlier exterior clock is
either zero or a, the remaining original predecessor reads vanish.
Strictness forces the stage advance to be zero; the true F5 head model
at an exterior dormant stage, however, pays the strictly positive
primitive. The resulting contradiction needs the original indicator
and the F4 inclusion of the core; it assumes no ordinary order of a
truncated or quotient tableau.

Compile `ERKNativePositiveSingleShadow.lean` and then
`ERK12WidthEighteenMinimumDormantOneClock.lean`, with their direct
public imports and pinned Lean 4.36.0 / Mathlib fc4f59e5. The two
single-thread checks took 1.49 and 1.36 seconds. Every printed theorem
uses only `propext`, `Classical.choice`, and `Quot.sound`.
