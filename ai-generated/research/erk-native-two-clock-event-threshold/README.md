# Separate physical event hulls at an exact cumulative threshold

If an original row can grow at most one of the two clock event hulls,
their summed cardinal grows by at most one. Once the literal cut has
enough events, locate the actual one-row transition across any exact
positive count. Individual hulls also remain unchanged across an
equal-total literal plateau by monotonicity and finite cardinality.
No numerical label with two successive physical reads is collapsed.

Endpoints: `literal_two_clock_event_threshold`,
`two_clock_event_sets_constant_on_equal_total`. Direct public import:
`ERKNativeCommonTwoEventClock`. Lean 4.36.0 (611c117b), Mathlib
fc4f59e5, direct `-j1` check 2.091 s. Only
`propext`, `Classical.choice`, `Quot.sound`.
