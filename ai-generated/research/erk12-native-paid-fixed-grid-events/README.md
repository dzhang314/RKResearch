# Empty fixed-model support requires the actual earlier selected event

`LiteralPaidFixedGrid` specifies an exact one-original-row paid forward
advance at each change of the distinct measured event set, with residual
input degree equal to capacity minus the earlier event count. The scalar
weight is a fixed nonzero model seed multiplied by the actual event hull.

`literal_paid_grid_all_models_early_false` rules out empty support before a
central small-degree transition. If all fixed model labels have been
measured by such a cut, go back to the literal last selected model event,
not necessarily to the immediately preceding full event. Its input has
exactly one active model. The actual count still has room for its cardinal
test, whose primitive is nonzero at an already missing model.

Direct public imports: `ERKNativeClockBlockSelectedEvents`,
`ERK12NativeSmallActiveCardinalExit`, `ERKNativeFiniteClockFactors`.
Lean 4.36.0 (611c117b), Mathlib fc4f59e5, direct `-j1` check 2.161 s.
Only `propext`, `Classical.choice`, `Quot.sound`.
