# Consecutive literal paid degree-two and degree-one flags

`literal_paid_fixed_grid_two_full_flags` starts from the exact
`LiteralPaidFixedGrid` interface and a sufficient number of measured
events in its original prefix. It selects two successive distinct
event labels (not necessarily adjacent physical rows). At their actual
inputs the residual degrees are two and one.

At the degree-one input, a nonempty partial fixed support fails the
linear/cardinal obstruction. If it is empty, go back to the literal
last fixed-model event. Thus both selected flags have full support,
and the second weight is exactly the first times the fresh linear
factor. Both shift labels are carried as original measured events.
This theorem is characteristic zero and does not use real signs.

Direct public import: `ERK12NativePaidFixedGridEvents`.
Lean 4.36.0 (611c117b), Mathlib fc4f59e5, direct `-j1` check 1.602 s.
Standard axioms only: `propext`, `Classical.choice`, `Quot.sound`.
