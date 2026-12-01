# Exact fixed second inverse free-axis weight has two nonconstant poles

Subtract the earlier exact doubly anchored shift-one lift from its
shift-zero lift. This gives the genuine unshifted inverse of the
fixed free-axis derivative on the model grid. Its derivative ratio
off the free clock gamma is exactly
`2/(1-x) - 2/(x-gamma) + 2/gamma`.
There is no new quadrature table. The nonconstant part cannot equal
one scalar on at least three distinct off-pole labels: the cleared
polynomial has degree at most two but a nonzero evaluation at 1.

Endpoints: `one_free_unshifted_lift_pole_read`,
`unshifted_free_two_poles_not_constant`.
Direct public import: `ERK12NativeOneFreeShiftedLift`.
Lean 4.36.0 (611c117b), Mathlib fc4f59e5, direct -j1 1.886 s.
Only propext, Classical.choice, Quot.sound.
