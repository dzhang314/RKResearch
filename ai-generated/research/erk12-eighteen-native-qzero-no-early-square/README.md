# Native no-earlier-zero scalar exit, guarded only by the two actual ranks

The no-earlier-zero case uses the separately paid anchored constant-head
contact from the original tableau. After exact denominator-cleared
Cramer expansion the actual polynomial profile has two free
coordinates. The first affine quotient makes the three actual
columns dependent on every one of the four sampled triple tests.
Nonsingularity forces both free coordinates to zero. The independently
verified pivot then kills the complete degree-four profile. No
numeric value at a foreign zero or unknown leading coefficient is
assumed. The source does not import the early-zero endpoint.

Check ERK12QZeroNoEarlySquareExit with pinned Lean 4.36.0, Mathlib
fc4f59e, one direct thread, after exact ERK12QZeroScalarVectorReads
and original ERK12WidthEighteenMinimumQZeroScalarIngress. Standard
axioms only, worker 1.51 seconds. An actual ordered-root receipt
still supplies the two explicit rank assumptions in this module.
