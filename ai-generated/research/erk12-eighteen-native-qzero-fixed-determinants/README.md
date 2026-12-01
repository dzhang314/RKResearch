# Native use of the portable determinant formulas

The literal portable sizes 2, 3 and 4 are exactly Mathlib matrix
determinants over the reals. In particular the portable skip index
matches Fin.succAbove, and the four-by-four Laplace expansion uses
exactly these minors. An actual nonzero three-vector kernel forces
the literal three-by-three determinant to vanish.

Check ERK12QZeroFixedDeterminants with pinned Lean 4.36.0 and
Mathlib fc4f59e, one direct thread, after the independently public
ERK12QZeroRoundedRealSound/portable SquareArithmetic source bank
and cached Mathlib.LinearAlgebra.Matrix.Nondegenerate.
Both endpoint axiom reports standard-only, worker 1.76 seconds.
Two harmless sequencing lints; no compiled arithmetic or tableau
assumptions in these generic finite-dimensional statements.
