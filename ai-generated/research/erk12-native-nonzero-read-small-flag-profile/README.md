# ERK12 arbitrary-shift nonzero-top profile

On five nonendpoints of a monic quintic with simple roots and the
on-root Jacobi identity, assume a full-support anchored derivative
family of degree one or two and a genuine nonzero top read. The shift
equals one. The input weight z and a low-degree polynomial R obey
R(x) z(x) = x^2 D'(x) on the grid, while
(1-x)^2 R(x) = k (x-1)^n for a nonzero k and n <= s+3.

The existing native commutator gives R. Its rational multiplier
preserves the bounded polynomial space and hence is constant.
Clearing the verified nonzero denominators on all five nodes gives
an exact degree-at-most-four polynomial equality. Multiplication
by one endpoint factor gives a shifted Euler equation for
G=(1-X)^2 R, whose true root at one identifies the shift.
No sign or fitting assumptions are used. The shift need not be a
model root. This is a scalar necessity, not a whole tableau result.

Endpoint: `nonzero_read_small_scalar_flag_profile`. Direct public
imports are `ERK12NativeCompletionReadMultiplier`,
`ERK12NativeJacobiResidualCorrection`, and
`ERKNativeShiftedEulerMonomial`. The direct single-thread check
on Lean 4.36.0 / Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842
took 2.767 seconds. Its axiom print is
[propext, Classical.choice, Quot.sound].
