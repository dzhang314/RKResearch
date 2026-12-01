# Literal weight-X Jacobi divided difference and paid cubic shape

The first source proves evaluation of the exact numerator
`J5(x)·J6(z) − J6(x)·J5(z)` as `(z−x)·M(x,z)`
over any commutative ring, with no division. The second checks
the actual monic cubic remainder on each coefficient; the
three rational row scales are exactly 78/5, 13/25, 13/25.
These are not compatible-root guesses or a resultant selection.

The third checks the two primitive reads of every monic cubic.
After canceling only the actual nonzero x power, their two
equations determine the lower coefficients. The shape is
`X³ + u X² − (6/5)x(u+x)X + (3/10)x²u+(2/5)x³`.
No leading coefficient of any remainder is assumed nonzero.

Build `ERK12WeightXCubicDividedDiff.lean`,
`ERK12WeightXCubicRemainder.lean`, and
`ERK12WeightXCubicPrimitiveShape.lean` in order, after the
previous scalar data source. Pinned Lean 4.36.0 / Mathlib
fc4f59e5, -j1: 1.87/2.00/1.53 s. Standard axioms only.

Regenerate/check the first two files using the previous
two frozen siblings, from this packet's directory:

    PYTHONPATH=../erk12-eighteen-native-weight-x-cubic-projection:../erk12-eighteen-minimum-live-two-jacobi-linear-bezout \
      python3 make_lean_remainder.py --out . --check

The final normalized Jacobi model and root-count application
are separate. This packet does not itself mention tableau order.
