# Actual scalar primitive and Cramer-direction calibration

The exact box program's j420 read is the ordinary primitive
of a monomial scaled by 420 for exponents 0 through 6. This
binds the actual deg≤4 polynomial evaluation and XP primitive,
the literal fixed Lobatto D coefficients, and the exact JD/J(XD)
normalizations. No RK conditions are assumed in this scalar layer.

For each branch the programme's Cramer directions equal the
actual coefficient expansion after multiplying by the common
pivot determinant. The early-zero branch has two constant rows
and three free coefficients; the no-earlier-zero branch has
three constant rows and two free coefficients. These are exact
division-free identities; a separate receipt proves each pivot
is nonzero on the corresponding real grid.

Pinned Lean 4.36.0, Mathlib fc4f59e, one direct thread, both
standard-only: ERK12QZeroPrimitiveCalibration after exact public
ERK12QZeroRoundedRealSound and ERK12WeightXOneMinusXFixedFive;
independent ERK12QZeroCramerDirections after RoundedRealSound.
Worker 1.79s and 2.07s. Actual contact packing is separate.
