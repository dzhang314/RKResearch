# Exact degree-three coefficient kernel for two free cardinals

At four distinct centered model roots of H(t,X), any affine
linear relation of R(s,X) and R(t,X) yields a degree-three
polynomial with four true zeros. The coefficient vector
is the literal centered matrix times the transformed affine
coefficients. Its determinant is the verified off-diagonal
unit, so the transformed coefficients vanish. Since s differs
from t, the original affine coefficients also vanish.

Endpoint: center_fourth_no_affine_relation.
Direct public project imports: ERK12NativeCenteredCardinalFourthBezout
and ERKNativeFinitePolynomialMultiplier. Additional Mathlib
imports are Matrix.Nondegenerate and Polynomial.BigOperators.

Lean 4.36.0 / Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842, direct -j1,
checked in 6.508 seconds with [propext, Classical.choice, Quot.sound].
