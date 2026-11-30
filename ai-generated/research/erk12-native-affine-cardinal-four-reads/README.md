# Four true scaled reads bind the native affine-cardinal determinant

On at least four distinct literal roots other than t, the reduced H_t and H_s affinity equation expands to a degree-at-most-three coefficient vector via the actual quartic quotient Q_t. The cubic is determined by its four evaluations. Its four zero coefficients put the corresponding transformed affine vector in the kernel of the exact 4 by 4 determinant from the prior packet. That determinant is nonzero on any ordered distinct pair of true roots. Therefore all four original affine coefficients are zero, with only the actual off-diagonal s != t used to reverse the divided difference transformation.

Direct public imports: ERK12AffineCardinalUnit, Mathlib.LinearAlgebra.Lagrange, and Mathlib.LinearAlgebra.Matrix.NonsingularInverse. No tableau, chronology, or ordinary-order assumption. Pinned Lean 4.36.0 (611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9), Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842:

    lean -j1 -M2200 -o "$FRESH/ERK12AffineCardinalLinear.olean" ERK12AffineCardinalLinear.lean

Checked 8.807 s. The four-read endpoint lists only propext, Classical.choice, Quot.sound.
