# Actual anchored primitive affine obstruction at the unscaled clock

The fixed true primitives are attached to the scaled polynomial arithmetic with checked factor 420 * 132^2 and common nonzero row factor 7 * (132 x)^2. The fixed scalar clock x cannot be zero at any true model root. Multiplying each affine evaluation by the same factor 132 identifies its coefficient vector on the scaled clock. The exact four-read determinant therefore forces both actual unscaled affine output polynomials to be zero. There is no tableau, weight, chronology, or reverse-order assumption here.

Direct public imports: ERK12AffineCardinalLinear, ERK12NativeCardinalPrimitive, Mathlib.Algebra.Polynomial.Degree.SmallDegree. Replay pinned Lean 4.36.0 (611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9), Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842:

    lean -j1 -M2200 -o "$FRESH/ERK12AffineCardinalUnscaled.olean" ERK12AffineCardinalUnscaled.lean

Checked 3.890 s. The endpoint lists only propext, Classical.choice, Quot.sound.
