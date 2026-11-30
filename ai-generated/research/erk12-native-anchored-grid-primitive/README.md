# Exact anchored quintic primitive inverse on five nodes

For the actual reviewed ordinary graded primitive J over a characteristic-zero field, (J f)'=f. If deg f <= 5 and f(0)=0, then J f=X^2 U with deg U <= 4. On five pairwise distinct nonzero nodes M, the true evaluated values v of J f therefore determine U by Lagrange interpolation of v(x)/x^2. Differentiating the interpolated lift recovers f as a polynomial. No reverse order, model differential identity, or numerical solver enters.

Endpoint: `reviewed_primitive_five_grid_inverse`. Main imports: `ERKNativeFinitePolynomialMultiplier`, `RKCert.ReviewedNative.GradedPrimitives`. Direct check 1.678 s.

Pinned module-style Lean 4.36.0 (611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9), Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842. With published and separately frozen direct predecessors on LEAN_PATH:

    lean -j1 -M2200 -o "$FRESH/ERK12NativeAnchoredGridPrimitive.olean" ERK12NativeAnchoredGridPrimitive.lean

Standard axioms only: propext, Classical.choice, Quot.sound. No compiler or numerical trust leaf.
