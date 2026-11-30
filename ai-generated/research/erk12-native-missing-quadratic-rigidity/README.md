# Missing-one-model quadratic derivative rigidity

Let K be a characteristic-zero field, gamma nonzero, and S at least four distinct nonzero clocks avoiding gamma. If lifts X^2 U_P (deg U_P <= 4) vanish with their derivatives at gamma, and their values at each active x are (x-a) z(x) P(x) with z(x) nonzero and deg P <= 2, the preceding canonical lemma forces U_P=(X-gamma)^2 k P for a common nonzero k. If all derivative reads lie in z P_2 on S, the diagonal multiplier (x-a)(2/x + 2/(x-gamma)) must be constant on S. Its cleared polynomial has degree at most two, hence vanishes identically. At 0 and gamma this gives a=0 and a=gamma, impossible.

Endpoint: `missing_model_quadratic_derivative_family_false`. No fixed Jacobi polynomial, order, tableau, or actual chronology assumption. The paid family on the real width-18 chart must still be derived from original coordinates. Main import: `ERK12NativeMissingModelCanonical`. Direct check 8.619 s.

Pinned module-style Lean 4.36.0 (611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9), Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842. With published and separately frozen direct predecessors on LEAN_PATH:

    lean -j1 -M2200 -o "$FRESH/ERK12NativeMissingQuadraticRigidity.olean" ERK12NativeMissingQuadraticRigidity.lean

Standard axioms only: propext, Classical.choice, Quot.sound. No compiler or numerical trust leaf.
