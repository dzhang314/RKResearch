# Four true nodes and a double origin anchor define an exact line

Any degree-six polynomial with zero value and derivative at 0 and zeros at four distinct nonzero nodes is precisely a scalar multiple of X^2 times their monic quartic product. The separate monic-grid lemma matches a given degree-five monic polynomial to the literal product of its five distinct roots by removing the highest coefficient and using exact separation. Both identities include all zero polynomials where appropriate and impose no arithmetic model shape.

Endpoints: `four_model_double_anchor_line`, `monic_quintic_eq_full_clock_factors`. Public imports `ERKNativeFiniteClockFactors`, `Mathlib.Algebra.Polynomial.Derivative`. Direct replay 7.107 s.

Pinned module-style Lean 4.36.0 (611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9), Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842, with reviewed dependencies on LEAN_PATH:

    lean -j1 -M2200 -o "$FRESH/ERK12NativeFourModelAnchoredLift.olean" ERK12NativeFourModelAnchoredLift.lean

Only propext, Classical.choice, Quot.sound.
