# Actual fixed quintic, normalized Jacobi identity and simple roots

The checked monic polynomial is precisely the original D divided by 132. Its degree is five, with leading coefficient one, and it has the same zeros as the original scalar clock polynomial. The exact differential identity X(1−X)D''+(2−4X)D'+40D=0 specializes to the modeled roots. The explicit integral Bézout for the unscaled polynomial and its derivative has right side 10, so the actual derivative is nonzero at every root over a characteristic-zero field. Independent exact SymPy also verified all those identities and the two endpoint values, but the theorem itself is kernel checked without numerical/compiled data.

Endpoints: `fixed_completion_D_is_original_root`, `fixed_completion_Jacobi_read`, `fixed_completion_D_simple`. Main import `ERK12NativeCardinalPairBezout`; public Mathlib monic polynomial basics. Direct replay 2.724 s.

Pinned module-style Lean 4.36.0 (611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9), Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842, with the public and previously frozen dependencies on LEAN_PATH:

    lean -j1 -M2200 -o "$FRESH/ERK12NativeFixedCompletionJacobi.olean" ERK12NativeFixedCompletionJacobi.lean

Only propext, Classical.choice, Quot.sound.
