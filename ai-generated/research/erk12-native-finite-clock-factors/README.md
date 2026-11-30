# Exact scalar factors for distinct paid clock labels

The product of X−a over distinct recorded labels is monic of exactly their count and vanishes precisely on them. Exact monic quotient reduces the degree ceiling by the number of factors, including a vanishing original polynomial or an empty collection. Inserting one new clock multiplies by its one linear factor. All statements are field-level and independent of when the true clock is newly observed.

Endpoint: `finite_clock_factors_divide_paid_polynomial`. Public imports `ERK12NativeFiveGridLiftStep`, `Mathlib.Algebra.Polynomial.BigOperators`. Direct replay 1.281 s.

Pinned module-style Lean 4.36.0 (611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9), Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842, with the public and previously frozen dependencies on LEAN_PATH:

    lean -j1 -M2200 -o "$FRESH/ERKNativeFiniteClockFactors.olean" ERKNativeFiniteClockFactors.lean

Only propext, Classical.choice, Quot.sound.
