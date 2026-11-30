# Invariant bank inside a noninvariant unit spread

Any clock-invariant submodule of the clock spread of F must already be inside F if the spread has at most one added dimension and itself is noninvariant. A hypothetical outside vector fills that one direction and makes F plus the invariant bank equal to the spread; this sum is preserved by the clock. Abstract finite-dimensional linear algebra; pinned check 7.731 s.

## Direct public imports

- Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

Replay with Lean 4.36.0 (611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9) and Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842, after building these dependencies. Use a fresh first LEAN_PATH and:

    lean -j1 -M2200 -o "$FRESH/ERKNativeInvariantSubspread.olean" ERKNativeInvariantSubspread.lean

All displayed endpoints reported only propext, Classical.choice, and Quot.sound. Module-style pinned Mathlib replay; not a standalone Init result.
