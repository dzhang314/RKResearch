# Rank and clock stability of original-prefix zero extension

Zeroing all coordinates at and after an original physical index is just a linear coordinate mask. Its image of any original subspace has the same dimension as the literal restriction to rows before the cut. The entire mask has rank equal to the original index value. It commutes with the unchanged coordinate clock, so a clock-stable original core still has stable masked prefix image. No RK order transport or global independence assertion enters.

Direct public dependency: RKCert.ReviewedNative.PhysicalRestrictionDual. Pinned direct replay 3.167 s on Lean 4.36.0 (611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9), Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842 with independently checked dependencies and fresh first LEAN_PATH:

    lean -j1 -M2200 -o "$FRESH/ERKNativePrefixZeroExtension.olean" ERKNativePrefixZeroExtension.lean

All endpoint axiom lists are subsets of propext, Classical.choice and Quot.sound. This is not an Init-only module.
