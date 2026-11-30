# Actual sextic raw bank when the whole quintic flag is raw

Under actual strict width 18, original HasOrder 12, f6=7, and the explicit conditional assumption F5⊂ker diag(b), original F6∩ker diag(b) is exactly the true rank-six clock spread of F5. All origin-anchored raw vectors with each original local h-pool separately zero are already in true F5. Consequently at least five distinct raw h-active original numerical clocks occur: four or fewer would make all of the true sextic raw bank invariant by the four original moment tests. No dropped-origin assumption, unweighted reverse order, or conclusion for BF5≠0 appears. Pinned check 12.077 s.

## Direct public imports

- ERK12WidthEighteenSpillSpread
- ERKNativeInvariantSubspread
- ERK12WidthEighteenLiteralSuffixKernel

Replay with Lean 4.36.0 (611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9) and Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842, after building these dependencies. Use a fresh first LEAN_PATH and:

    lean -j1 -M2200 -o "$FRESH/ERK12WidthEighteenAllRawQuintic.olean" ERK12WidthEighteenAllRawQuintic.lean

All displayed endpoints reported only propext, Classical.choice, and Quot.sound. Module-style pinned Mathlib replay; not a standalone Init result.
