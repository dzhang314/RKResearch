# Exact five-successor subtail

For a genuine six-slot retained cut, its increasing embedding has the cut itself first. Its last five original indices are exactly the retained indices strictly after that cut, and the original protected stages 17 and 18 are still the last two in that order. Nothing about new row sums is inferred. Pinned direct replay 1.474 s.

## Direct source imports

- ERK12WidthEighteenSixSlice

Replay this module with Lean 4.36.0 (611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9) and Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842, building the published source dependencies first. Use a separate output directory as the first LEAN_PATH entry. The direct invocation was:

    lean -j1 -M2200 -o "$FRESH/ERK12WidthEighteenFiveSubtailGeometry.olean" ERK12WidthEighteenFiveSubtailGeometry.lean

The displayed endpoint axiom checks reported only propext, Classical.choice, and Quot.sound. This is a module-style pinned Mathlib verification, not a standalone Init replay. This source does not prove a width-18 exclusion.
