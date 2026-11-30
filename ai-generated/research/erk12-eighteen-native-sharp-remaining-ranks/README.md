# Original quintic rank and precise sharp residue

For any characteristic-zero field, actual strict width 18 and original HasOrder 12 force f5=5 by contradicting the (6,7) case through unit growth and the sharp no-spill exit. If f6=7, actual genuine living spill and two distinct nonzero-weight physical rows with exactly the same original clock are required. Neither this genuine spill/repeated branch nor the f6=6 branch is excluded here. Build the distinct-Newton endpoint and unit-growth module before this wrapper; pinned replay was 1.459 s.

## Direct public imports

- ERK12WidthEighteenUnitGrowthNoSpill
- ERK12WidthEighteenDistinctNewtonExit

Replay with Lean 4.36.0 (611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9) and Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842, building the recorded direct imports first. Use a fresh first LEAN_PATH entry and:

    lean -j1 -M2200 -o "$FRESH/ERK12WidthEighteenSharpRemainingRanks.olean" ERK12WidthEighteenSharpRemainingRanks.lean

All displayed endpoints reported only propext, Classical.choice, and Quot.sound. Pinned Mathlib only; no stock Init or compiler axiom claim.
