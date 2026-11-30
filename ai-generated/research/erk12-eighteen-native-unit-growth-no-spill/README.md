# Original pure unit growth implies no living spill

Actual strict width 18, original HasOrder 12, and f6≤f5+1 suffice for the original grade-six pure space to be the entire clock spread of true grade five, hence give NoLivingSpill. The proof is independent of the guarded exit. Pinned replay was 1.377 s.

## Direct public imports

- ERK12WidthEighteenNoSpillFibres
- RKCert.ReviewedNative.ForwardNodalGain
- RKCert.ReviewedNative.NativeClockStaircase

Replay with Lean 4.36.0 (611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9) and Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842, building the recorded direct imports first. Use a fresh first LEAN_PATH entry and:

    lean -j1 -M2200 -o "$FRESH/ERK12WidthEighteenUnitGrowthNoSpill.olean" ERK12WidthEighteenUnitGrowthNoSpill.lean

All displayed endpoints reported only propext, Classical.choice, and Quot.sound. Pinned Mathlib only; no stock Init or compiler axiom claim.
