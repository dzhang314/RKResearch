# Original sharp spill has one clock direction and a noninvariant spread

Actual strict width 18, original HasOrder 12, and f6=7 force true F5+CF5 to have rank six and to be noninvariant. Actual F5 has rank five, also noninvariant; it admits the native one-escape head and genuine invariant core, with head length 1 through 5. No ghost/score/sign assumption is made. This is not full exclusion of f6=7 or width 18. Pinned direct replay 5.781 s (unused section-variable lint only).

## Direct public imports

- ERKNativeClockIntermediateGain
- ERK12WidthEighteenSharpRemainingRanks

Replay with Lean 4.36.0 (611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9) and Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842. Compile the published dependencies first, and use a fresh first LEAN_PATH. Run:

    lean -j1 -M2200 -o "$FRESH/ERK12WidthEighteenSpillSpread.olean" ERK12WidthEighteenSpillSpread.lean

All displayed endpoints reported only propext, Classical.choice, Quot.sound. This is a module-style pinned Mathlib replay, not a standalone Init check.
