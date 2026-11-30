# One extra original physical read of a still-free fixed cardinal

In the actual all-raw sharp Fin18 HasOrder 12 chart, if an anchored degree <= 5 scalar column can be matched by the original invariant core before inputStop, its strict advance is zero through one additional literal row. The primitive of that scalar column can therefore be read in actual U + w P_r before outputStop, provided outputStop.val <= inputStop.val + 1 and the true late spill is still zero there.

The second theorem applies this rule to any fixed Q=0 model cardinal whose constant is still clearable on the old input prefix. Both cut stops must lie within the measured original cut. No row deletion, quotient order, reverse order, or first-opening conclusion is assumed or derived by this packet alone.

Public import graph: ERK12WidthEighteenActualNextPrimitive publicly imports ERK12WidthEighteenPrefixPrimitiveShadow; ERK12WidthEighteenQZeroOneStep publicly imports ActualNextPrimitive and ERK12WidthEighteenQZeroConstantMatching. Replay on pinned Lean 4.36.0 (611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9), Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842:

    lean -j1 -M2200 -o "$FRESH/ERK12WidthEighteenActualNextPrimitive.olean" ERK12WidthEighteenActualNextPrimitive.lean
    lean -j1 -M2200 -o "$FRESH/ERK12WidthEighteenQZeroOneStep.olean" ERK12WidthEighteenQZeroOneStep.lean

Direct replay 2.512 and 1.234 s respectively. Both theorem printouts list only propext, Classical.choice, Quot.sound.
