# Different true head reads at two measured same-clock rows over zero core

The original E6 separates any two distinct original rows sharing a numerical clock. On the measured prefix in the actual all-raw sharp chart, the sole admissible local data are the scalar constant and the one physical head over the invariant core. When this core is zero, equal head reads at the two actual rows would make every E6 column equal on them, contradicting the separately witnessed original two-row restriction. Thus the physical head reads must differ. This is not global prefix surjectivity or a quotient ordered method.

Direct public import: ERK12WidthEighteenPrefixTwoReads. Pinned Lean 4.36.0 (611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9), Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842:

    lean -j1 -M2200 -o "$FRESH/ERK12WidthEighteenCoreZeroHeadDistinct.olean" ERK12WidthEighteenCoreZeroHeadDistinct.lean

Direct 1.733 s; only propext, Classical.choice, Quot.sound. Both positions are original Fin18 slots measured before the actual cut.
