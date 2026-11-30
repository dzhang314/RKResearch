# Exact original spectral selection rank and raw-origin debit

At actual strict Fin18/HasOrder 12 and f6=7 the numerical grade-six space, restricted to any literal coordinate mask, has codimension exactly min(4, number of original h-active masked clock labels) among those coordinates. The selector does not change the tableau, h, b, or original clock. Independently, for actual strict Fin18/HasOrder 12, the physical-origin coordinate costs at most one further dimension when restricting actual numerical E6 on original b-zero coordinates to the true pure raw kernel. This second result does not require f6=7.

Direct dependencies: ERKNativeWeightedMaskRank and ERK12WidthEighteenRawNumericalRank. Pinned direct replay was 1.748 s (section-variable lint only), using Lean 4.36.0 (611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9), Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842 and fresh first LEAN_PATH:

    lean -j1 -M2200 -o "$FRESH/ERK12WidthEighteenRawRankGeneral.olean" ERK12WidthEighteenRawRankGeneral.lean

Both endpoints report only propext, Classical.choice, and Quot.sound. No standalone Init or whole width exclusion claim.
