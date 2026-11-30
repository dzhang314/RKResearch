# Exact original E6 rank on an arbitrary literal zero-weight mask

For actual strict original width 18 and original HasOrder 12 with f6=7, the true E6 intersects the coordinate kernel of an arbitrary selector a in codimension four whenever the physically a-zero rows have at least four distinct original h-active clocks. The signed quadratic residual, weight vector, underlying clocks and original rooted order all remain unchanged; a is used only for selection. The equality is in the full original coordinates and applies even when the physical origin belongs to the mask. A separate theorem identifies the a=b specialization with the original raw h-site definition.

Direct public imports: ERK12WidthEighteenAllRawQuintic and ERKNativeGhostRelativeRank. The codimension theorem does not require all F5 to be raw; its application to the exact ten-stage ghost count will require that premise. Replay with Lean 4.36.0 (611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9), Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842, fresh first LEAN_PATH:

    lean -j1 -M2200 -o "$FRESH/ERK12WidthEighteenRawNumericalRank.olean" ERK12WidthEighteenRawNumericalRank.lean

Direct replay 6.437 s wall, 2.183 s user; deprecated syntax lints only. Both endpoint axiom checks reported only propext, Classical.choice, Quot.sound. No standalone stock or full width-exclusion claim.
