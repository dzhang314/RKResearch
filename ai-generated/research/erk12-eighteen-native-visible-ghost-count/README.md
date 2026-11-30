# The sharp original nine-zero stratum is empty

For actual strict Fin18, original HasOrder 12 and f6=7, the weighted quintic-visible case (actual diag(b) image of F5 nonzero) satisfies ℓ+1≤k≤4 and z≤2k≤8, where ℓ counts distinct original raw h-active clocks, k is the literal raw quintic rank, and z counts actual zero output weights. Its true raw sextic rank remains k, and the numerical raw restriction can add at most one origin dimension.

The separately exposed actual theorem excludes **exactly nine actual zero weights** under original strictness, HasOrder 12 and f6=7, without a visibility premise. The complementary all-raw quintic case has exactly ten. This does not exclude f6=6, visible f6=7 with eight or fewer zeros, or the ten-zero all-raw branch. No stage-bound change is claimed.

Direct public imports: ERK12WidthEighteenVisibleQuinticKernel, ERK12WidthEighteenRawRankGeneral, ERK12WidthEighteenAllRawCensus. Pinned Lean 4.36.0 (611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9), Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842 and fresh first LEAN_PATH:

    lean -j1 -M2200 -o "$FRESH/ERK12WidthEighteenVisibleGhostCount.olean" ERK12WidthEighteenVisibleGhostCount.lean

Direct pinned replay: 1.919 s. All three displayed endpoints report only propext, Classical.choice, Quot.sound. No standalone Init claim.
