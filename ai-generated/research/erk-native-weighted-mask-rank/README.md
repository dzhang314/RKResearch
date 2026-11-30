# Exact Vandermonde rank under literal ghost selection

The original weighted clock band has rank exactly the smaller of its coefficient-room dimension and the number of distinct active weighted labels. Selecting physically zero-weight coordinates is an explicit diagonal linear mask, transporting the entire band to the weighted evaluation with exactly that restricted seed. The original weight diagonal vanishes under this mask. No assertion about pooled weights, chronology, or order of a reduced RK tableau. Pinned replay 1.234 s.

## Direct public imports

- ERKNativeGhostRelativeRank
- RKCert.ReviewedNative.WeightedClockBand

Replay on exact pinned Lean 4.36.0 (611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9) and Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842 with fresh first LEAN_PATH:

    lean -j1 -M2200 -o "$FRESH/ERKNativeWeightedMaskRank.olean" ERKNativeWeightedMaskRank.lean

The displayed endpoints report only propext, Classical.choice, Quot.sound. Not a standalone Init test or entire width exclusion.
