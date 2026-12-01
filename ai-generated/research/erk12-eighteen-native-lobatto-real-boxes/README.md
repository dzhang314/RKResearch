# Real semantics and fine boxes for the three-unit Lobatto receipt

Two independent checked steps. The interval tape's output encloses exactly
60 times the true primitive of X times the selected monic product for up to
four actual factors. This is a generic box-table theorem using the published
exact factor/Horner operations. Separately, the fixed degree-five polynomial
D has one real root in each of its five declared rational fine boxes and no
other real roots. The existence step uses opposite evaluated endpoint signs
and the IVT; the degree count proves exhaustiveness. The tableau's physical
clock order is not assumed.

Pinned direct replay (Lean 4.36.0 / Mathlib fc4f59e):

1. `ERK12WidthEighteenLobattoIntervalTapeSound.lean`, with the published
   portable LobattoOmittedIntervals and GaussIntervalPrimitiveTape modules.
2. `ERK12WidthEighteenLobattoRealRootBoxes.lean`, with the above, the
   published WeightXOneMinusXFixedFive, and the same pinned real continuity
   dependencies as the public GaussRealRootBoxes.

The worker's exact passing times were 2.97 s and 3.04 s, single thread.
All printed axioms are propext, Classical.choice, Quot.sound. No
compiler-evaluated fact or root approximation is used. This packet does not
yet transfer all finite masks to actual roots or exclude any order chart.
