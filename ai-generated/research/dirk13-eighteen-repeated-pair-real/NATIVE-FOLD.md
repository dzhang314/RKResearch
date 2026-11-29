# Native graded-fold order certificate for the real eighteen-stage chart

`RKResearch.Certified.Graded.DIRK13Hermite.FoldChecks.hasOrder`, in
[`DIRK13HermiteOrder.lean`](../../lean/RKCert/ReviewedNative/DIRK13HermiteOrder.lean),
proves native `RKResearch.HasOrder 13 A b` from the actual low geometry
and finite fold relations in the real repeated-pair construction. The
theorem `FoldChecks.exactOrder` adds the separate strict order-14 bush
premise and gives `HasOrder 13 A b ∧ ¬ HasOrder 14 A b`.

The order adapter is **conditional on the physical fold premises**. The
real numerical witness is proved exactly by the separate polynomial
and rigorous enclosure proof in [README](README.md). This native
certificate alone is not yet an end-to-end Lean instantiation of the
specific literal coefficients or of their real common root.

The actual high heads and physical transpose are handled by
[`DIRK13HermiteProbes.lean`](../../lean/RKCert/ReviewedNative/DIRK13HermiteProbes.lean).
Its four backward spaces, decreasing from forward grade 6 to grade 9,
are `span(G,H,yH,y²H,y³H)`, `span(G,H,yH)`, `span(G,H)`, and
`span(G)`. They are zero thereafter. The true affine read `NᵀH`
lands in `span(H,yH)` and the additional read `Nᵀ(yH)` lands in
the grade-six probe. There is no `Nᵀ(y²H)` premise. The precise
index budget admits reverse defects `D_j` only for `d+j≤11`.

The low forward band through grade six is the existing native
`zeroSpace A`, made of actual normalized rooted differences;
only its vanishing on the designated weighted-support rows and
its projected size-seven probe payment are premises. No low
or high `HasOrder` premise is taken. The high band imposes the
four changing probes on the literal linear excess `Z` and all
payable reflected output moments. Low×high products are handled
by zero values on live rows and the fold's polynomial copy-mask
identity. Matrices need not have positive weights or distinct
physical clocks for the conditional theorem. The concrete packet's
live set is all ten new rows and the three old copies.

The separate physical obligations are: the two named low checks;
the actual `A`, clock, and low-product excess identities; the
scalar-power excess bounds; the six reverse integration identities
and nine top band reads in the printed graded form; the signed
quadrature through degree twelve; and the independent next-bush
failure. The theorem kernel-checks the entire rooted induction
from these obligations, not just a table of elementary weights.

Pinned Lean is `4.36.0` (`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`),
with Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
Compile the three project dependencies `GradedProducts`,
`DIRK13HermiteProbes` and `DIRK13HermiteOrder` in that order, with
the usual imported `RKResearch` and Mathlib oleans on `LEAN_PATH`.
The kernel axiom report is in `native-fold-replay.txt`.
