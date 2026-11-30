# Reverse-first actual support in a strict transpose

A physical coordinate above which all reads vanish has zero
transpose advance there if the original matrix is strictly lower
triangular. In particular the maximum actual nonzero supporting
position of a nonzero vector supplies such a coordinate.

It follows that an exact equation \(a A^\top v=\operatorname{diag}(y)v\),
with any scalar \(a\), forces \(v=0\) when \(v\) is zero at every
\(y=0\) coordinate. This holds on the full original coordinate
set and does not assume that the maximal read is retained under
a quotient, nonzero-weight, or a selected clock representative.

## Replay

Direct public import: `RKCert.ReviewedNative.GradedColumns`.
With compiled pinned dependencies:

    lean -j1 -M2200 -o ERK12OriginalTransposeMaximum.olean ERK12OriginalTransposeMaximum.lean

Verified without diagnostics in 1.366 seconds on exact Lean
4.36.0 compiler `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9` and
Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. All three
printed endpoints use only `propext`, `Classical.choice` and `Quot.sound`.
