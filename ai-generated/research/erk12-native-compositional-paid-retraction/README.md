# Compositional physically supported paid retractions

A paid retraction \(Q\) inside the original coordinates has a
retained set \(T\), range equal to the coordinate space on \(T\),
inclusive earlier-zero causality, exact original coordinatewise
\(b\)-products, and exact original signed \(h\)-pools. It commutes
with the true clock and obeys \(QAQ=QA\). Every original nonzero
weight is necessarily retained. Its actual projected advance
\(QAQ\) is strict in original physical order, and it transports
every finite literal paid linear word without replacing the
transported original input (in particular the old constant).

For a next raw mask \(S\subseteq T\), let \(\pi\) be its generic
latest-active projector. The only extra hypothesis needed for
the composite \(Q'=\pi Q\) is local: for original-supported
\(v\) on \(T\), \(\pi v=0\) implies \(\pi QAv=0\).
Then \(Q'\) is again a physical paid retraction, on the
intersection of \(T\) with the new retained set. If the
new projection has nontrivial kernel, the new retained set
is strictly smaller. This does not assume that the new kernel
is stable under the full original advance outside the current
supported range, and does not claim ordinary rooted order.

## Replay

Direct public imports: `ERK12LatestClockProjectionRange` and
`ERK12LatestPaidProjection`. With compiled dependencies on
`LEAN_PATH`:

    lean -j1 -M2200 -o ERK12PhysicalPaidRetraction.olean ERK12PhysicalPaidRetraction.lean

Verified without diagnostics in 9.375 seconds on the exact Lean
4.36.0 compiler `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9` and
Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The four
public endpoints print only `propext`, `Classical.choice` and `Quot.sound`.
