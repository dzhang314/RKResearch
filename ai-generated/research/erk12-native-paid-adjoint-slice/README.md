# Exact original weighted adjoints on a retained strict slice

A for-each-clock \(h\)-pool preservation law preserves its original
row weighted by every scalar function of the true clock. The same
is true of the \(b\)-row from coordinatewise weighted preservation.
The proof is finite exact grouping and uses no common sign.

For an original literal transpose law \(A^\top u=w\), if both
rows are retained by a physical paid retraction, the same law
holds with their literal restrictions and the true strict slice
advance. Evaluate on each original zero-extended physical axis
and use the exact paid transportation of its one-advance word.
This does not assume ordinary order of a reversed or shortened
tableau, nor does it rebuild its numerical clock from row sums.

## Replay

Direct public imports: `ERK12PhysicalPaidExtension`,
`ERK12PhysicalPaidRowTrace`, and reviewed `RowAnnihilator`.
With compiled pinned dependencies:

    lean -j1 -M2200 -o ERK12PaidAdjointSlice.olean ERK12PaidAdjointSlice.lean

Verified without diagnostics in 2.556 seconds on exact Lean
4.36.0 compiler `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9` and
Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. All three
printed endpoints use only `propext`, `Classical.choice` and `Quot.sound`.
