# Exact protected physical ordinals and actual h grades

The increasing enumeration of the actual retained six-slot tail
identifies its last two zero-based ordinals 4 and 5 with actual
original rows seventeen and eighteen. They are not designated
at arbitrary compressed positions. Every original index of the
retained tail appears exactly once in the enumeration.

From original `HasOrder 12` and \(f_6=7\), the rank-sharp
backward band pays the actual row \(hY^k\) in reverse index
\(n\) for \(k<n\leq4\). The total budget with original forward
grade \(j\) is \(j+n+2\). Hence \(h\) kills original \(E_9\)
and \(hY\) kills original \(E_8\); neither statement spends a
further forward grade. Also \(hA\) lies in the exact span of
\(h,hY\). Therefore a vector annihilated by both those rows
is annihilated by \(hA\), with no nonzero slope assumed.

These are original tableau and original grade facts. The module
does not assert root order for a shortened matrix.

## Replay

Direct public imports: `ERK12WidthEighteenRetainedSharpStep`
and `ERK12PhysicalPaidRowTrace`. Compile with pinned deps:

    lean -j1 -M2200 -o ERK12WidthEighteenSixSlice.olean ERK12WidthEighteenSixSlice.lean

Verified in 2.648 seconds on the exact Lean 4.36.0 compiler
`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9` and Mathlib
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. One harmless
unused-instance lint. All five public endpoints print only
`propext`, `Classical.choice` and `Quot.sound`.
