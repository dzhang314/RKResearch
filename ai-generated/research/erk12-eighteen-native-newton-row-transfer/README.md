# Paired original and retained Newton adjoint laws

The exact original bounded-degree \(bY^j\) and \(hY^k\) primitive
rows are bound to their physically restricted linear transpose
laws. The **same** polynomial occurs in each original and
retained equation; so does its actual protected penultimate root
or evaluation. A cleared scalar factor on the adjoint input is
preserved linearly. The result is not a fresh set of polynomials
fitted to weakened or newly invented clocks.

The target of an original adjoint identity is itself preserved
whenever its source row is preserved, because the actual
retraction obeys \(QAQ=QA\). The public pointwise polynomial
evaluation theorem identifies the weighted polynomial vector
without unlocking type-specific implementation details.

This module transfers only linear adjoint equalities; it assumes
no ordinary order of the retained slice or its transpose and
does not prove nonzero leading degrees.

## Replay

Direct public imports: `ERK12WidthEighteenNewtonOriginalRows`
and `ERK12PaidAdjointSlice`. With pinned dependencies:

    lean -j1 -M2200 -o ERK12WidthEighteenNewtonRowTransfer.olean ERK12WidthEighteenNewtonRowTransfer.lean

Verified in 2.436 seconds on exact Lean 4.36.0 compiler
`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9` and Mathlib
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, with only
unused instance and simp lints. The three public endpoints
print only `propext`, `Classical.choice` and `Quot.sound`.
