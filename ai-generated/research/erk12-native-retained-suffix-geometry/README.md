# Exact original chronology for a moving retained tail

The increasing physical enumeration of a retained finset provides
a literal original position with any specified admissible number
of retained positions after it. In particular, a six-slot window
begins at an actual kept coordinate whenever at least six remain.

A stronger invariant remembers how prior folds were allowed:
for each erased original position \(i\), at most five retained
positions are at or after \(i\). The identity satisfies it.
A local raw fold confined to a currently retained suffix of at
most six positions preserves it: for a newly erased coordinate
one subtracts that actual coordinate from the old count, and
for a previously erased one the retained set only decreases.
Therefore in any eventual exactly six-slot window, **every**
original row before its first retained position is still present.
No original physical prefix is silently shortened for subsequent
original-row rank or causality tests.

## Replay

Direct public import: `ERK12PhysicalPaidRetraction`. The local
private imports are `Mathlib.Data.Finset.Sort` and
`Mathlib.Order.Interval.Finset.Fin`. With compiled dependencies:

    lean -j1 -M2200 -o ERK12RetainedSuffixGeometry.olean ERK12RetainedSuffixGeometry.lean

Verified in 1.558 seconds on the exact Lean 4.36.0 compiler
`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9` and Mathlib
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. One harmless
`push Not` lint is present. The three public endpoints print only
`propext`, `Classical.choice` and `Quot.sound`.
