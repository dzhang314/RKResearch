# Generic protected row reads of the chronological remainder

On any strict finite slice with a top-visible vector, the
penultimate cyclic column has a nonzero penultimate coordinate.
A nonzero penultimate \(h\)-coefficient and silent terminal one
therefore give a genuinely nonzero \(h\)-read. No inverse of
an unprotected coordinate is used.

For any scalar linear functional, if it annihilates the permitted
late chronological remainder and the actual tested commutator,
then the signed gap times its read of the reciprocal combination
is zero. This generic proof is separated from all concrete
dimensions and hence does not force symbolic expansion of a
six-stage tableau. A second lemma expands this combination
linearly. The hypotheses are exact paid individual reads, not
ordinary order on a shortened slice.

## Replay

Direct public import: `ERK12RawProtectedCyclicCut`. With pinned deps:

    lean -j1 -M2200 -o ERK12RawProtectedReadBase.olean ERK12RawProtectedReadBase.lean

Verified in 1.774 seconds on the exact Lean 4.36.0 compiler
`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9` and Mathlib
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. One harmless
unused-instance lint. Both printed endpoints use only `propext`,
`Classical.choice` and `Quot.sound`.
