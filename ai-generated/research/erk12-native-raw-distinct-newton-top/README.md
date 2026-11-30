# Nonzero affine h pivot prevents every early exterior loss

On a strict linear six-slot slice, assume five distinct
\(h\)-active exterior clocks, actual protected penultimate
\(b,Y\ne0,\ h=-bY^2\), actual terminal \(b\ne0,\ Y=h=0\),
and a nonzero literal final edge. Assume the stated ordinary
and backward paid moments and the quadratic adjoint law
\(2A^\top(bY)=bY^2+h\).

Suppose the affine \(h\)-advance law has a **nonzero polynomial**
of degree \(<2\), with the protected penultimate root. A first
exterior loss would force \(h=-bY^2\) at the true second reverse
donor by the independently checked finite moment detector.
Its \(A^\top(bY)\) read is then zero. Strictness and the silent
end leave only one possible contributing read, from the
protected penultimate, so that edge would be zero. At the same
donor \(A^\top h=0\), giving a second distinct root of the
same nonzero affine polynomial, a contradiction.

Any initial exterior-visible vector therefore has nonzero
fifth ordinary tap under these assumptions. This is nonzero
visibility, not a sign assertion. No quadratic or cubic
leading-coefficient guard or ordinary RK order for the
slice is assumed. Earning the nonzero affine pivot and
the actual retained row/moment bindings is separate.

## Replay

Direct public imports: `ERK12RawNewtonLossMoments` and reviewed
`WeightedClockBand`. With pinned dependencies:

    lean -j1 -M2200 -o ERK12RawNewtonNoLoss.olean ERK12RawNewtonNoLoss.lean

Verified in 2.044 seconds on exact Lean 4.36.0 compiler
`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9` and Mathlib
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. One harmless
unused-instance lint. All three endpoints use only
`propext`, `Classical.choice` and `Quot.sound`.
