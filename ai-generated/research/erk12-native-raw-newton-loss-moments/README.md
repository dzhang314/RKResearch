# A first exterior loss forces the second donor quadratic identity

On a strict six-slot paid slice with five distinct \(h\)-active
exterior clocks, suppose the \(j\)-th cyclic vector has a nonzero
exterior part, \(0\leq j\leq3\), and the next vector has none.
At most \(n=5-j\) exterior positions still contribute. The
specified \(n-1\) paid \(h\)-moments vanish. The specified ordinary
consecutive moments and the silent reflected terminal clock make
its \(bY^2\)-weighted moments vanish too.

Use the constant-multiplier detector after stripping only the
terminal coordinate, which is genuinely \(h\)-silent. Thus
\(b_iY_i^2/h_i\) is constant on these \(n\) positions, equal to
\(-1\) by the true protected penultimate. In particular the
actual second reverse donor satisfies \(h=-bY^2\).
The proof does not exclude zero \(b\) or zero \(Y\) in advance;
it uses no quadratic or cubic leading-coefficient guard.
The inputs are paid row-moment identities, not ordinary order
of this six-slot slice.

## Replay

Direct public imports: `ERK12ActiveDistinctMass` and reviewed
`ERK11BudgetFivePhysicalClock`. With pinned dependencies:

    lean -j1 -M2200 -o ERK12RawNewtonLossMoments.olean ERK12RawNewtonLossMoments.lean

Verified in 2.785 seconds on exact Lean 4.36.0 compiler
`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9` and Mathlib
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The unreachable
ring after a successful field-simp is a harmless lint. Both
endpoints use only `propext`, `Classical.choice` and `Quot.sound`.
