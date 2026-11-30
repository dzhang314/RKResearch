# Native singular strict SDIRK7 exclusion of the two literal rear strides

At width eight over any characteristic-zero field, assume ordinary
\(\mathrm{HasOrder}\ 7\), lower triangularity, nonzero common
diagonal, zero first physical weight and
\(\kappa(u)=1+2u-u^2=0\) for the normalized first front gap.
In actual rear A, neither \(v=1\) nor \(v=2\) can be the true
normalized rear gap. The front may be Z or A; no further
zero-weight mask, no sign, and no nonzero middle scale \(T\) is
assumed. Combining with the separate singular rear Z/G exclusion,
the same conclusions hold without input rear phase or rear weights.

The four input receipts are the direct characteristic-zero identities
of strict-sdirk7-singular-rear-fixed-stride-exact, independently
replayed there. This package interprets them using the monic
integer normal form for \(u^2-2u-1\) and ties the seven scaled abscissae
to original HasOrder through the literal physical cuts. The first
identity forces a quartic root, then an actual duplicate among the
seven scaled clocks; the specific peer is stage 7 at \(v=1\), or
stage 8 at \(v=2\) (the repeated stage itself is stage 5, all one-based).
No division by the common scale is used. The six-node omitted
polynomial has zero cardinal denominator at the repeated site, hence
its degree-six mean is zero by the genuine bush quadrature with
the zero first weight. The second Bézout identity formally contradicts it.

## Source assembly and scope

After strict-sdirk7-native-singular-ghost-zg and
strict-sdirk7-native-singular-square in the published all-live
proof environment, compile in order:

1. SDIRKSevenSingularFixedProgram, SDIRKSevenSingularFixedData,
   SDIRKSevenSingularFixedLeaf (portable exact checked arithmetic).
2. SDIRKSevenFixedNodalMeanTape, SDIRKSevenSingularFixedSound,
   SDIRKSevenSingularFixedActual, SDIRKSevenSingularFixedActualCompiled.

The explicit replay theorem
\(\texttt{no\_actual\_singular\_rear\_fixed\_stride\_of\_replays}\)
and its rear-phase-free consequence
\(\texttt{actual\_singular\_rear\_nonexceptional\_of\_replays}\)
depend on only standard Lean axioms. The optional compiled scoped
obstruction uses exactly four new integer arithmetic leaves. The
compiled rear-phase-free version also invokes three earlier leaves.
No other compiler receipt or hidden regularity assumption is used.

Pinned Lean 4.36.0 (611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9),
Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842. Use direct
`lean -j1 -M2200` per module. Arithmetic portability and
proof dependencies are recorded in the exact receipts. This is not a
claim that the remaining joint degree-30 spectral fibers are natively
closed.

