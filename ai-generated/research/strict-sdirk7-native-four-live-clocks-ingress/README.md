# Native four-live-clock Legendre ingress for strict SDIRK7

This packet formalizes the geometric, original-\(\mathrm{HasOrder}\ 7\)
half of strict-sdirk7-eight-real-four-clocks. It does not yet re-prove
the exact finite-algebra obstruction for the resulting four-label chart.
No reversed order, signs, a differentiated output moment, or distinctness
of the literal physical rows is assumed.

For a cover \(T\) of the nonzero-weight abscissae with \(|T|\le4\),
the actual monic nodal polynomial \(p=\prod_{t\in T}(X-t)\)
has three paid moment equations: pair with \(1,X,X^2\), total
degree at most six. Their three coefficient relations (ordered from
constant coefficient through quadratic) use multipliers
\((9,-36,30)\), \((-36,192,-180)\), \((30,-180,180)\).
Thus \(p\) lies in the span of the two shifted Legendre columns.
The coefficient pair is not both zero by monicity. The native
theorem transports this equality to the true normalized clock
vector \(x_i=z\,c_i\) for every nonzero-weight physical row.

The original terminal chronology pays the last two live weights and
distinct labels, giving the univariate cubic \(D(z,v)=0\). Its
leading coefficient is explicitly \(70(z-2)(z^2-10z+10)\);
the proof does not cancel it. When weight \(b(5)\) is live, the
literal reflected third label separately earns the divided
difference \(D_2(z,v,w)=0\) with \(w=2-v\) or \(2v\) according
to the actual rear phase. Only the actual spacing factors are
canceled. When \(b(5)=0\), it is **not** a root of the nodal
polynomial by assumption; use the actual terminal-ghost cubic
\(j(v)=0\) and only the last two physical live roots.

Build SDIRKSevenFourLiveLegendre then SDIRKSevenFourClockRearCuts
after strict-sdirk7-native-singular-square and
strict-sdirk7-native-singular-ghost-zg. Pinned Lean 4.36.0
611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Mathlib
fc4f59e577feb1a4956671bc04ac18aaaf8cd842. One direct `lean -j1 -M2200`
per module. Both main structural theorems are standard-only.
There is no compiler leaf in this packet.

