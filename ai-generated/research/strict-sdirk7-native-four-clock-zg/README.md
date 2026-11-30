# Native four-live-clock Z/G strict SDIRK7 exclusion

This packet excludes the actual zero-front / terminal-ghost subchart
under ordinary \(\mathrm{HasOrder}\ 7\), lower triangularity, one
nonzero common diagonal, and a cover of at most four literal live
abscissae. The additional physical hypotheses are \(A_{2,1}=0\)
and \(b(5)=0\) in zero-based indexing. No cubic-purity, clock-order,
or sign assumption is needed.

The earlier structural four-label ingress gives the precise
Legendre \(D(z,v)=0\) and the physical ghost cubic
\(j(v)=v^3-4v^2-v+2=0\). The true grade-six crossing with actual
front Z and rear G gives \(Q(z,v)=0\). The degree-six polynomials
\(D,Q\) are coprime over the rank-three monic coefficient ring
\(\mathbb Q[v]/j(v)\): the supplied data checks
\(UD+VQ_{\rm tape}=n\), \(n\ne0\), with
\(Q_{\rm tape}=5040\cdot36\cdot4\,Q\). It does not assume that
any proposed coordinates reduce modulo a prime, nor use the
other crossing polynomial \(P\). No \(z\) or \(D\) leading
coefficient is removed.

From this directory, independently replay with Python 3/SymPy:

`python3 -B four-clock-gz.py .. four-clock-gz.json`.
Use `--emit /tmp/SDIRKSevenFourClockGZData.lean` to reproduce the
literal coefficient data, or `--generate` to recompute the cofactor.
Verification uses exact characteristic-zero polynomial arithmetic.

With strict-sdirk7-native-four-live-clocks-ingress and the earlier
simple ghost source installed, compile SDIRKSevenFourClockGZProgram,
SDIRKSevenFourClockGZData, SDIRKSevenFourClockGZLeaf,
SDIRKSevenFourClockGZSound, SDIRKSevenFourClockGZActualCompiled in order
on pinned Lean 4.36.0 (611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9)
with Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842.

`no_actual_four_live_GZ_of_replay` is standard-only with an exact
Boolean replay input; the optional unconditional scoped
`no_actual_four_live_GZ` uses one isolated arithmetic compiler leaf.
The small portable program/data/leaf builds passed the four stock
releases in stock-receipt.txt. Other front/rear phase combinations
are not concluded by this packet.

