# A unit moment from exact original pointwise residual matching

For a finite stage index type and an ordinary order-\(p\) Runge–Kutta tableau, suppose two scalar polynomials \(P,H\) satisfy \(b_i P(c_i)=g_i H(c_i)\) at every original physical coordinate. Here \(g\) is the actual first reflected stage row, equivalent to firstSeed on a Fin-indexed tableau. If \(\deg P+1\le p\) and \(\deg H+2\le p\), then the exact ordinary unit moment of \(P\) vanishes. The proof sums the pointwise matches: the left is ordinary quadrature and the right annihilates the true affordable rooted polynomial.

The exact declaration assumes a characteristic-zero field; no positivity, distinct clocks, or strict chronology is needed. The source compiles despite a linter noting the extra characteristic-zero type class is unused.

Exact Lean 4.36.0 source/fresh passed (1.692s/1.168s), with standard axioms only. The receipt is the successful exact prefix of the run.
