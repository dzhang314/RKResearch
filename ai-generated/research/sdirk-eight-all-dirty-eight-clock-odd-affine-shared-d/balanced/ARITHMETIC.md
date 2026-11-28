# Shared doubled endpoints, two balanced true arithmetic heads

Consider the [shared doubled endpoint](../README.md) setup over a characteristic-zero field. Both three-row end prefixes contain the common D and two S, and are genuine arithmetic. This packet excludes the chart for either possible degree of \(M\), including equal/local opposite gaps when their genuine labels permit them. It does not impose a fourth-row placement and does not divide by any individual or grouped D mass.

As before, the shared endpoint forces \(m=1\) and the two D clocks are \(0,d\) with \(d\ne0\). In the original clocks the four actual S at the two ends are \(u,2u,-v,-2v\); all four are distinct from each other and both D. Use \(g,g'\) for the front values and \(k,k'\) for the mirror-normalized rear values provided by the genuine arithmetic law. Let \(a=d^2-3/5\), \(b=3d^2/5-3/7\). Then
\[
       N(t)=-\frac{(t+d)(a t^2-b)}{L_4(d)},\qquad
       \sigma=a/L_4(d),\qquad J=B\lambda=-4L_4(0).
\]
There is no restriction on repeated roots of the projection. Each actual S avoids the zeros of \(N,M\).

## A genuine reconstruction with no scale-rank assumption

The two rear graph readings determine \(\bar M=\lambda M\) by exact linear interpolation at \(-v,-2v\), with values \(N(-v)/k,N(-2v)/k'\). This remains valid when the slope is zero. The first front S determines \(\lambda=g\bar M(u)/N(u)\), and the other front S gives the necessary graph equation \(g'\bar M(2u)-\lambda N(2u)=0\). The front values
\[
 \bar A(0)=-J(1+\lambda)/2,\qquad
 \bar A(u)=\lambda L_4(u)/g-Jg,\qquad
 \bar A(2u)=\lambda L_4(2u)/g'-Jg'
\]
fix the quadratic \(\bar A=\lambda A_2\). Impose both true rear U readings \(\bar A(t)=L_4(t)/g_t^*-J\lambda g_t^*\) and the [scaled coefficient trace](../mixed/README.md). These are four necessary scalar equations. The exact code checks that all denominator factors are protected. It strips only true nonzero arithmetic, graph, literal-clock and scale factors, including \(\lambda\ne1\) from the distinct copies at the common endpoint. It does **not** use \(u-v\) or a nonzero graph coefficient as a denominator.

In the order (graph, first rear U, second rear U, trace), the polynomial degrees in \((d,u,v)\) are \((6,5,5),(3,8,5),(3,8,8),(7,9,5)\). Take all relevant nominal \(v\) resultants; each is necessary even with degree loss at the actual point. The graph/first rear U resultant factors into two pure \(d\) factors of degrees 3 and 6 and two genuinely bivariate factors of degrees \((3,7),(21,31)\). **The two pure factors are retained as independent branches.** On either bivariate branch, the pure factors are known nonzero, so the other projections may discard their powers. The three further projections in \(u\) against first rear U/trace, graph/trace, and the pair of rear U tests give:

| Bivariate branch | Exact nominal degrees in \(d\) | Guarded common factor degrees and powers |
|---:|---:|---|
| \((3,7)\) | 332, 407, 401 | 2, 3, 6 with powers 1, 1, 1 |
| \((21,31)\) | 1802, 2111, 2274 | The same 2, 3, 6 factors with powers 3, 5, 5 |

The larger exact resultants use the [deterministic bounded CRT recipe](../../sdirk-eight-all-dirty-seven-quadratic-last-rear-disjoint-final/README.md#deterministic-exact-reconstruction-not-a-modular-search). The multipoint implementation just recovers the nominal modular Sylvester determinant at enough degree-preserving points; ordinary modular FLINT is an exact fallback. The a priori CRT bounds, distinct checked primes and exact sign/content handling establish the rational results without a cutoff based on a guessed factorization.

## Every exact coefficient field is exhausted

The following table includes the two pure \(d\) factors and all three irreducible factors from the bivariate branches. Use all five exact projected \(u\) equations at each factor.

| Exact irreducible \(d\) polynomial | Simple good place \((p,d,u)\) | Complete test |
|---|---|---|
| \(d^3-6d^2+3d+4\) | \((13,8,6)\) | Unique common residue \(u\); all four literal \(v\) equations keep degrees 5,5,8,5 and have unit gcd |
| \(40817d^6-81585d^4+53109d^2-11313\) | \((13,3,6)\) | Same full nominal \(v\) degrees and unit gcd |
| \(7d^2-5\) | \((13,6,0)\) | Exact common \(u\) factor divides \(u^2\) and has degree 2, matching the residue bound |
| \(d^3+4d^2-d-2\) | \((17,11,6)\) | An exact line supported on \(D_0(u)=0\) divides all projected rows and attains the degree-one residue bound |
| \(343d^6-1911d^4+2331d^2-783\) | \((41,4,22)\) | The exact common line is also supported on \(D_0(u)=0\) |

In each place the chosen \(d\) root is simple and some exact \(u\) equation has full leading degree with integral coefficients. Thus any putative \(u\) at that place is integral and its monic exact common polynomial reduces without degree loss and divides the residue gcd. The same argument applies to \(v\) in the first two rows. The last three rows do not discard a guard merely because it vanished modulo a prime: the forbidden powers or lines are computed in the **exact** \(\mathbb Q[d]/f\) fields, and the stable modular cap says that they exhaust the actual exact common polynomial. This accounts for every root in every extension of the original characteristic-zero field. It assumes neither real roots nor an ordered coefficient field.

Run **`python check_arithmetic_arithmetic.py --backend /path/to/flint_multipoint.so`** (SymPy 1.14 and Python-FLINT 0.8). With the optional acceleration the exact integer projections require 125, 124 and 165 checked primes, respectively. The [shared scalar Lean companion](../../../lean/RKCert/Research/SDIRKEightSharedDScalar.lean) passed stock 4.36.0 with standard axioms; the finite census above is an exact source proof. No new unrestricted stage-floor claim is made.

Together with [both-count-two](../README.md), [mixed](../mixed/README.md), and [balanced stars](STARS.md), this excludes **all** shared doubled physical endpoints at all-dirty exactly eight clocks with \(F\ne0\).
