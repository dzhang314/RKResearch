# Prescribed square-zero common diagonal: exact minima through order eight

Let \(R\) be any nonzero commutative unital ring and fix
\(\gamma\ne0\) with \(\gamma^2=0\). For \(p\le8\), assuming
\(p!\in R^\times\), the exact minimum number of stages of an
RK tableau of order at least \(p\) with lower triangular \(A\)
and every diagonal entry equal to \(\gamma\) is

| Order | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Minimum | 1 | 2 | 3 | 4 | 6 | 7 | 9 | 11 |

Each witness also has exact order \(p\) after every allowed base
change. The assumption on \(p!\) is necessary by the tall-tree
condition. This strengthens the earlier rational-algebra statement
to all factorial-admissible rings. The result is a written proof
with exact arithmetic replay, not yet a Lean certificate for the
lifted tableaux. It concerns a prescribed **nonunit** diagonal
only, not strict SDIRK over a field or a unit-diagonal bound.
It does not contradict the [full-series conversion](../moenius-nonreduced-sdirk/README.md)
or its [sharpness](../canonical-rk-realization/INTEGRAL-DOMAIN-BOUNDARY.md):
only the order conditions through a fixed \(p\) are preserved.

## Proof

**Lower bound.** Reduction modulo a maximal ideal kills
\(\gamma\), preserving the order conditions and number of stages.
The [known ERK ring lower bounds](../../CURRENT.md#exact-explicit-minima-over-nonzero-commutative-rings)
through eight apply to the residue field, also in positive
characteristic when \(p!\) is a unit.

**Upper bound.** Let \((A,\mathbf b)\) be a rational ERK tableau
whose coefficients are in \(\mathbb Z[1/p!]\). For a lower
triangular matrix \(D\) with diagonal 1 and vector \(\mathbf e\),
define
\[
 A'\coloneqq A+\gamma D,\qquad
 \mathbf b'\coloneqq \mathbf b+\gamma\mathbf e.
\]
Every rooted-tree elementary weight is a polynomial in the
tableau coefficients. Because \(\gamma^2=0\), the coefficient
of \(\gamma\) in this substitution is exactly its directional
derivative in \((D,\mathbf e)\). Thus the required order
conditions reduce to a linear system over \(\mathbb Z[1/p!]\)
in the strict entries of \(D\) and the output correction.

The existing factorial-admissible explicit seeds at orders five
through eight have rational solutions of the derivative system.
The additional primes in some of these rational solutions can
be removed by local elimination. For any prime \(q>p\) dividing
the denominator, solve with pivots of smallest \(q\)-adic valuation
in each remaining coefficient block; the recorded solutions have
denominators prime to \(q\). Combine the solutions as follows.
If \(\mathbf x,\mathbf y\) are solutions whose unpaid denominator
LCMs are \(d,e\), put \(g=\gcd(d,e)\), and choose integers
\(u,v\) with \(ud+ve=g\). Then
\[
 \frac{ud\mathbf x+ve\mathbf y}{g}
\]
is another solution with unpaid denominator LCM dividing \(g\).
This removes the chosen prime without introducing any new unpaid
prime. All four larger tableaux are resolved by finite exact
elimination and verified by the independent integer checker.

| Order | Rational derivative rank | Order conditions | Common paid denominator \(H\) |
|---:|---:|---:|---:|
| 5 | 15 | 17 | 145800 |
| 6 | 24 | 37 | 691200 |
| 7 | 38 | 85 | 192116111040000 |
| 8 | 57 | 200 | 1613103206400 |

The source seeds are [order five](../erk-five-ring-witness/README.md),
[order six](../../lean/RKCert/ReviewedNative/ERK6FactorialSeven.lean),
[order seven](../../lean/RKCert/ReviewedNative/ERK7FactorialNine.lean),
and [order eight](../../lean/RKCert/ReviewedNative/ERK8FactorialEleven.lean).

**Exact order after base change.** The independent verifier
also checks that the greatest common divisor of the cleared
base residual numerators at grade \(p+1\), all with denominator
\(H^{p+1}\), has only paid prime factors. Their ideal over
\(\mathbb Z[1/p!]\) is therefore the unit ideal. In any maximal
residue field of \(R\), the correction vanishes, so these
residuals cannot all vanish. Thus every lifted tableau has exact
order \(p\), even in allowed positive characteristics. This
step is necessary: at orders seven and eight the next tall-tree
residual alone has an unpaid numerator factor.

For a small example at order four, use the classical 3/8 method
and
\[
 D=\begin{pmatrix}
 1&0&0&0\\
 -2&1&0&0\\
 0&0&1&0\\
 4&0&-6&1
 \end{pmatrix},\qquad \mathbf e=\mathbf 0.
\]
All eight order conditions hold over the square-zero algebra.
The order-five bush cleared residual has constant part \(1/54\),
which is a unit whenever \(4!\) is a unit.

## Reproduction

Run `node solve-paid.cjs` to generate the corrections for the
four larger seeds, including the local elimination and Bézout
steps. Run `node verify-paid.cjs` for the independent scaled
integer verification of all eight embedded witnesses. This
checks both coefficients in \(\mathbb Z[\gamma]/(\gamma^2)\)
and the next-grade residual gcd, with one common paid
denominator per tableau. It enumerates the rooted trees
independently through order nine; no dependencies are required.

The earlier rational-only witnesses, including alternative
classical methods through order six, are retained in
`solve.cjs` and `replay.cjs`. They are independently
verified but not all their denominators are paid; they are not
needed for the stronger theorem.
