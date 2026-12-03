# A fixed beta grid with one shared clock: the cubic left/right scalar exit

Let \(B\) be the monic degree-seven Jacobi polynomial for weight
\(X(1-X)\) on \([0,1]\). Work over a field of characteristic
zero or \(103\); all integrals below are formal primitives.
Let \(u,z,b\) be three distinct roots of \(B\), and let
\(m\) be either \(0\) or a fourth distinct root of \(B\).
There are no \(\chi,\eta\) and nonzero polynomial
\(q_0=(X-m)L\), \(\deg L\le2\), with
\[
\begin{split}
 I_{z,1}((1-X)(\chi-X)q_0)&=0,\\
 I_{z,1}((1-X)^2(\chi-X)q_0)&=0,\\
 I_{b,1}((1-X)(z-X)(\chi-X)q_0)&=0
\end{split}                                                     \tag{1}
\]
and the following stopped left conditions. With
\(D_j=I_{0,u}(X^jq_0)\), if \(m\ne0\) require
\(D_2=\eta D_1,\ D_3=\eta D_2\).
If \(m=0\), also require \(D_1=\eta D_0\).
This is a scalar theorem and does not assume an ordering of
the numerical marks. In particular it does not, by itself,
give any unconditional stage bound.

## 1. One-variable polynomial conditions

The three rows in (1) give a \(3\)-by-\(3\) matrix
\(T(\chi)\) on the actual basis
\((X-m),X(X-m),X^2(X-m)\).
Its entries are affine polynomials in \(\chi\), by construction
before specializing, and its determinant \(\Delta\) vanishes.
For each of the three row pairs form its cross product
\(c(\chi)\). At an actual specialization where this vector is
nonzero the corresponding two rows are independent, so \(c\)
is proportional to the coefficient vector of the actual \(q_0\).
At a pair where it is zero, any homogeneous left test on it
vanishes automatically. This applies also at lower overall
right rank; the method never assumes that a coefficient pivot
survives specialization.

For \(m\ne0\) the necessary left quadratic is
\(D_1D_3-D_2^2\). For \(m=0\) include also
\(D_0D_2-D_1^2\) and \(D_0D_3-D_1D_2\).
The replay evaluates these quadratics on each of the three
cofactor vectors. Thus a true \(\chi\) must be a common finite
root of \(\Delta\) and the corresponding three or nine
polynomials. The auxiliaries are necessary even when all
cofactor vectors vanish. The blind parameter \(\eta\) has
been eliminated before specialization and is never required
to be integral.

## 2. Exact finite checks and degree-preserving characteristic-zero transfer

The replay uses the rational Rodrigues construction of \(B\)
and checks coefficientwise agreement with its reductions,
and that the seven roots remain distinct and avoid the
endpoints at both primes. It enumerates **all** 840 ordered
choices of \(u,z,b,m\) with \(m\) a fourth internal root,
and all 210 ordered triples with \(m=0\). The order here
labels the physical marks; no restriction on numerical
order is used. Over \(\mathbb F_{103^4}\) every univariate
gcd is one, in both cases. This verifies the assertion in
characteristic \(103\) over every extension, without
dropping any roots of \(\chi\) by additional guards.
The determinant keeps cubic degree for all nonzero-\(m\)
choices, but drops degree at five of the zero-\(m\) triples
at \(103\).

For characteristic zero choose the places separately.
For \(m\ne0\), at \(103\) both the unit gcd and the
nonzero cubic leading coefficient hold on the entire
geometric list. For \(m=0\), repeat the 210 triples at
\(1033\), where the grid splits in the prime field.
All gcds are one and every determinant has full cubic
degree at that prime. The two primes are not interchanged.

Indeed the fixed marked grid nodes are algebraic, and the
monic Jacobi coefficients are integral at both checked primes.
At a place over the selected prime the reductions of all
marked roots remain distinct by the squarefree grid
certificate. The actual \(\Delta\) has integral coefficients
and unit leading coefficient, as certified at the reduced
tuple. It is nonzero in characteristic zero. A root \(\chi\)
is therefore algebraic and integral at that place (a negative
valuation would make the top term strictly dominate).
All the purely polynomial necessary equations in Section 1
would survive in the residue field, contradicting the unit
gcd there. This uses no reduction of a whole tableau, no
integrality assumption on \(\eta\), and no survival assumption
on a particular quartic coefficient.

For the original fixed grid and its arithmetic basis, see
[the exact fixed-grid proof](../erk16-width25-seven-seeds-eighth-trace-grid/README.md).
This tape verifies different cubic/right rows and their
one-variable elimination. Replay with Python/python-flint:

    python3 replay.py
