# Cubic fit excluded at nine pools and a true rank-four origin

Under the
[original first-leak chart](../erk16-width25-seven-seeds-rank-four-first-leak-required/README.md)
for strictly explicit width 25 and ordinary order sixteen,
with \(f_7=7,f_8=10\), seven reflected seed labels, blind
rank four, six true contrasts, nine nonzero signed
\(yb\)-pools and a true contrast origin, the actual
reflected fit \(Q\) cannot have degree three over
characteristic zero or \(103\). As the three seed-only
pools are distinct roots of \(Q\), every survivor in
these domains has \(\deg Q=4\). No forward leakage
value is used in this exclusion.

## 1. Exact physical moment matrix

The five other true contrast labels are distinct from
the reflected endpoints \(0,1\). Their monic hull
\(Z_5\), together with the three seed-only labels,
forms the monic degree-eight beta hull after the
actual origin \(1\) has been removed. If \(\deg Q=3\),
then \(Q\) is proportional to the monic hull of
those three missing labels. The original \(yb\)
moments therefore give
\[
               I_{0,1}\bigl(Y(1-Y)QZ_5Y^j\bigr)=0,
                              \qquad 0\le j\le5.
\]
The highest integrand degree is fifteen, so the
highest denominator is still paid.

Let \(a,b\) be the actual last and prior reflected
contrast clocks in strict chronological order.
The
[full \(E_8\) reverse port](../erk16-paid-physical-weak-ingress/README.md)
pays the two unmasked primitive equations at \(a\)
and the \(Y-a\) masked equation at \(b\).
Both clocks are distinct and outside \(\{0,1\}\),
so \(r=b/a\ne0,1\).
Use the
[normalized actual reverse rows](../erk16-width25-seven-seeds-rank-four-five-dead-origin-103/README.md),
where the first two rows put \(Q\) on the span of
\[
       S_2=Y^2-\frac65aY+\frac3{10}a^2,\qquad
       S_3=Y^3-\frac65a^2Y+\frac25a^3
\]
in degree at most three. The third normalized
row on this basis is \((aT_2,a^2 T_3)\), with
\(T_2=r/5-3/20\), \(T_3=r^2/6+2r/15-1/5\).
These two polynomials have no common root;
indeed \(T_3(3/4)=-1/160\).
The prescribed degree three thus makes \(T_2\ne0\)
and the actual fit proportional to
\[
                             aT_3S_2-T_2S_3 .
\]
Use this scalar representative of \(Q\).

Put \(Z_3=Z_5/((Y-a)(Y-b))\).
For \(j=0,\ldots,8\) write
\[
        M_j=I_{0,1}\bigl(Y(1-Y)Q(Y)(Y-a)(Y-b)Y^j\bigr).
\]
They are exact rational coefficient forms in \(a,r\).
The six Hankel rows \((M_j,M_{j+1},M_{j+2},M_{j+3})\)
for \(0\le j\le5\) annihilate the nonzero
coefficient vector of \(Z_3\). In particular
the four subdeterminants on row sets \(0123\),
\(0124\), \(0125\), and \(0134\) vanish.
The last, different row set is essential;
keeping just the common first three rows
would leave a spurious projected factor.

## 2. Exact projections

The four bivariate minors have bidegree \((20,12)\)
in \((a,r)\). Take the fixed \(r\)-Sylvester
determinants of minor \(0123\) against the other
three; since all four vanish at the actual finite
\(r\), so do these determinants, even if a specialized
input loses degree. The replay constructs the exact
integer polynomials after clearing denominators
and primitive contents (both units at \(103\)).
It interpolates the three fixed determinants on the
full coefficient degree bound \(20\cdot12+20\cdot12=480\),
with two additional check points. Their exact degrees
are each \(400\), and the primitive common gcd over
\(\mathbb Q[a]\) is exactly \(a^{80}\).
Recomputing the determinants directly over
\(\mathbb F_{103}\) gives the same degrees and monic gcd.
This excludes every actual \(a\ne0\) in either domain.
In particular there is no inference from reduction
of an actual tableau, nor from a determinant made
zero only after reduction.

Run the standalone exact rational and modular replay
with Python and python-flint:

    python3 replay.py
