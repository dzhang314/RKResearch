# Exact seven seed labels, six nonzero contrasts and a truly dead origin

Let an original strict explicit 25-stage tableau have ordinary
order sixteen over a field of characteristic zero or \(103\).
Assume original pure ranks \(f_7=7,f_8=10\) (rooted size minus
one), exactly seven numerical reflected quadratic-seed labels,
and compensated nonorigin blind rank \(h=3\). The actual
quartic fit cannot have six numerical contrast labels.
This note closes the remaining case with a dead original origin
and six all-nonzero numerical forward contrast clocks. It is
not an assertion for \(h=4\), seven contrasts, or a new stage floor.

## 1. The eight actual output pools earn a Jacobi pencil

Write \(c=A\mathbf1,\ y=1-c,\ C=\operatorname{diag}(c)\),
\(d=2A^{\mathsf T}(yb)-y^2b\), and use the
[original lower-middle census](../erk16-width25-full-eighth-lower-middle-census/README.md)
for \(f_5=5,f_6=6\), the true quartic/tertiary pair \((Q,P)\),
and \(V=ybQ(y)-dP(y)\). The
[guarded six-contrast proof](../erk16-width25-seven-seeds-six-contrast-guarded-transfer/README.md)
and the
[repeat and numerical-zero transfer](../erk16-width25-seven-seeds-six-contrast-repeat-zero/README.md)
already close every other \(h=3\) six-contrast possibility
in this chart. Thus there are six distinct nonzero physical
forward contrast clocks and an unassigned, dead zero-seed origin.
Write \(q(X)=Q(1-X)\).

The disjoint original count, including this separate origin,
gives exactly fourteen physical seed rows; all remaining
original rows are the six contrasts, three blind rows and live
terminal. Let \(s\) be the number of numerical seed labels
where \(Q\ne0\). The original clock span \(W=F_7+CF_7\)
has dimension eight and seed-restriction rank \(\min(5,s)\)
by the [seventh-seven structural computation](../erk16-width25-seven-seeds-seventh-seven-blind-outside/README.md).
Its seed kernel lies in \(\mathcal H\), so \(s\ge5\).
Each numerical seed \(d\)-pool is zero by paid Lagrange tests.
At most six labels can receive nonzero off-seed \(yb\) mass,
since the origin is dead and all other such rows are actual
contrasts. At any other nonzero \(yb\) pool label, the true
pointwise identity \(ybQ(y)=dP(y)\) on seed, and the zero
\(d\)-pool, force \(Q=0\) there. At most two such labels
are available since \(|S|=7,\ s\ge5\). At least eight
nonzero \(yb\) pools are required by the paid anchored Gram.
Therefore there are exactly eight: all six contrast labels
and two further, different seed-only labels. This counts
numerical pools without assuming individual positive weights.

In forward orientation let \(Z_6\) be the six contrast hull,
and let \(B_2\) be the monic product of the two extra seed-only
pool labels. The original eight-label hull
\(\Psi=B_2 Z_6\) is monic degree eight. In particular the
ordinary \(yb=(1-c)b\) moments give
\[
                        I_{0,1}((1-X)\Psi X^j)=0
                                      \quad(0\le j\le6).
\]
All degrees are at most fifteen. For the weight \(1-X\)
let \(J_n\) be the monic Jacobi polynomial obtained from
the \(n\)th derivative of \(X^n(1-X)^{n+1}\) after
division by \(1-X\). Its coefficient denominators here
are units at \(103\). Formal integration by parts checks
its moments below degree \(n\); the moment matrix
\(1/((i+j+1)(i+j+2))\) on degrees through six is
nonsingular in characteristic zero and \(103\).
For the latter this follows also by the ordinary Cauchy
matrix on degrees through seven: if a polynomial \(R\)
of degree at most six has these seven zero moments,
then \((1-X)R\) has unweighted zero moments through six.
In the degree-at-most-seven unweighted space it is a
multiple of the degree-seven shifted Legendre polynomial,
whose value at \(1\) is nonzero. Thus \(R=0\).
Consequently \(\Psi\) lies in the span of \(J_8,J_7\).
In particular any two distinct actual contrast clocks
\(u,z\) satisfy the divided-difference equation
\[
         \nu(u,v)=
     \frac{J_7(u)J_8(z)-J_8(u)J_7(z)}{z-u}=0,
                          \qquad z=1-v .
\]
The quotient is polynomial of bidegree at most \((7,7)\).
The two seed-only roots also divide \(q\), though the
following test needs only the hull relation \(\nu=0\).

## 2. The true outer and single inner equations

Use \(u,z\) for the first and last physical contrast
clocks and \(a\) for the second physical contrast.
Every three of these clocks are distinct; \(u\ne0\),
\(z\ne1\). The
[guarded grade-four mask](../erk16-width25-seven-seeds-six-contrast-guarded-transfer/README.md)
compensates the whole blind carrier. Its possible extra
support at the dead physical origin is killed by \(X\).
Thus the genuine forward masks \(X,X^2\) at \(u\) and
\(X(X-u)\) at \(a\) give
\[
          I_{0,u}(Xq)=I_{0,u}(X^2q)=I_{0,a}(X(X-u)q)=0 .
\]
The two genuine unmasked last reverse tests give
\[
                 I_{z,1}((1-X)q)=I_{z,1}((1-X)^2q)=0 .
\]
They use the original
[full grade-eight reverse identity](../erk16-paid-physical-weak-ingress/README.md)
with degree bounds \((4,3)\); the terminal has zero
contrast. The true forward corrections are in \(F_7\)
and vanish at each relevant original live zero-seed
receiver. The multipliers \(Z_6 X^j,\ 0\le j\le4\),
give the five global moments
\[
                         I_{0,1}((1-X)q Z_6 X^j)=0 .
\]
The original multiplier degree is at most ten, and
the scalar degrees at most fifteen. The dead original
origin contributes to none of the contrast moments.

Scale the four outer matrix rows by their respective
nonzero endpoint powers \(u^2,u^3,v^2,v^3\) (divide
by these values). Their quartic-basis signed cofactors
are divisible by \(uv\): at either zero the corresponding
two rows are proportional. Divide this nonzero allowed
factor to obtain \(q^\sharp\). At outer rank four it
spans the actual fit line; at lower rank it vanishes.
Its coefficients have bidegrees at most \((6,6)\),
because each outer determinant uses two polynomial
degrees at most four, with exponent sum at most seven
in each variable before dividing by \(uv\).

Write \(Z_6=(X-u)(X-z)Z_4\), with a true monic quartic
\(Z_4\). On \(q^\sharp\) the global equations use a
\(5\)-by-\(5\) Hankel coefficient matrix, with entries
of bidegree at most \((7,7)\) and determinant
\(\Delta\) of bidegree at most \((35,35)\). Its first
four rows give a signed cofactor quartic \(T_4\) with
coefficient bidegrees at most \((28,28)\). Normalize
the left primitive's endpoint polynomial by the exact
factor \(x^2(x-u)^2\), as verified by the two left tests
and integrand vanishing at the endpoints. The residual
cubic \(L\) has bidegrees at most \((5,6)\), since the
undivided endpoint polynomial has at most \((7,6)\),
and the stripped factor has degree two in \(u\).
The determinant \(G=\operatorname{Res}_x(T_4,L)\)
then has bidegrees at most \((104,108)\).
At an actual solution both \(\Delta,G\) vanish. If
either the outer cofactor or the four-row cofactor
vanishes, the corresponding determinant is zero
automatically. Otherwise the cofactor hull is proportional
to the true \(Z_4\) and has the shared genuine root \(a\)
with \(L\). No rank-loss or endpoint specialization has
been dropped by using nominal Sylvester determinants.

## 3. Direct 103 obstruction and exact degree-preserving transfer

The replay constructs the rational input polynomials and
checks that each reduces coefficientwise to its modular
counterpart. Over \(\mathbb F_{103}\) it takes the two
\(v\)-resultants \(\operatorname{Res}_v(\nu,\Delta)\) and
\(\operatorname{Res}_v(\nu,G)\). Their exact modular degrees
in \(u\) are \(490\) and \(1484\), and their gcd is one.
This excludes every geometric characteristic-\(103\)
solution. A common finite \(v\) gives zero fixed
determinants even at a drop of a leading coefficient.

The rational degrees are bounded by
\(7\cdot35+35\cdot7=490\) and \(7\cdot108+104\cdot7=1484\)
by the bidegree bounds. They are therefore attained on
reduction, and the actual rational resultants in
\(\mathbf Z_{(103)}[u]\) have unit leading coefficients.
If they had a nonconstant common factor over
\(\mathbb Q\), Gauss's lemma and these leading units
would preserve its degree on reduction, contradicting
the modular gcd. Thus the rational polynomials are
coprime, giving the characteristic-zero result without
reducing the original stage coordinates or assuming any
of their normalized parameters integral. This completes
the entire stated \(h=3\) six-label case.

Run with Python and python-flint:

    python3 replay.py
