# A cubic-quotient obstruction at the original active origin

**Scalar statement.** Let \(K\) be a field of characteristic zero, let
\(x\in K\) be nonzero, and let \(P,D\in K[Z]\) have degree three. Suppose that
\[
 \int_0^x Z P(Z)\,dZ=\int_0^x Z^2P(Z)\,dZ=0,\qquad
 \int_0^1 Z^{k+1}P(Z)D(Z)\,dZ=0 \quad(0\le k\le4).
 \tag{1}
\]
Then neither \(P(x)\) nor \(D(x)\) is zero. Here integrals are evaluations
of formal polynomial primitives, so the statement needs no ordering of
\(K\). In the application \(D\) is the nodal polynomial of the three
actual dormant abscissae.

The proof uses the first two moments to put \(P\) in a one-parameter family.
Each possible root reduces the remaining moments to a homogeneous linear
system with a nonzero coefficient vector. We show that each system has
full column rank by exhibiting two minors with no common zero.

## Normalize the forward moments

Dividing by their nonzero leading coefficients makes \(P,D\) monic
without changing any hypothesis. The pinned cubic-shape theorem applied
to the two moments at \(x\) gives
\[
 P(Z)=Z^3+(u-12x/7)Z^2+(6x^2/7-6xu/5)Z-4x^3/35+3x^2u/10
 \tag{2}
\]
for some \(u\in K\). In particular \(P(x)=x^2(7u+2x)/70\).

## A root of \(P\) at \(x\)

If \(P(x)=0\), then \(u=-2x/7\). Define
\[
 M_{kj}(x)\coloneqq 138600\int_0^1 Z^{k+1+j}P(Z)\,dZ,
 \qquad 0\le k\le4,\quad 0\le j\le3 .
 \tag{3}
\]
By (1), the coefficient vector of \(D\) lies in the kernel of \(M(x)\);
its last coordinate is \(1\). The determinants of the four-row
submatrices with row sets \((0,1,2,3)\) and \((0,1,2,4)\) both vanish.
Exact coefficient arithmetic gives two degree-twelve polynomials in
\(x\) for these determinants and an integer Bézout identity between them
with nonzero constant. Its evaluation at \(x\) contradicts their common
vanishing.

## A root of \(D\) at \(x\)

If \(D(x)=0\), factor \(D(Z)=(Z-x)E(Z)\), with \(E\) monic quadratic.
Define
\[
 N_{kj}(x,u)\coloneqq 1940400\int_0^1
       Z^{k+1+j}P(Z)(Z-x)\,dZ,\qquad
 0\le k\le4,\quad 0\le j\le2 .
 \tag{4}
\]
Now the coefficient vector of \(E\) lies in the kernel of \(N(x,u)\).
Take the five minors \(G_i(x,u)\) with row sets
\((0,1,2),(0,1,3),(0,1,4),(0,2,3),(0,2,4)\), respectively. All vanish at
the actual \((x,u)\), and each is of degree at most three in \(u\).
Define their coefficient matrix by
\[
 B_{ij}(x)\coloneqq [u^j]G_i(x,u),
 \qquad 0\le i\le4,\quad 0\le j\le3 .
 \tag{5}
\]
The nonzero vector \((1,u,u^2,u^3)^{\mathsf T}\) lies in the kernel of
\(B(x)\). The same two four-row index sets used in (3) yield determinants
of the form \(x^2Q_0(x)\) and \(x^2Q_1(x)\), with \(Q_0,Q_1\) of degree
31. Since \(x\ne0\), both \(Q_i(x)\) vanish. A second exact integer
Bézout identity gives the contradiction.

The replay checks the full determinant identities, including their
powers of \(x\), and the two expanded integer Bézout equalities. Hence
no inference depends on a leading coefficient remaining nonzero under
specialization. The only parameter-dependent cancellations are
multiplication by the inverses of the nonzero leading coefficients of
\(P,D\) and the use of \(x^2\ne0\). In particular, there is no assumption
about the other dormant abscissae or whether one equals \(1\). Run

    python3 check.py

to reproduce the included JSON exactly with SymPy over the integers and
rationals.

## Scope of the actual tableau consequence

The pinned actual active-origin ports apply to a strict width-eighteen
order-twelve tableau of pure rank six in grade six, with nonzero
noneigen first reverse residual, noninvariant second reverse space, and
a cyclic actual head of length two. When the first reverse residual at
the original origin is nonzero, the ports construct \(x\ne0\), the
quotient \(P\) of the head trace by \(X\), and the three actual dormant
abscissae. They give (1) and the alternative \(P(x)=0\) or \(x\) is one
of those abscissae. Degree three of the quotient is the sole additional
hypothesis of this exclusion. No further raw-mask assumption is used.
Degree two is a separate real gate. This packet is a written proof with
an exact arithmetic replay, not its Lean implementation or a new
numerical stage bound.
