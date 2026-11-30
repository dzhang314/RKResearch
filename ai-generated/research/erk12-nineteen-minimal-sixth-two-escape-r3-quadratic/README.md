# The three-head two-escape ERK12 quadratic and three-live cubic exits

**Result.** In real strict width nineteen, ordinary rooted order
twelve with \(f_5=5,f_6=6\), let \(r=3\) and suppose the
actual \(\ell=bA-b(I-C)\ne0\) has at least seven active
labels and \(\dim(W+WC)=8\) for \(W=\operatorname{Ann}(E_6)\).
Then no quadratic whole-head fit is possible, and a cubic
whole-head fit cannot have exactly three quiet living labels.
This holds for **both** actual grade-three entrances and for
either true fifth-adjoint rank.
Together with the
[zero and lower-degree exits](../erk12-nineteen-minimal-sixth-two-escape-low-degree/README.md),
only cubic fits with four or five quiet living labels remain
in this \(r=3\) two-escape case.
The real interval remains **19–21**.

Use grade equal to rooted size minus one and the original
clock \(C\). The
[two-escape structure](../erk12-nineteen-minimal-sixth-two-escape-structure/README.md)
supplies a genuine head \(h,Ch\in F_4\) in either actual
grade-three entrance, the exact active fit \(h=G(c)\)
of degree at most three, twelve individually distinct
active sites and five effective quiet labels. A quiet
site has \(\ell_i=0\); it is living when \(b_i\ne0\).
There is at most one quiet living site per clock, with
\(h_i=0,\ G(c_i)\ne0\), and the ordinary quiet quadrature
of \(G\,dX\) is exact through degree eight.
No grade for the accessory is assumed.

## 1. One universally paid upper primitive

The original \(b\odot h,\ b\odot Ch\) both annihilate
actual \(E_7\) by \(4+7=11\). Since
\(\operatorname{Ann}(E_7)=\ell P_3\), their actual
consecutive clock comparison on twelve labels gives
\(b\odot h=\ell B(c)\) with \(B\in P_2\):
the marked representative \(XB\) has degree at most
three by polynomial identity, not by a rank promotion.
Set \(q=b\odot (G(c)-h)=bG(C)-\ell B(c)\).
Its support is exactly the original quiet living
sites, by the active fit and the actual \(h_i=0\)
where quiet and living.

As \(\deg G\le3\), expand in \(Y=I-C\) and use the
original primitive residuals to get
\[
        bG(C)A-b(\mathscr J^-G)(C)\in L_4,
        \qquad \mathscr J^-G(t)=\int_t^1 G(X)\,dX.
\]
The actual correction \(\ell B(c)\in L_3\) also
advances into \(L_4\). Thus
\(qA-b(\mathscr J^-G)(C)\in L_4=\ell P_3\).
At the physical last quiet living row \(i\),
\(qA\) has zero read by strictness, and its
residual is zero because \(\ell_i=0\).
Since \(b_i\ne0\), its clock \(y\) satisfies
\[
                               \int_y^1 G=0 .
\]
This is a true grade-four identity even with a
full \(L_5\). No second upper mark is claimed.

## 2. The full degree-two split

The positive quiet hull forces \(2a+2>8\),
where \(a\) is the number of quiet living clocks.
Thus \(a=4\) or \(5\).
For their monic hull \(S_a\), the true moments
give \(\int_0^1 G S_a P_{8-a}=0\).
Use \(\mathscr L_j\) for the shifted Legendre
polynomial and \(J_j\) for the shifted Jacobi
polynomial orthogonal under \(X\,dX\), with
standard value 1 at \(X=1\).

### Four quiet living labels

If \(G(0)=0\), then \(G S_4/X\) is fixed \(J_5\)
up to scale, by the actual \(P_4\) moments.
In particular \(G\) up to monic scale is \(X(X-u)\),
where \(u\) is one root of \(J_5\), and the last
quiet living clock \(y\) is a different root.
If \(G(0)\ne0\) and the origin is living, then \(S_4\)
has factor \(X\), and again \(G S_4/X\) is fixed \(J_5\).
In this branch \(G=(X-u)(X-v)\) up to scale, with
\(u,v\) two distinct \(J_5\) roots different from
\(y\), because \(G\) is nonzero at the living labels
and the fixed Jacobi polynomial is simple.
The single paid upper primitive contradicts
these fixed factors: the full split prime 2267
has roots \(412,790,1234,1300,1419\).
The twenty ordered tests for \(X(X-u)\) have
product \(2033\bmod2267\); the thirty ordered
omitted-root / unordered-factor tests for
\((X-u)(X-v)\) have product \(748\bmod2267\).
They use the oriented integral from \(y\) to 1,
including its exact denominators 2 and 3.

It remains \(G(0)\ne0\) with raw physical origin.
Then that origin is quiet effective from \(h_1=0\)
and the genuine fit. Its zero-clock quiet fibre
cannot have some other living peer: \(U_0\)
would be the full plane of its other quiet raw
coordinates, including the literal \(e_1\),
impossible for true pure \(U\).
Thus \(0\) is the sole raw-only effective quiet
clock. The
[actual quiet correction](../erk12-nineteen-minimal-sixth-two-escape-low-degree/README.md#1-the-genuine-quiet-correction-and-the-first-strict-primitive)
with \(M=X\) makes the first two inputs supported
only on the nonzero quiet living rows. The \(U\)
corrections are true through five; the head
uses \(Ch\in F_4,C^2h\in F_5\).
Their strict first read at clock \(x\ne0\)
gives the two genuine lower equations
\(\int_0^x XG=\int_0^x X^2G=0\).
Monically normalize \(G\). The two linear
coefficient equations after \(X=xZ\) uniquely force
\[
                   G=G_x:=X^2-\tfrac65xX+\tfrac3{10}x^2
\]
for any real nonzero \(x\), irrespective of sign.

The true \(G S_4\) is a degree-six member of the
ordinary \(\mathscr L_5,\mathscr L_6\) pencil.
The living node \(x\) is a root omitted by \(G\),
so \(\mathscr L_5(x)\ne0\) by adjacent coprimality.
Consequently \(G_x\) must divide
\[
 \frac{\mathscr L_5(x)\mathscr L_6(X)-
                   \mathscr L_6(x)\mathscr L_5(X)}{X-x}.
\]
The remainder coefficients are exact polynomials of
degrees nine and ten after clearing their constant
contents. Both degrees survive mod 13, with leads
8 and 4, and their resultant is \(11\bmod13\).
This exact coprimeness excludes the case.
No upper condition was needed for this branch.

### Five quiet living labels

There is no raw-only effective quiet label.
If \(G(0)=0\), take the actual quiet correction
with \(M=1\) and its first mark: both true inputs
are through grade five. They give two anchored
primitives of \(G/X\), of degree at most one,
and the positive rescaled square excludes this case.
If \(G(0)\ne0\), physical origin is quiet effective
and must itself be living, by the same \(e_1\)
anchor argument. Choose \(M=X\).
The same two true lower tests at the first actual
nonzero-read, nonzero-clock quiet row \(x\)
force \(G_x\) as above.
Now \(P=G_x S_5/X\) is a degree-six member of
\(\langle J_4,J_5,J_6\rangle\) by the genuine \(P_3\)
tests of \(S_5\), with weight \(X\,dX\).
Both \(x\) and the last quiet living \(y\) are roots
of \(P\) omitted by \(G_x\), and \(x\ne y\) by
actual chronology and the four nonzero living
clocks. This pencil is a consequence of the
ordinary quadrature, not an assignment of a
rooted model to a quiet literal axis.

Take the exact three-row matrix in the coefficients
of \(J_4,J_5,J_6\): row 0 evaluates at \(X=x\),
rows 1 and 2 take the \(X\) and constant
coefficients of the remainder mod monic \(G_x\).
An admissible degree-six polynomial in the pencil
is in its nonzero kernel. Its determinant is,
up to nonzero rational scale, \(x^2 D_{12}(x)\),
with \(D_{12}\) primitive of degree twelve.
As \(x\ne0\), the actual \(D_{12}(x)=0\).
The third coordinate of the cross product of rows
0 and 1, after removing only constant content, is
a degree-eight polynomial \(M_8(x)\).
Both \(D_{12},M_8\) preserve degree mod 19
(leads 10,4), and their resultant has residue 7.
Thus those rows are independent for every actual
root \(x\); their cross product defines the actual
pencil polynomial up to nonzero scalar, with
nonzero \(J_6\) coefficient.

Form that cross-product polynomial identically in
\(x,X\), divide first by \(X-x\) (exact),
then take its quotient by monic \(G_x\).
Its latter remainder is zero at every actual
\(D_{12}\)-root. The resulting cubic \(Q_x\)
therefore has \(Q_x(y)=0\).
The paid upper law is also
\(\mathscr J^-G_x(y)=0\).
Take the resultant of this actual cubic quotient
and the **whole** upper primitive in \(X\), without
dividing its factor \(X-1\). Thus this handles
\(y=1\) explicitly as part of the same test.
Its primitive polynomial \(R_{33}(x)\) has exact
degree 33. Both \(D_{12}\) and \(R_{33}\) preserve
degrees mod 19 (leads 10,18), with resultant
residue 16. This excludes every such \(x\).
The replay also checks the two smaller modular
Bézout identities after division by the
unit-leading \(D_{12}\).

## 3. Cubic fit on exactly three quiet living labels

Here \(G S_3\) is fixed degree-six \(\mathscr L_6\)
by the genuine degree-eight quadrature tested against
\(S_3P_5\). Its six roots are simple within \((0,1)\).
The last original quiet living clock \(y\)
is one of the roots, and \(G\)'s three roots are
from the complementary roots, because \(G(y)\ne0\)
and \(S_3G\) is squarefree.
Its three roots, together with \(y\), must give
\(\int_y^1 G=0\) by the genuine \(qA\) identity.
The split prime 193 preserves the degree and simple
nonzero roots \(37,47,51,143,147,157\).
For every omitted \(y\) and every unordered triple
of the other five, the product of all sixty
upper primitive values is \(13\bmod193\).
Thus the true product is nonzero and no such
selection is possible across any embedding.
The complete symmetric-root product and inverse
leading coefficients are prime-unit, so the same
symmetric-root justification applies to both
of the previous fixed \(J_5\) tests.
No assumption on true \(L_5\), numerical root order,
or positivity of individual \(b\) is used.

Run \(\texttt{python3 replay.py}\) for all exact
eliminations and specialized finite products.
[ThreeHeadQuadraticGates.lean](ThreeHeadQuadraticGates.lean)
checks the finite Bézout/product data and true
grade arithmetic in stock Lean. The tableau
proof is written.
