# An extra truthful-interior reverse site cannot rescue the quartic ERK12 splice

Retain the strict chronological signed folds, the actual forward
ranks, actual primitive endpoint identities and the live distinct
eight-site degree-eleven mesh of the
[quartic-source F8/R6 obstruction](../erk12-twenty-f8-r6-quartic/README.md),
but replace its true reverse span by a different rank-two \(V\).
Suppose all true fourth-word excesses vanish at an additional
nonendpoint old clock \(r\) on the mesh. A literal decoder row
honest for all fourth words would enforce this. The theorem below
makes no assumption on the position of \(r\) and allows signed
masses and exterior clocks. Existence of an old bank with the
antecedent is not asserted; the reals are excluded already
from its exact scalar and actual paired-unary conditions.

The earlier proof of the true rooted tests applies without
changing the actual clock-prefixed span \(B_5\). In particular,
on the first real nonendpoint reverse clock \(l\), for every
actual \(\sigma\in V\) it gives the necessary primitive ratio
\[
 u_0\int_0^1\sigma=Q_{\!I} I_l\sigma/G_5(1-l).
\]
Here \(u_0\ne0\) and \(G_5(1-l)\ne0\) by the earlier
mesh guards, and \(Q_{\!I}\ne0\) whenever a member of
\(V\) has nonzero mean. Thus the primitive at \(l\) of
each zero-mean member is zero. The main obstruction for
this different \(V\) is the incompatibility of two actual
primitive reads at distinct first and second clocks.

## Guarded degree-20 elimination

Rank two and the three distinct roots give
\(V=Y(Y-1)(Y-r)\mathbb R[Y]_{\le1}\). Write
\(W(Y)=Y(Y-1)(Y-r)\). At \(r=1/2\), the zero-mean
cubic \(W\) has primitive \(S/4\), impossible at the
first interior \(l\); \(YW\) has nonzero mean there,
so the common ratio still applies.
For \(r\ne1/2\), \(W\) has mean \((2r-1)/12\), and
a monic zero-mean member is \(W(Y)(Y-j)\) where
\[
 j=(3-5r)/(5(1-2r)),
 \qquad
 I_Y(W(Y)(Y-j))=\frac{Y^2(Y-1)^2(Y-l)}5,\qquad
 l=\frac{r(3-5r)}{2(1-2r)}.
\]
Here the integral notation means the primitive in a
dummy variable evaluated at \(Y\). The necessary
common primitive root determines \(l\). It differs
from \(r\), since
\(l-r=r(r-1)/(2(2r-1))\) and \(r\ne0,1,1/2\).

Let \(N(Y)=(Y-z)G_5(Y)+\epsilon G_4(Y)\) be the
six-nonendpoint nodal polynomial in reverse coordinates.
Both \(r,l\) are nodes, so the old live mesh guards give
\[
 d=G_4(l)/G_5(l)-G_4(r)/G_5(r),\quad
 \epsilon=(r-l)/d,\quad z=r+\epsilon G_4(r)/G_5(r).
\]
If \(d=0\), the two node equations would imply \(l=r\);
no pole branch is discarded. Using the two endpoint
partial fractions for \(u_j\) and the exact quadrature
of \(G_5^2\), the nonzero-mean primitive ratio for \(W\)
becomes
\[
 G_5(l)N(0)\int W = G_5(1)\,[N(0)+N(1)]I_l W .
\]
The numerator factors into a constant, \(r^2\),
\(r-1\), \(5r-2\), \(5r-3\), and the checked
irreducible degree-20 factor. The first four distinct
factors violate one of \(r,l\ne0,1\). The possible
removed denominator factors are already guarded:
\(r\ne1/2\) and the degree-12 factor of the numerator
of \(d\) is nonzero. Thus all admissible \(r\) lie in
the degree-20 factor. It has six real roots, but the
final exclusion does not require numerical isolation.

Indeed \(\sigma_*=W(Y)(Y-l)\) is an actual element
of \(V\) and vanishes at the first clock. Strict
chronology at the second \(t\ne l\) gives
\[
 N(t)=0,\qquad
 H(t)=G_5(l)I_t\sigma_*-G_5(t)I_l\sigma_*=0.
\]
Both vanish identically at \(t=l\); divide by \(t-l\)
and clear guarded denominators. The resulting integer
polynomials \(A(t),B(t)\) have degrees five and four.
At \(p=107,r=51\) the primitive degree-20 polynomial
vanishes, both degrees stay unchanged, and their
integer resultant reduces to the unit \(87\).
Hence the irreducible degree-20 polynomial cannot
divide the characteristic-zero resultant (Gauss's lemma).
It follows that the resultant is nonzero at **every**
root of that factor. No second scalar clock exists on
any remaining fibre, even before the third-last gate.

## Replay

Run **SYMPY_GROUND_TYPES=flint python3 -B interior.py**
with the previous quartic-source packet as a sibling,
then **sha256sum -c MANIFEST.sha256**. The optional FLINT
ground type makes the exact rational algebra fast.
No numeric degree test, approximate root, new upper
bound, or native theorem is used here.
