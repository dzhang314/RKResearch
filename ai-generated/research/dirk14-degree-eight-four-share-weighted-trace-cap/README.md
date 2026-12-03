# Four proper measured overlaps still force one original size-eight trace

This is a scoped exclusion for the **literal degree-eight \(13+7\)
fold** with six distinct measured old numerical labels and seven
distinct new numerical labels. The physical old origin \(X=1\)
is measured, and the first physical reverse new row is the off
origin \(X=0\). Exactly four proper new numerical labels are
measured shares; the two remaining proper new labels are off.
Old output weights are supported on the measured copies as in
the ordinary
[degree-eight transfer](../dirk14-degree-eight-seven-new-filter-transfer/README.md).
There is no nonzero-weight or sign assumption on an individual
row or a shared pool.

We first show that a putative ordinary order-fourteen completion
would have at most one true size-eight deviation shape over the
old measured rows. A nonzero emitter then excludes the single
live proper off alternative outright. With two live proper off
rows, the one-shape conclusion gives the existing
[full physical \(F_7\) support veto](../dirk14-degree-eight-full-support-eleventh-veto/README.md)
if that old support is earned. This is not an exclusion of
different old supports, repeated new numerical labels, or
unrestricted twenty-stage DIRK methods.

## Actual dual spaces and the first-live test

Let \(M=N^\top\) be written in physical lower triangular reverse
new order, \(w\) the actual new weights, and \(W_m=Z_m^\perp\) the
annihilator of the original size-\(\le m\) residuals. Write \(E\)
for the four shared coordinate axes. The true \(BP_2\subset Z_9\)
evaluations at the three distinct off labels (including \(0\))
are onto there, since all have nonzero \(B\). They vanish at the
four shares. Hence \(V=W_9\subseteq E\). Put \(R=W_{10}\subseteq V\).
No raw row is compressed or removed. The original moment and
adjoint transfers give
\[
 D_j=M(wX^j)-wX^{j+1}/(j+1)\in W_{13-j}\quad(0\le j\le4),
 \qquad XR,MR\subseteq V,\qquad XW_{11},MW_{11}\subseteq R.
\]

There is at least one live proper off row: the degree-thirteen
scalar polynomial \(X B(X)^2\) vanishes on all other weighted
labels and has strictly positive integral on \([0,1]\).
At any actual reverse row \(i\), the identity
\[
 (D_2-XD_1)_i = w_i X_i^3/6
       +\sum_{j\le i}M_{ij}w_j X_j(X_j-X_i)
\]
is undivided in the weights. At the first live proper new row,
the sum is zero, by causality, the self factor, and the factors
at the origin and dead donors. Thus at least one of \(D_1,D_2\)
is nonzero there and this row must be shared.

If \(R\) had rank one, choose \(H\) from \(D_1,D_2\) nonzero at
that first live proper row. It belongs to \(W_{11}\), so \(XH\)
and \(MH\) lie in \(R\). Distinctness forces its only support
to be that row, and \(MH\in R\) means there are no taps from
it into other rows. The first other live proper row exists
because of the live off row, and both its defects vanish.
Its original undivided formula now gives a contradiction.
Rank zero was already excluded by the first live row.
So \(\dim R\ge2\).

If \(\dim V=2\), then \(R=V\), \(XV\subseteq V\), and
\(MV\subseteq V\). Distinct diagonal clock projectors make
this invariant two-plane two literal coordinate axes.
The first proper live row outside those axes exists (a
proper off row is live); its earlier proper live donors are
all on the two axes, whose taps outside them are zero.
Again the same raw identity contradicts its two zero
defects. Consequently \(\dim V\ge3\).

## Rank, support, and unaggregated physical chronology

If \(V\) has rank four then \(W_8\) contains all four shared
indicators. If it has rank three and support on all four,
the separate
[original-site clock lemma](../dirk14-degree-eight-shared-four-axis-saturation/README.md)
gives the same conclusion, because the clock-commutator
polynomial vanishes on the literal shares.

It remains that \(V\) is the coordinate space on exactly
three of the four shared labels. Call those physical
coordinates \(I\). The entries of the true \(D_0,\ldots,D_4\)
are zero outside \(I\). Each actual row outside \(I\)
annihilates \(R\) on its taps into \(I\), from \(MR\subseteq V\).
Since \(\dim R\ge2\), all these restrictions to the three
coordinates lie in a space of dimension at most one.

Suppose there are two live proper physical rows outside \(I\).
Take the first two in reverse chronology with clocks \(y,z\).
For the scalar inputs \(p(T)=T(T-y)(T-z)\) and \(Tp\), their
actual equations are \(M_i(wp)=w_i Jp(X_i)\) and
\(M_i(wTp)=w_i J(Tp)(X_i)\), with \(J\) the primitive
from zero. These are linear combinations of the actual
\(D_0,\ldots,D_4\) tests, not higher assumed identities.
The values at the origin, the two current proper labels,
and earlier live proper rows outside \(I\) are zero: for the
earlier outside row only \(y\) can occur before \(z\).
Zero-weight physical rows may have arbitrary taps but
contribute zero to these scalar inputs. Thus the two
receivers have contributions only from their restrictions
into \(I\), so the two pairs of original outputs must be
proportional. After factoring their two live weights, the
determinant would be zero, whereas exactly
\[
 Jp(z)J(Tp)(y)-J(Tp)(z)Jp(y)
   =-y^3 z^3(y-z)^3/120\ne0.
\]
The sign of neither physical weight is used.

A proper off row is live, so there is exactly one live proper
row outside \(I\). In particular the fourth shared physical
row has **zero new weight**, and one of the two proper off
rows also has zero weight. This does not say that the
fourth shared *pool* is zero or that the fourth true stage
agrees with the old one. It says its new residual has zero
contribution to the weighted moments. At every other shared
row the individual indicator in \(V\) gives actual agreement.

## Original size-eight moments, canceled pools, and the emitter

Across all rank cases above, on each shared label the total
weighted value of an original stage profile through size
eight is the pooled mass times the original measured old
value. This is either literal equality of the two physical
values or zero new weight, never a premise of equality at
a canceled pool.

The possible numerical support consists of endpoints \(0,1\)
and seven distinct proper labels (five old and two proper off).
At least six proper pooled masses are nonzero. Indeed, with
at most five there are at most seven live sites overall.
If their number is at most six, square their hull and use
scalar exactness through degree thirteen and its positive
integral. If there are seven, both endpoints must be counted;
remove \(0\) from the live hull, square the remaining
degree-six polynomial, and multiply by \(X\). This is again
a degree-thirteen positive-integral polynomial that vanishes
on the actual weighted support. These contradictions require
no sign assumption and also allow a dead endpoint.

For every original size-eight zero-baseline rooted combination,
let \(f\) denote its value vector on the seven proper labels,
using the measured old values at the five old proper labels
and true new values at the two off labels. Its true elementary
weights against \(X^j\), \(1\le j\le6\), are all zero:
expand \(X^j=(1-c)^j\) and use the original leaf pads
through order \(8+6=14\). At the new origin \(X=0\) the pad
kills the value, and at the physical old origin \(X=1\)
the original deviation itself is zero by its literal zero
row. At the shared sites use the weighted equality proved
above. Thus the six homogeneous conditions are exactly
\[
     \sum_x m_x x^j f(x)=0 \qquad (1\le j\le6)
\]
on the seven proper values, where \(m_x\) is the actual
pooled weight (possibly negative or zero).
Six live proper sites give a nonsingular minor: factor
\(m_x x\) at each one and use the ordinary Vandermonde
on six distinct labels. Therefore this null space is
one-dimensional even if one proper pool cancels.

If there is only one live proper off row, the other off label
is the sole possible dead proper label. The six equations
then force the print at each of the five old proper sites
to be zero individually. In particular the actual old
emitter's true nonzero sixth print \(Ac^6-c^7/7\) contradicts
this; its label is proper because it is neither the old
physical origin nor the off \(X=0\) label. This is how the
single off receiver alternative is removed, not by supposing
any canceled share was absent.

With two live proper off rows, the original old size-eight
values have at most the single common shape just proved.
When its emitter's sixth print is live, evaluation there
normalizes the same multiplier for every actual enlarged
\(F_7\) deviation and for the scalar sixth print. This is
exactly the marked hypothesis of the full physical \(F_7\)
support veto, after the actual old support and pure measured
row hypotheses of that theorem are checked. That argument
does not require a prescribed analytic shape for the common
multiplier or a nonzero pooled weight at the emitter.

The separate positive local reverse block does not conflict
with this theorem: scalar quadrature and seven original
reverse rows alone do not build the required old stage
profiles or give ordinary order fourteen.

    sha256sum -c SHA256SUMS
    PYTHONDONTWRITEBYTECODE=1 SYMPY_GROUND_TYPES=flint python -B replay.py | diff -u expected.txt -
