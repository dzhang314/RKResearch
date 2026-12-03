# A genuine erased-first vertical return before the first exterior

This is a distinct exact local prefix in the
[three-vertical second-defect chart](../dirk14-three-copy-three-vertical-erased-exterior-five/README.md).
It exhibits a physical pair with **zero raw \(G=D_2\) pool**
and a nonzero independent higher \(T=A(Y^2G)\) read, before
any exterior proper clock has appeared. The first physical
copy of the pair has zero scalar weight; the second is live.
Both algebraic embeddings are verified. It is not a scalar
attachment, a complete tableau, or a stage-bound improvement.

## Actual pair, not equal-input averaging

Let \(r\) be either real root of \(5r^2-14r+5=0\) and
\(u=5(r+1)/6\). The physical chronological reverse labels,
weights and measured second defect are
\[
 (0,1,r,u,u),\qquad
 (1,1,1,0,1),\qquad
 (0,1/6,t,1,-1),
 \quad
        t=\frac{r^3(r-2)(u-1)}{6(r-u)(2r-1)}.
\]
The original erased third proper is the **first** copy of
\(u\). The rational intervals
\((2/5,43/100)\), \((237/100,12/5)\) isolate the two \(r\)'s
and guard their actual distinct labels from \(0,1,u\).
The displayed \(t\) and all involved original denominators
are nonzero. Its two physical \((w,G)\) measurements are
\((0,1),(1,-1)\), linearly independent. The scalar pool is
one and the \(G\) pool zero at \(u\); neither claim refers
to the future partners at \(1,r\).

Retain the original live rows at \(0,1,r\) and the erased
third scalar taps \(1/r,-1/(r-1),1/[r(r-1)]\) into
\(0,1,r\). As in the independent exterior prefix, the
erased copy's self completes the genuine \(Gm_0(u)\) read,
and \(d_3(u)=1+r,\ d_4(u)=1+r+r^2\) are its actual scalar
defect ratios. In the returning row solve scalar degrees
zero through three using the four distinct **weighted**
sites \(0,1,r,u\), with the \(u\) tap at the new live
self. The earlier erased \(u\) is not pooled with the
new self. Its incoming coefficient is separately solved
from the literal \(G\) read and its original \(+1\) raw
height entry.

The original quartic input \(F_4=(Y-u)F_3\),
\(F_3=Y(Y-1)(Y-r)\), gives \(JF_4(u)=0\) in the field,
and \(\mathcal P(F_4)(u)=0\) from the erased row's actual
scalar reads. Thus the degree-four action at the live
return is genuine. Its self is \(JF_3(u)/F_3(u)\), by the
exact scalar \(F_3\) comparison.
Let \(p\in P_2\) interpolate \((Y-u)G/w\) on the earlier
live sites \(0,1,r\). At the erased copy the original
\((Y-u)G\) equals \(wp\) on every available donor. At the
live return the only departure from this representative
is its current self, of value \(-p(u)\). The necessary
primitive equality
\[
                    Jp(u)-\{JF_3(u)/F_3(u)\}p(u)=0
\]
is checked in the exact field. It verifies the original
\(YG-uG\) read alongside the literal \(G\) read.
No identity of higher-stage profiles between the two
copies is assumed.

## Physical higher direction

Adding the two physical row equations at \(u\) cancels
their \(G\) targets. The resulting scalar action on the
live sites has exactly the true pure scalar coefficients
\(\beta_j\) from the exterior prefix, now at \(u\), in
particular \(\beta_1=5(11r+5)/108\). Its measured third
mark has
\[
                  T_{u,\mathrm{first}}+T_{u,\mathrm{second}}
                   =\frac{(1-u)(1-r)\beta_1}{6}\ne0 .
\]
In contrast the corresponding sum for every element of
\(GP_2\) is zero. Thus \(T\) is an independent fourth
direction on the literal five rows, with \(GP_2\) already
rank three on the three proper labels. The actual fifth
scalar defect lies in \(GP_2+\mathbb RT\): its sum across
the physical pair fixes its coefficient of \(T\), and the
other three \(G\) ratios fix the quadratic. The replay
checks these statements along with the true original six
scalar and three marked actions. No off-site scalar rule,
next exterior, or remaining paired returns are asserted.

## Exact replay

The field replay directly rebuilds every physical coefficient,
with the actual signed pair and lower chronology. It uses
an exact rational quotient and tests both embeddings by
their real root brackets. The separate exterior fixture is
public at `96b16bed` and is not used as a
tableau equality.

    sha256sum -c SHA256SUMS
    PYTHONDONTWRITEBYTECODE=1 SYMPY_GROUND_TYPES=flint python -B replay.py | diff -u expected.txt -
