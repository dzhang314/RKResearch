# Exact real census of the five-score four/three inlet

**Result.** In the remaining real ordinary ERK12 explicit width-nineteen aligned
late-surplus full-spread one-escape \((r,q)=(4,3)\) chart, the necessary
inlet equations of the [live square](../erk12-nineteen-late-surplus-four-three-live-square/README.md)
have the following **exact real algebraic candidate counts** after
testing reality and distinctness through the fifth distinct nonzero
compensated ordinary score:

| Candidate data | Number |
|---|---:|
| Distinct physical half-clock values | 30 |
| Labeled choices of the fixed cubic and half clock | 41 |
| Labeled ordered inlet tuples through the fourth score which pass the fifth-score test | 82 |
| Labeled ordered tuples through the fifth score | 114 |

This is an enumeration of necessary algebraic data, **not 114
tableaux**, and not a claim that the data satisfy any other original
stage equations. Every retained choice, including negative or large
off-interval abscissae, can be displayed with exact rational
isolating boxes by running `python3 -B check.py --boxes`.
The clock order means reverse *physical* order, not sorting the
abscissae. The numerical sorting used to output a pair is undone
by including both orders.

## A cubic for the fifth scored clock

Let \(p(y)=\pi(ty)\) for the physical nonzero half \(t\) and monic
complementary fixed cubic \(\pi\). Both \(p(1),p(2)\ne0\):
the live first score proves the first, and the original regular-double
deduction proves the second outside the failures, which themselves
are not roots of the complementary cubic. In the normalized coordinates
the first four distinct nonzero scores are \(1,2,a,b\). Write
\[
 H(y)=p(y)+p(1)y^2(y-2),\qquad U=y^2(y-2)^2/4,\qquad
 J=y^3/3-y^2 .
\]
The simple distinct roots of the exact cubic \(H\) are \(1,a,b\);
in particular \(H(2)=p(2)\). Thus the measured quadratic \(Q_2\)
in the [fifth-clock proof](../erk12-nineteen-late-surplus-four-three-fifth-scored-clock/README.md)
has the coefficient-free identity
\[
             (y-2)Q_2(y)+4(y/3-1)=-4H(y)/[3p(2)] .
\]
The two cubics vanish at \(1,a,b\) by the three measured reads and
agree at 2.

That proof gives a fifth score \(z\notin\{0,1,2,a,b\}\) satisfying
\(F(z)=0\), with \(F=-4p(1)[J-(y-1)U]+p(y)[Q_2+(y-1)(y-2)]\).
Direct substitution gives the exact polynomial factorization
\[
 F=H\bigl[Q_2+(y-1)(y-2)+4p(1)y^2/(3p(2))\bigr].
\]
The second factor, multiplied by \(3p(2)(y-2)\), simplifies to
\(p(2)y(3y^2-15y+20)-4p(y)\). Since \(H(z)\ne0\), necessarily
\[
                       4p(z)=p(2)z(3z^2-15z+20).                 \tag{1}
\]
Conversely (1), with the displayed distinctness guards, is exactly
the earlier fifth-score root test. Its right side cannot vanish
at such a real \(z\) since the quadratic has discriminant \(-15\).
In particular there is no spurious fifth root with zero \(\pi(tz)\).
The \(D_2(z)\) of the original ratio formula is nonzero as well:
the vanishing second factor requires
\(D_2(z)=-4p(1)z^2/(3p(2))\ne0\).

The cubic in (1) always has the known root 2. When \(2t\) is not
one of the two proper fixed failures, the physical critical condition
is \(p'(2)+p(2)=0\), and the derivative of the left-minus-right
in (1) at 2 is \(4[p'(2)+p(2)]\). Thus 2 is already a **double**
root. The nonzero constant coefficient is \(4p(0)\), so at an
actual distinct fifth score the cubic has nonzero leader
\(4t^3-3p(2)\) and the fifth score is forced to be
\[
                         z=-p(0)/(4t^3-3p(2)).
\]
If the leader were zero no such fifth score would exist. On a
proper failure \(2t\), division by the always-known factor \(y-2\)
leaves a quadratic; its discriminant is tested without a reality
assumption on either remaining root.

## Exact finite enumeration

Label the five interior roots of
\(132x^5-330x^4+300x^3-120x^2+20x-1\) by \(1,\ldots,5\) in
increasing numerical order. Choose the two failures as an *unordered*
pair; \(\pi\) is the monic product over the other three roots.
For each such choice there are five starting half clocks: half of
each of the three roots of \(s\pi'(s)+2\pi(s)\), or half of each
of the two failures. The three critical roots are simple, with one
in each successive gap from zero through the three roots of \(\pi\),
as proved by Rolle in the live-square theorem.

Write \(p(y)=Ay^3+By^2+Cy+D\). The other two \(H\)-roots come
from the quadratic with descending coefficients
\[
             A+p(1),\quad A+B-p(1),\quad -D .
\]
At a failure half clock the other roots of (1) come from
\[
             j_3=4A-3p(2),\quad j_2=4B+15p(2)+2j_3,\quad -2D .
\]
These identities follow by multiplication by \(y-1,y-2\),
respectively. In every evaluated case in which one of the quadratics
is needed, its actual leading coefficient is nonzero and its
discriminant is strictly signed; in the regular case the separate
double-root computation is used instead. All accepted values pass
the distinctness tests, and \(T=-4p(1)\) and
\(\lambda=(a-2)^{-1}+(b-2)^{-1}-2\) are computed with their true
normalizations, including at a failure double.

The table records the number of permissible **fifth** roots, before
doubling for the order of \(a,b\). Each zero denotes failure already
at this real algebraic screening stage.

| failure pair | critical 1 | critical 2 | critical 3 | half lower failure | half upper failure |
|---|---:|---:|---:|---:|---:|
|12|1|1|1|2|2|
|13|1|1|1|2|2|
|14|1|1|1|2|2|
|15|1|1|1|2|0|
|23|1|1|1|0|2|
|24|1|0|1|0|2|
|25|1|0|1|0|2|
|34|1|0|1|2|2|
|35|1|0|1|2|2|
|45|1|0|1|2|2|

The checker uses only Python standard-library rational arithmetic.
Five sign-changing rational brackets exhaust the five simple fixed
roots. Certified endpoint signs bisect those roots and then the three
critical roots for each cubic. Rational interval arithmetic encloses
every polynomial, reciprocal and discriminant; square roots are
bounded using integer square roots. A sign or separation that cannot
be certified is an error, not a zero or a discarded candidate.
The individual fixed-failure choices repeat half clocks across cubics;
the 25 accepted regular half clocks and the five distinct accepted
failure halves are also checked pairwise disjoint. Each optional
printed box has endpoints given by integers divided by \(2^{50}\).

Written exact reduction and real algebraic candidate certificate,
not an end-to-end Lean proof or a new unrestricted bound.
