# Complete real exclusion of the four-clean nonhalf chart

**Result.** No real order-eleven tableau in the all-live maximal rank-two,
nonhalf endpoint chart has exactly four physical clean prefix rows.
This closes the entire \(N=11\) carrier-clock branch and the four-clean
portion of \(N=10\), conditional on the inherited maximal endpoint
hypotheses. It does not cover the five-clean \(N=10\) sibling or the
other endpoint branches, and does not change the overall 17–18 bound.

The [four-clean ingress](../erk11-nonhalf-four-clean-tail/README.md)
provides the real chronological earliest-primitive condition, the deflated
clock hull equations, and the clean weighted adjoint. The
[two grade-five flags](../erk11-nonhalf-next-flag/README.md)
provide exact, multiplied forward and backward polynomials by pairing
physical pure profiles at total grade ten. They include no hypothesis
that weights or clocks across the early/late split are distinct, and
exclude the singular earliest \(t\) coefficient over characteristic zero.
All three packets refer to the same physical chronology
\(0,r,s,u,\theta,1\) on the six clean rows, where \(\theta=1-y\), \(y\ne0\),
\(r\ne0\); the early nonorigin clocks \(r,s,u\) are distinct, not
necessarily ordered by value.

## 1. Normalize the paid model without introducing another pivot

Set
\[
 a=6r^2-16r+12,\quad d=a-6y^2,\quad n=2a+6y(2r-3).
\]
The inherited earliest condition gives \(t=n/d\) with \(d\ne0\), the
excluded \(d=0\) case being \(r=y=3/4\). Rescale the scalar model \(Q\)
and its actual clean selector by the nonzero scalar \(d/y\).
The resulting model is
\[
 \widetilde Q=12(2r+2y-3)(1-X)^2+3d(1-X)-ny .
\]
The earlier grade-five flag equations are multiplied only by nonzero
scalars by this change, since they are homogeneous in the model.
For \(j=0,\ldots,4\) define
\[
 m_j=\int_0^1 X^j(X-r)X(1-X)(X-\theta)\widetilde Q(X)\,dX,\qquad
 L=\det(m_{i+j})_{i,j=0}^2.
\]
Writing \(\sigma=s+u,\tau=su\), the actual hull implies
\[
 m_{j+2}-\sigma m_{j+1}+\tau m_j=0\quad(j=0,1,2).
 \tag{1}
\]
In particular \(L=0\). Introduce the planar polynomials
\[
 D=m_0m_2-m_1^2,\qquad S=m_0m_3-m_1m_2,\qquad
 T=m_1m_3-m_2^2,\qquad V=m_0m_4-m_2^2.
\]

## 2. The singular reconstruction chart is empty

If \(D=0\), (1) yields \(S=T=V=0\) without any division:
\[
 S=\sigma D,\quad T=\tau D,\quad V=\sigma S.
\]
For the last identity use \(m_0m_4=\sigma m_0m_3-\tau m_0m_2\)
and \(\sigma m_1-\tau m_0=m_2\). The Lean file checks this
denominator-free implication.

For either coordinate, the three padded projections of
\((D,S),(D,T),(D,V)\) have degrees 60 and exact gcd proportional
to \((4z-3)^4\). A finite common root implies the vanishing of
every corresponding resultant even when the specialized degree drops.
Thus \(r=y=3/4\) is necessary here, contrary to \(d\ne0\).
This part is characteristic-zero rational polynomial algebra, with
no assumption about real roots.

## 3. Guarded coordinate projections

On \(D\ne0\), (1) gives \(D(s+u)=S,\ Dsu=T\).
In each of the actual multiplied grade-five flag polynomials of the
previous packet substitute the scaled model \(\widetilde Q\), then
\(u=S/D-s\). Clear powers of \(D\) and take pseudo-remainders modulo
\(Ds^2-Ss+T\). The two remainders are linear in \(s\). Their coefficient
contents are, up to nonzero rational constants, \(rD^4\) for the
forward gate and \(yD^7\) for the backward gate; the exact replay
verifies those contents. They can be removed since all three
factors are known nonzero. For each reduced remainder \(A_0+A_1s\),
the division-free necessary eliminant is
\[
 D A_0^2+S A_0A_1+T A_1^2=0 .
\]
No cancellation of \(A_0,A_1\), or of any clock-coincidence factor
such as \(u-\theta\) or \(u-1\), is performed. The resulting forward
and backward eliminants have respectively \(D\) and \(D^3\) as
their exact powers of \(D\), removed only in the guarded chart.
Call the remaining polynomials \(E_F,E_B\) (bidegrees (36,34) and
(34,36)).

For each of \(r,y\), the two planar projections of \((L,E_F)\)
and \((L,E_B)\) have degrees 522 and exact gcd degree 246.
Their monic squarefree parts are **the same** degree-43 polynomial
\(G\), with factors
\[
 z-1,\quad z-\tfrac34,\quad
 z^3-\tfrac43 z^2+\tfrac37 z-\tfrac1{21},\quad
 G_{38}(z).
\]
The last polynomial is regenerated exactly, not read from a
rounded list. The resultants are only necessary; in particular the
common roots between the two projected equations need not lie at
the same width or have any real lift.

## 4. Certified real test, including exact exceptional root matches

The replay isolates every root of every exact factor of \(G\)
using FLINT's validated complex enclosures, using 768-bit
directed Arb/Acb arithmetic thereafter. The multiplicity counts
are checked against the degrees, the enclosures are checked to be
pairwise disjoint, and each box has either exact zero imaginary part
or strictly signed imaginary part. There are 11 real roots, numbered
in their strictly certified increasing order.

There are 121 potential real pairs. For 110 of them a directed
evaluation of \(L,E_F,E_B\) has strictly signed nonzero enclosure.
The replay log includes the chosen polynomial and sign for **each**
pair. The other 11 pairs are shown to have \(D=0\) exactly, as follows.
Two pairs have rational coordinates and are evaluated in
\(\mathbb Q\). For a nonrational remaining pair \((r_*,y_*)\):
1. The exact minimal factor of \(r_*\) divides
   \(\operatorname{Res}_y(D,S)\). A directed nonzero test confirms
   that \(D(r_*,Y)\) retains its leading \(Y\)-coefficient. Thus
   \(D(r_*,Y)\) and \(S(r_*,Y)\) have a common *finite* complex root:
   no root at infinity or formal degree-drop artifact can be the
   only explanation of the vanishing resultant.
2. Any such root is a zero of \(\operatorname{Res}_r(D,S)\).
   Take the exact factorization and certified enclosures of **all**
   its 57 distinct complex roots, including the nonreal ones.
   Directed evaluations of \(D,S\) at \(r_*\) rule out every root
   except one. The one admissible root enclosure uses the **same
   exact monic factor and same cached root index** as \(y_*\).
   Therefore the required common root is precisely \(y_*\) and
   \(D(r_*,y_*)=0\). Merely having intervals for \(D\) contain zero
   is not used to assert any equality.

This excludes every real pair in the guarded chart, since \(D\ne0\)
is required there. The \(D=0\) chart was excluded separately in `2.
The result does not assert that the guarded chart has no nonreal
solutions, nor a transfer to arbitrary ordered fields or rings.

## Replay

Run `python replay.py` with `python-flint==0.9.0` and assertions enabled.
The output includes 110 strict enclosure-sign receipts and 11 exact
excluded-fibre receipts. `lean ERK11NonhalfFourCleanClosure.lean`
checks the scalar singular implication using stock Lean; it is not
a formalization of the FLINT projection or real root isolation.
