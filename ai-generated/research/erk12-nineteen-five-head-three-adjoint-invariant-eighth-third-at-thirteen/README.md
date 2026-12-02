# The third fixed failure cannot be physical 13 in the invariant eighth chart

**Result.** In the protected real strict width-nineteen ordinary
ERK12 full-spread solitary chart \((f_5,f_6;r,q)=(5,7;5,3)\)
with actual invariant \(E_8=\mathcal H=K^\perp\), the third
positive fixed failure is exactly original physical **14**.
The literal last four older coordinates 13--16 close the
only other possibility from the prior census. This uses a
genuine fourth-cost row and its true fifth-cost advance,
not an unproved ordinary order for the auxiliary score.
The remaining invariant chart and the rank-seventeen
noninvariant eighth room are not excluded. The unrestricted
real stage interval remains **19–21**.

Use true rooted grade (size minus one), \(Y=I-C\), and the
[four-edge and signed-prefix lemma](../erk12-nineteen-five-head-three-adjoint-invariant-eighth-four-edge/README.md)
and [third-failure census](../erk12-nineteen-five-head-three-adjoint-invariant-eighth-third-failure/README.md).
They give \(j_4=15,j_5=16\), and only \(j_3=13,14\).
Suppose \(j_3=13\). Old physical 14 is then a new head
with zero individual auxiliary score and a nonzero read of
the genuine normalized \(s\). Its clock differs from the
fixed \(c_{15},c_{16}\) by the census, and also differs from
\(c_{13}\): the [fixed-failure detector](../erk12-nineteen-neutral-reverse-failure-detector/README.md)
requires every head at the third failure's clock to be
visible strictly before that failure. In particular this
new head cannot be at that clock. The actual \(s_{13}\ne0\)
is the same detector on the third fixed failure: on that
localized comparison, physical 14,15,16 are at different
clocks, and normalized \(s\) is zero on physical 17--19.
Thus the four original \(s\)-reads are nonzero. The true
auxiliary \(\bar b\) has nonzero coefficients at 13,15,16,
and zero at physical14. These are not assumptions on
any original individual \(b_{13},\ldots,b_{16}\).

## 1. The four original rows in reverse order

Reverse only the literal first-sixteen transpose and divide
it by the nonzero \(\chi=1-c_{16}\). The four measured rows
are old 16,15,14,13 in this order; all their predecessors
in this strict reverse matrix are among the four. Normalize
its diagonal clock by the same \(\chi\). Write its clock
values as \(1,u,v,w\), where \(1,u,w\) are the normalized
positive reflected fixed clocks of original 16,15,13,
and \(v\) denotes the arbitrary real normalized clock of
physical14. All four are distinct. The early value \(v=0\)
is allowed. The unnormalized \(\chi,\chi u,\chi w\) are
roots of the fixed reflected Jacobi polynomial
\[
 D(X)=132X^5-330X^4+300X^3-120X^2+20X-1 .
\]
In particular \(u\ne 2,1/2\) by the previous exact Bézout.

Scale the genuine \(s\) by \(\alpha/\chi^3\), where
\(\alpha\ne0\) is the coefficient of the genuine fourth
row in the four-edge lemma, and conjugate the *four reverse
rows* by their diagonal \(s\)-reads. This ordinary linear
normalization makes their head entries all one; it is
not a Runge--Kutta order transfer. Write \(N=(n_{ij})\)
for this normalized strict four-row block and \(r_i\)
for the corresponding ratios of \(\bar b\) to the scaled
head, so \(r_1,r_2,r_4\ne0,\ r_3=0\).
Define scalar polynomials
\[
 f(X)=X(X-2/3),\quad g(X)=X^2(X-1)/3,\quad
 P(X)=X(X-1)(X-1/2),\quad J P(X)=X^2(X-1)^2/4 .
\]
All products with \(y=(1,u,v,w)^\mathsf T\) in the next
formula are entrywise. The full row formulas of the
four-edge theorem give here
\[
 \begin{aligned}
 N(r f(y))&=r g(y),
 &N(r y)&=r y^2/2-\Lambda(y),\\
 N(rP(y))&=r JP(y)+(y-1),
 &N(y-1)&=\theta(y-1)(y-u),\\
 N\mathbf1&=Q_2(y),&&
 \end{aligned}                                                    \tag{1}
\]
where \(\Lambda\) is affine and \(Q_2\) is at most quadratic.
The first three are original compensated score identities;
normalizing by \(\chi\) rescales each homogeneous primitive
by its actual degree. The fourth is the true advance of
\(s(Y-\chi I)\) from genuine \(L_4\) to \(L_5\).
For the fifth, actual \(sA\in L_5=K+sP_2(Y)\), and its
zero evaluations at the two original omissions (and at the
terminal) make it literally a head quadratic. In fact \(s\)
is supported through 16, so all skipped later reads are zero
for these marks; no raw donors or fifth-grade roots have
been added to this block.

## 2. Exact first two calibration rows and the fourth gate

The genuine third equation of (1) at row two, then the
first and second equations at rows one and two, give
\[
 r_2=-\frac4{u^2(u-1)},\quad n_{21}=-4/r_1,\quad
 \Lambda(1)=r_1/2,\quad \Lambda(u)=r_2 u^2(3/2-u).
\]
At the unscored row three the first three equations give
\[
 n_{32}=\frac{v-1}{r_2P(u)},\qquad
 n_{31}=-\frac{3n_{32}r_2f(u)}{r_1},\qquad
 \Lambda(v)=\frac{3(v-1)}{u-1/2}.
\]
Thus \(\Lambda\) is uniquely interpolated at \(u,v\),
fixing \(r_1=2\Lambda(1)\). Strictness in the fourth
identity of (1) determines
\(\theta=n_{32}(u-1)/((v-1)(v-u))\).
There is no division by \(v\).

At row four the coefficient \(r_3=0\) makes the three
weighted input equations use only their two earlier
scored donors. With \(K_0(u)=u-3f(u)=3u(1-u)\), they give
\[
 \begin{aligned}
 H_0&=3g(w)-w^2/2+K_0(u)JP(w)/P(u),\\
 r_4 H_0&=-\Lambda(w)-K_0(u)(w-1)/P(u),\\
 n_{42}&=\{r_4 JP(w)+(w-1)\}/(r_2P(u)),\\
 n_{41}&=3\{r_4 g(w)-n_{42}r_2 f(u)\}/r_1,\\
 n_{43}&=\{\theta(w-1)(w-u)-n_{42}(u-1)\}/(v-1).
 \end{aligned}                                                    \tag{2}
\]
Here
\[
 H_0=\frac{w^2 H(u,w)}{2(2u-1)},\qquad
 H(u,w)=4uw-6u-3w^2+4w .
\]
The split-prime check below proves \(H(u,w)\ne0\) for
all true fixed triples, so (2) has no singular family.
All remaining denominators are nonzero: \(u,w>0\),
\(u\ne2,1/2\), the clocks are pairwise different, and
\(r_1,r_2\ne0\) are actual normalized scored reads.

Let \(I_2(a,b,c)\) denote the quadratic interpolation
from numerical values \(a,b,c\) at \(1,u,v\), evaluated
at \(w\). The last equation of (1) requires
\[
             n_{41}+n_{42}+n_{43}
                         -I_2(0,n_{21},n_{31}+n_{32})=0 .       \tag{3}
\]
The exact numerator identity after substituting (2) is
\[
 -\frac{3(u-w)(v-w)(w-1)(u^2w+u^2-4uw+u+w)}
          {2(u-2)(2u-1)(v-1)H(u,w)}=0.                         \tag{4}
\]
Thus only \(P_*(u,w)=u^2w+u^2-4uw+u+w=0\) is possible
under the actual noncollision guards. A prospective
second gate is not independent: pay the original fifth
primitive with \(Y^4\), replacing \(b\) by \(\bar b\)
modulo the true \(KA\subset L_4\), in the same way as the
fourth seed. Its normalized deviations from \(r y^5/5\)
are also quadratic. The analogous fourth interpolation
residue is exactly
\[
 \frac{2u(u-w)(v-w)(w-1)P_*(u,w)}
           {5(u-1)(u-v)(2u-1)H(u,w)} .                         \tag{5}
\]
Only (4) is used to close this chart.

## 3. Exact domain and replay

At prime 113 the degree-five \(D\) retains its leader and
has all five distinct nonzero roots \(7,21,57,93,107\).
Across all 60 ordered triples of these roots \((a,b,c)\),
evaluate \(H(b/a,c/a),P_*(b/a,c/a)\). Their products are
106 and 112 respectively modulo 113, nonzero. Prime 181
independently gives products 43 and 75 on roots
\(52,81,91,101,130\).
For the lift, choose a prime over 113 in a common
characteristic-zero splitting field of \(D\). Its roots
are integral there because the leading coefficient is a
unit and the polynomial can be made monic, and their
reductions are distinct since the entire reduction is
separable. The normalizing root has unit reduction.
Therefore every actual ordered triple of distinct roots
reduces to one of the tested triples, and a zero of either
rational expression over the original field would reduce
to zero. No reduction of the free parameter \(v\), or
assumption on its integrality or on leading degrees in
\(v\), is needed: its factors in (4) are cleared by literal
physical noncollision before the fixed check.

[replay.py](replay.py) verifies (4), the redundant (5),
and both prime products by exact operations. This excludes
old \(j_3=13\), leaving old \(j_3=14\) in the stated chart.
