# One physical clock suffices up to finite choice in the entire late-surplus two/three chart

**Theorem.** In the real nineteen-stage late-surplus, full-spread
one-adjoint-escape ERK12 chart with head lengths \((2,3)\), the
twelfth physical clock belongs to a fixed finite set of real
algebraic numbers. The possible vectors of all nineteen clocks
have finite fibres over \(c_2\). In particular their semialgebraic
dimension is **at most one**, with no coprimality, activity,
smoothness, or nonvanishing of a specialized eliminant leader
assumed. This says neither that a method exists nor that a fixed
clock vector determines the tableau, and does not change the
unrestricted lower bound.

The [coprime](../erk12-late-surplus-two-three-coprime-one-free-clock/README.md)
and [active shared](../erk12-late-surplus-two-three-active-one-free-clock/README.md)
results leave only an inactive shared root. We prove that the
simultaneous two-distinct-root alternative which would permit its
twelfth clock to leave the finite forward list is impossible.
The large eliminant step uses one finite prime **only after**
exact local valuation bounds have paid the entire putative
characteristic-zero gcd.

## Reduce the question to three genuine equations in \(z,r,t\)

Write \(t=c_3,\ z=c_6/t,\ r=c_8/t,\ x=c_{10}/t,\ y=c_{11}/t\).
The [original twelfth-clock argument](../erk12-late-surplus-two-three-smooth-twelfth/README.md)
shows that an escape from the finite list gives distinct \(x,y\),
both roots of the true clean quadratic \(A_2(z,r,X)\) and the same
undivided cubic marker \(Z_q(z,r,t,X)\) at one actual scale \(t\).
The early residual \(f_r(z,r,t)=0\) is unchanged. This uses the
literal adjacent swap \(A_{11,10}=0\), not a lower-dimensional
sample method. In particular \(a=\operatorname{lc}_X(A_2)\ne0\),
and the discriminant of \(A_2\) is nonzero. Write \(A_2=aX^2+bX+c\)
and \(Z_q=\sum_{i=0}^3Z_iX^i\). Clearing \(a^2\) in the remainder
of the cubic gives the two coefficients
\[
 s_0=a^2Z_0-acZ_2+bcZ_3,\quad
 s_1=a^2Z_1-abZ_2-acZ_3+b^2Z_3 .
\]
Remove their nonzero integer contents and their common factor
\(z-2\), an excluded dirty-clock collision. Their degrees in
\((z,r,t)\) are \((20,11,5),(20,10,5)\). Both vanish together
with \(f_r\) (degrees \((4,4,5)\)).

Let \(P=3z^2-15z+20\) and \(D_5(U)=132U^5-330U^4+
300U^3-120U^2+20U-1\). Write the calibrated affine marker as
\(I+MX\), where
\[
 M=8D_5(zt)-z^2P D_5(2t),\qquad
 I=z^2P(z-2)D_5(2t)-2M.
\]
The actual marker slope is nonzero. Its unique physical root
\(\xi=-tI/M\) is shared with \(F(U)=U D_5(U)\). The root is
inactive, so its forward head vanishes at every clean there.
The clean anchors at \(2,z\) have head values \(-4/3,-z^3P/12\),
both nonzero. Thus neither \(2t\) nor \(zt\) equals \(\xi\).
After excluding \(z=2\), the origin, midpoint and four nonmidpoint
fixed roots therefore give, respectively, a necessary irreducible
polynomial \(Q(z,t)\) of bidegree
\[
                         (4,5),\qquad(3,4),\qquad(12,16).
\]
The replay obtains these as the remaining factors of \(I\),
\(2(-tI)-M\), and the homogenization at \((-tI,M)\) of
\(66U^4-132U^3+84U^2-18U+1\). Its other factors are precisely
the excluded \(z-2\), or midpoint/quartic fixed-root equations
at the two anchors. Nothing is divided by a shared marker value.

## Project the two cubic-remainder coefficients without losing a degree-drop case

The exact padded \(r\)-resultants of \(f_r\) with \(s_0,s_1\)
factor, up to rational constants, as follows:
\[
\begin{aligned}
 R_0&=z^{16}(z-2)^5(z-3)^4(3z-5)^4
       (9z^2-46z+60)^4 H^3 P_0,\\
 R_1&=z^{14}(z-2)^5(z-3)^4(3z-5)^4
       (9z^2-46z+60)^4 H^2 P_1 .
\end{aligned}
\]
Here \(H=\pm\operatorname{lc}_r(f_r)\) after primitive
normalization, of \((z,t)\)-bidegree \((3,5)\), and \(P_0,P_1\)
have bidegrees \((71,55),(73,60)\). The displayed quadratic
in \(z\) has negative discriminant. The real inlet already
has \(z\notin\{0,1,2\}\).
Set aside \(z=3,5/3\) for the exact small-fibre test below.

If \(H=0\), discard only the \(r\)-coefficients divisible by
\(H\) before computing the two resultants again. The truncated
\(r\)-degrees become \(3,10,9\) for \(f_r,s_0,s_1\).
Project each of the resulting necessary equations with \(H\)
in \(t\); the two true univariate degrees are 680 and 660.
Their gcd with \(\operatorname{Res}_t(Q,H)\), for origin, midpoint,
and quartic in order, is proportional to
\[
 z^{10},\qquad z^8(z-1)(3z^2-6z-4),\qquad
 z^{32}(z-1)^3(3z^2-6z-4)^3 .
\]
These implications are valid if any further specialized leader
vanishes, because a common finite root still kills the padded
resultant.

Otherwise \(P_0=P_1=0\). At origin and midpoint compute the
exact \(t\)-resultants \(\operatorname{Res}_t(P_i,Q)\).
Their pairs of degrees and their gcds are
\[
\begin{array}{c|c|l}
 \xi=0 &(575,605)& z^{128}(z-4)^5(z-2)^{25}\\
 \xi=1/2 &(449,472)&z^{96}(z-1)^3(3z^2-6z-4)^3(z-4)^5 .
\end{array}
\]

## Four nonmidpoint roots: certify the full characteristic-zero gcd

For the last \(Q\), let \(U_i=\operatorname{Res}_t(P_i,Q)\).
The bidegree upper bounds on their degrees in \(z\) are
\(71\cdot16+55\cdot12=1796\) and \(73\cdot16+60\cdot12=1888\).
Both are attained already modulo 1009, so neither has lost its
leading coefficient there. Their modular gcd has degree 440 and,
up to a nonzero scalar, is the reduction of
\[
        G=z^{384}(z-1)^{12}(z-4)^{20}(3z^2-6z-4)^{12}.
\]
This modular calculation *alone* would not identify the
characteristic-zero gcd. We prove separately that \(G\) actually
divides both integer resultants over the rationals.

For each irreducible factor \(h\) displayed in \(G\), use the
\(h\)-adic valuation on \(\mathbb Q(z)\). If \(P_i=\sum p_jt^j\)
has degree \(d\), the lower Newton polygon gives its root valuations
\(\alpha\) with horizontal multiplicities \(n_\alpha\). For
\(Q=\sum q_jt^j\) of degree 16 the product formula gives the rigorous
lower bound
\[
 v_h(U_i)\ \ge\ 16v_h(p_d)+
        \sum_\alpha n_\alpha\min_j\{v_h(q_j)+j\alpha\}.
\]
All coefficient valuations here are computed by **exact integer
polynomial division**, not by another finite prime. For
\(h=z,z-1,z-4,3z^2-6z-4\) the bounds are
\[
                         (384,12,20,12),\qquad(392,12,20,12).
\]
Thus the putative gcd already contains \(G\), of degree 440.
Full degrees at the prime give the reverse degree bound by the
modular gcd; the rational gcd is exactly \(G\) up to a scalar.
In particular a hypothetical algebraic root cannot evade this
test by reducing to an excluded clock modulo 1009.

## Exact residual fibres and scope

Combining all three fixed-root cases, the only eligible real
\(z\)'s left are \(3,5/3,4\), or a root of \(3z^2-6z-4\).
For each use the full characteristic-zero field
\(K=\mathbb Q[z]/(h)\) (both real embeddings for the quadratic).
First form the **original** sharing polynomial \(Q(z,t)\) over
\(K\), remove repeated factors and the forbidden \(t=0\), and
work in the resulting finite reduced \(K\)-algebra. Split a factor
whenever an inverse would be a nonunit; do not choose one root
or silently discard a branch. Compute the common \(r\)-gcd of the
original \(f_r,s_0,s_1\). Remove only the forbidden guard factors:
\(r=0,1,2,z\); the zero of the true regular \(D(r)\); the zero
of the original \(\mathcal Q(r)\) (from \(D(r)M_r=-B_*(r)\ne0\));
a zero quadratic leader; or a repeated root of the required
two-distinct-root quadratic. Every resulting \(r\)-gcd is a unit.

Explicitly the scale-algebra dimensions at \(z=3,5/3,4\) and
at the full quadratic place, in that order, are \(5,5,4,5\)
for zero, \(4,4,3,3\) for the midpoint, and \(16,16,12,12\)
for the quartic. At the first two \(z\)'s the \(r\)-gcd before
saturation is linear everywhere and completely forbidden; at the
other two it is already a unit. These are actual characteristic-zero
fibres, not numerical rejections.

The inactive escape alternative is therefore empty. Together
with the other two marker cases, the [finite tail reconstruction](../erk12-late-surplus-two-three-two-free-clocks/README.md)
now proves the theorem for the **entire** late-surplus \((2,3)\)
chart. If desired, the fixed later clean hull uses only the finite
physical clocks at 1,3–12 because stage 2 is dirty. This conclusion
is a scoped mathematical proof plus an exact replay, not a new
unrestricted minimum or a native Lean certificate.
