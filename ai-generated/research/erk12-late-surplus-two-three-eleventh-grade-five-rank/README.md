# The first eleven physical stages already have full rank at grade five

**Theorem.** In the real nineteen-stage aligned ERK12 late-surplus full-spread chart with head lengths \((2,3)\), the genuine grade-five [charge](../erk12-late-surplus-two-layer-q-first-both-fits-regular/README.md#2-use-the-fifth-independent-seventh-grade-direction) \(\mathbf g\) that is zero on the first ten physical stages has \(g_{11}\ne0\). Consequently the restriction to the first eleven coordinates of the span \(E_5\) of Butcher weight vectors through grade five has dimension **eleven**. This holds in the original numbering and whether \(A_{11,10}\) vanishes or not. Grade five means rooted trees of order at most six. There is no new unrestricted stage lower bound here.

If \(A_{11,10}\ne0\), the [nonzero primitive at the next two clean stages](../erk12-late-surplus-two-three-forward-barycentric-block/README.md#the-first-two-rows-after-the-seven-early-interpolation-knots) already gives \(g_{11}\ne0\). The issue is the opposite case: when 10 and 11 have the same available donors, the charge chosen to vanish at 10 might also appear to vanish at 11.

## Equality of the two measured charges is one equation on the old inlet

Write \(t=c_3,\ z=c_6/t,\ r=c_8/t,\ x=c_{10}/t,\ y=c_{11}/t\). When \(A_{11,10}=0\), swap 10 and 11. Their distinct abscissae \(x,y\) both pass the genuine tenth-row equations \(A_2=Z_q=0\). Thus \(A_2=aX^2+bX+c\) has degree two with \(a\ne0\), and \(A_2\mid Z_q\). Both tenth-stage regular fits apply, in particular \(D(j)E(j)\ne0\) for \(j=x,y\), and the [original inlet](../erk12-late-surplus-two-three-inlet-grid-dispatch/README.md#1-the-original-coefficient-connecting-stages-10-and-11) satisfies \(f_r=s_0=s_1=0\). Here \(f_r\) is the undivided old raw-scale equation, and \(s_0,s_1\) are the two coefficients of \(a^2Z_q\bmod A_2\) with contents and a nonzero factor \(z-2\) removed. They are not new conditions chosen from an unrelated branch.

Using the [standard regular-inlet formulas](../erk12-late-surplus-two-layer-q-first-both-fits-regular/README.md), \(M_j=-B_*(j)/D(j)\) at each of these two original tenth-row solutions. The coefficients that annihilate each in the construction of the charge therefore satisfy
\[
 \delta_j-5\tau
    =\frac{D(j)P_*(j)+\tau B_*(j)}{D(j)E(j)},\qquad
 g_{11}=E(y)(\delta_y-\delta_x).                                  \tag{1}
\]
Specifically the clean read for the charge adjusted at \(x\) is \(P_*(j)-\tau(M_j-5E(j))-\delta_x E(j)\). This explains the second equality and why it suffices to compare \(\delta_x,\delta_y\). \(P_*=-KK'-5C_*E_r\) uses the normalized inlet variable. The relevant parameter divisors \(3z^2-15z+20,D(r),M_r\) are nonzero. In (1) no abscissa, measurement, or free coefficient is set equal to a special value.

Write the reduced right-hand rational function in the first equality of (1) as \(G(X)/H(X)\). The original nonzero denominators ensure that its reductions are valid at both \(x,y\). The numerator and denominator have degrees \((9,5,2)\) in \((z,r,X)\). If \(G=G_0+G_1X+G_2'X^2\), its remainder after multiplying by \(a\) is \((aG_0-cG_2')+(aG_1-bG_2')X\), and likewise for \(H\). Equality of the rational function at two distinct roots forces the determinant of these two coefficient pairs to vanish. Its characteristic-zero factors, up to content, have bidegrees and multiplicities
\[
                 (3,2)^2,\quad(8,2),\quad(8,4),\quad(11,7).       \tag{2}
\]
The first is the numerator of the original \(\mathcal Q(r)\), nonzero since \(D(r)M_r=-B_*(r)\ne0\) and \(B_*(r)\) differs from \(\mathcal Q(r)\) only by nonzero clock factors. The second is precisely the [excluded formal-root component](../erk12-late-surplus-two-three-formal-root-exclusion/README.md). The third is the primitive part of \(a\); it is nonzero because there really are two different tenth roots. Only the last, denoted \(G_{11,7}(z,r)\), needs an elimination.

## Remove every factor of the original projection

The true inlet is on \(M_{135}(z,r)=0\). Its \(r\)-resultant against \(G_{11,7}\) has degree 1725 in \(z\). The complete primitive factorization, up to sign, is
\[
 \begin{split}
 &z^{293}(z-1)^{12}(z-2)^{210}(z-3)^{105}(z-4)^{13}(3z-5)^{60}\\
 &\quad (3z^2-15z+20)^{70}(9z^2-46z+60)^{105}
                   H_2^{12}H_3^{30}H_7^5H_{533}.                 \tag{3}
 \end{split}
\]
Here \(H_2=3z^2-6z-4,\ H_3=9z^3-39z^2+50z-12\), and \(H_7=18z^7-159z^6+320z^5+1223z^4-7174z^3+14060z^2-12400z+4000\). Each \(H_j\) is irreducible of the stated degree. The replay constructs (2) and (3) from the original polynomial identities, recomputes the factors over the integers and multiplies everything back. \(0,1,2\) are forbidden physical clock coincidences; \(3,4,5/3\) are [already excluded](../erk12-late-surplus-two-three-nodal-moment-obstruction/README.md). Both explicit quadratics preceding \(H_2\) have negative discriminant.

* **\(H_2\).** Work in the full field \(\mathbb Q[z]/(H_2)\). The actual \(r\)-gcd of \(G_{11,7}\) and \(M_{135}\) is a squarefree cubic. In the resulting three-dimensional reduced \(r\)-algebra the original \(t\)-gcd of \(f_r,s_0,s_1\) is precisely \(t^2\) on every component. The arithmetic splits a factor when inversion would require a zero divisor; nothing is projected away. The original scale is nonzero, so neither real embedding contributes a solution.
* **\(H_3\).** The \(r\)-gcd in the full cubic field is exactly \((r-1)^2\); \(r=1\) is a forbidden old clock.
* **\(H_7,H_{533}\).** At the simple places \(z=11,75\bmod101\), respectively, each defining polynomial retains full degree. The two original \(r\)-polynomials have degrees 7 and 85 with unit leaders and linear gcd, forcing \(r=54,15\) in the residue field, respectively. In both cases, all three original equations \(f_r,s_0,s_1\) retain degree **five in the unassigned scale \(t\)** and have gcd one. A hypothetical extension of the valuation would have integral \(r\) and then integral \(t\), by these unit leaders. This proves the exclusions for the entire number fields, not just two reduced sample tableaux.

Thus (1) cannot vanish in the same-donor case, proving the nonzero charge in every original layout.

## From the nonzero eleventh entry to full prefix rank

The old grade-five columns already distinguish the first ten physical coordinates. The quadratic discrepancy supported at stage 2 on this prefix supplies that coordinate; scalar degree-five polynomials interpolate the six distinct normalized labels \(0,1,2,z,r,x\) on the other nine positions. The three true columns \(V,XV,X^2V\) separate the three dirty/clean pairs at \(2,z,r\): the three contrasts are nonzero and their three normalized clock values form a Vandermonde matrix. Now \(\mathbf g\) is zero on all ten and nonzero at 11, giving the eleventh independent restriction.

A useful seventh-grade consequence is **prefix detection**, not a new global rank theorem. The five dirty indicators and four known independent clean probes have rank nine through 10. When \(A_{11,10}\ne0\), the original commutator of \(\mathbf u_E\) gives a further pure seventh-grade column zero on 10 with nonzero entry 11. If \(A_{11,10}=0,\ A_{12,11}\ne0\), the commutator of \(\mathbf g\) vanishes through 11 and has entry \((y-c_{12}/t)(A_{12,11}/t)g_{11}\ne0\) at 12. If \(A_{11,10}=A_{12,11}=0\), the [three-stage classification](../erk12-late-surplus-two-three-forward-barycentric-block/README.md#which-three-stage-patterns-can-still-occur) forces \(A_{12,10}\ne0\); interchanging 11 and 12 gives the previous nonzero-coefficient argument and leaves the twelve-coordinate restriction unchanged. Hence the restrictions to the first **twelve** detect the full \(F_7\). The global rank \(\dim F_7=10,\ \dim E_7=16\) was [already known](../erk12-nineteen-late-surplus-three-adjoint-forced-seventh/README.md).

Run `PYTHONDONTWRITEBYTECODE=1 python3 check.py` with SymPy and python-flint. The cold execution took 57.119 seconds. This is a proof with exact arithmetic replay, not a new unrestricted bound or a native Lean theorem.
