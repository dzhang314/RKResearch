# The regular precision-five splitting surface

Fix a full-rank aliased six-stage order-five head with six distinct old clocks, no clean nonzero clock, and old quadrature exact through degree five. Consider the regular continuation data with \(L(0)\ne0\) and three fresh clocks. Work in characteristic zero. Let \(P\) be monic on the five nonzero old clocks and \(G\) interpolate their defects in degree at most four. Write \(\alpha=[X^4]G,\ \beta=[X^3]G,\ \chi=[X^2]G\), and let \(S,E\) be the first two elementary symmetric sums of those five clocks. Assume \(R_1=\mathbf b_H^{\mathsf T}C^3\mathbf g\ne0\), \(\alpha\ne0\), and that \(\theta\) is not one of the five nonzero old clocks, where the old first defect numerator on the six old nodes is \(R_1 X(X-\theta)\).

**Reduction to an ordered split family.** Let \(Q\) be the monic fresh cubic and \(\Phi\) the correction numerator on the nine distinct clock sites. Old degree-five precision makes \(\deg\Phi\le2\); regularity at the origin makes \(\Phi(0)=0\). Write \(\Phi=X\phi\) and, on the open chart with \(\deg\phi=1\), \(\phi=p(X-\zeta)\). The converted old weights in the [affine criterion](SUFFIX-OBSTRUCTIONS.md#an-affine-test-for-three-added-rows-at-an-aliased-head) require
\[
         R_1(X-\theta)Q+\phi(G-L)\equiv0\pmod P.
\]
Let \(B=\beta+\alpha S,\ C=\chi-\alpha E\). Subtracting \(p\alpha P\) eliminates the degree-five term. The coefficients of degrees four and three then give \(p=-R_1/(B-\alpha\zeta)\) and \([X^2]Q=\theta+(C-\beta\zeta)/(B-\alpha\zeta)\). Evaluation at \(\zeta\) gives \(Q(\zeta)=p\alpha P(\zeta)/(R_1(\zeta-\theta))\). Conversely those three equations make the remaining polynomial divisible by \(\phi\), and its quotient is the required affine \(L\).

There is a necessary cancellation in these formulas: the old squared defect moment is
\[
 0=\sum_{s\ne0}\frac{R_1(s-\theta)G(s)}{P'(s)}
       =R_1(B-\theta\alpha).
\]
Thus \(B/\alpha=\theta\), not a second independent pole. The three shifted roots \(\zeta-x,\zeta-y,\zeta-z\) have prescribed sum and product
\[
 H=3\zeta+\theta+\frac{C-\beta\zeta}{\alpha(\theta-\zeta)},\qquad
 \eta=\frac{P(\zeta)}{(\zeta-\theta)^2}.
\]
This describes both directions of the affine criterion on its regular open set. Those guards do not remove the generic point: off the old sites and the pole, varying the coefficient of \(X\) in \(Q\) at fixed sum and fixed \(Q(\zeta)\) avoids any fixed old clock and repeated roots. If \(\theta\ne0\), that coefficient also varies \(L(0)\) nontrivially; if \(\theta=0\), then \(L(0)=G(0)+\alpha P(0)/\zeta\) is not identically zero. The nonzero old and fresh weight denominators then follow from the congruence and \(Q(\zeta)\ne0\).

**The surface is not rationally parametrizable.** Scale the three shifted roots by \(\zeta-\theta\). Their new sum and product are
\[
 h=(3\zeta+\theta)(\zeta-\theta)+\frac{\beta\zeta-C}{\alpha},
                       \qquad p_3=(\zeta-\theta)P(\zeta).
\]
The ordered splitting surface is birational over the base to the plane cubic \(UV(hT-U-V)=p_3T^3\). On \(U\ne0\), with \(p_3\ne0\), the coordinates \(x_E=-p_3T/U,\ y_E=p_3V/U\) put it in the form
\[
                        y_E^2+h x_E y_E+p_3 y_E=x_E^3 .
\]
Here \(h\) is quadratic with leading coefficient \(3\) and \(p_3\) is monic sextic with six distinct roots. Its discriminant and fourth invariant are
\[
                    \Delta=p_3^3(h^3-27p_3),\qquad
                    c_4=h(h^3-24p_3).
\]
The generic fiber is smooth: \(h^3=27p_3\) cannot be a polynomial identity because \(p_3\) has simple zeros. The Weierstrass equation has line bundle \(\mathcal O_{\mathbf P^1}(2)\), and is minimal at every place. At a simple root of \(p_3\), the local discriminant order is three or four. Elsewhere a discriminant zero with \(p_3\) a unit has \(c_4\) a unit. At infinity, in coordinate \(w=1/\zeta\), the scaled coefficients \(w^2h(1/w),w^6p_3(1/w)\) take values \(3,1\), giving \(c_4=9\) there. Hence the displayed discriminant is the minimal one as a section of \(\mathcal O(24)\). The canonical bundle formula for a minimal elliptic surface with section gives geometric genus \(p_g=1\); see [Schütt and Shioda, *Elliptic Surfaces*, Theorem 6.8](https://arxiv.org/abs/0907.0298). Thus this surface is not unirational in characteristic zero. In particular the regular ordered data cannot have a dominant parametrization by rational functions of free rational parameters. This does **not** rule out rational continuations, rational curves on the surface, parametrization of unordered cubic coefficients, or other affine-weight charts. In particular the case of constant \(\phi\) is outside the finite-\(\zeta\) model.

**Exact control.** With clocks \((0,1/3,1/2,6/5,7/5,1)\) and defects \((0,-1/18,41/160,-591/550,-49/25,-17/44)\), the [exact control checker](verify-six-clock-splitting-surface.py) verifies all 17 rooted conditions, old degree-five quadrature and ranks \(3,6\) of the defect and actual spaces. Here \(\alpha=-405/352,\ \beta=3801/704,\ C=-2357/704,\ \theta=-7/27\). At \(\zeta=0\), \(H=-21703/1890,\ \eta=-729/175\), and \(H^3-27\eta=-9463207437487/6751269000\ne0\). The root map from a first shifted root \(v\) to the residual cubic's linear coefficient is \(-v^2+Hv+\eta/v\). Its three finite critical points are simple, as \(2v^3-Hv^2+\eta\) has no shared derivative root under those guards; they cannot share a critical value in a degree-three map. Infinity supplies the fourth simple critical value. In this control \(h=(21870\zeta^2-30429\zeta-21703)/7290\), and \(h^3-27p_3\) has degree four, so the minimal discriminant has order two at infinity.

The strict rows after the first are

~~~text
(1/3)
(-103/160, 183/160)
(50629/33990, 14261/11330, -2392/1545)
(801/515, 347913/66950, -13648/2575, -693/13390)
(10303/12978, 180575/1237236, 0, 10825/112476, -25/693)
~~~

with output weights
~~~text
(55/504, 81/208, 40/189, -1375/6552, 125/3024, 11/24).
~~~
Run `python -B verify-six-clock-splitting-surface.py` in this directory (SymPy). This checks the example, not the general geometric proof.

### From a boundary conic to three fresh rational clocks

Use the preceding regular precision-five chart, with scaled root sum \(h\) and product \(p_3=(\zeta-\theta)P(\zeta)\). This chart need not be unirational, but one boundary curve can produce rational points in its interior.

Fix an old nonzero clock \(s\) and introduce
\[
 U_s\coloneqq(\zeta-\theta)(\zeta-s),\qquad
 F_s\coloneqq P(\zeta)/(\zeta-s),\qquad
 D_s\coloneqq(h-U_s)^2-4F_s .
\]
First fix one *formal* new clock to \(s\), without requiring that this be a physical continuation. The other two scaled roots then have sum \(h-U_s\) and product \(F_s\). The discriminant \(D_s\) has degree at most two: \(h-U_s\) has top coefficients \(2,s-S\), while \(F_s\) has top coefficients \(1,s-S\). At any other old nonzero clock \(F_s=0\), so the conic \(d^2=D_s(\zeta)\) has a rational point.

At least one of the four other old clocks has \(D_s\ne0\), since \(D_s\) is a nonzero polynomial of degree at most two (otherwise the squarefree quartic \(F_s\) would be a square). The conic therefore has a smooth rational point. If reducible, the component through that point is a rational line; otherwise the conic is rational.

Define the second quadratic
\begin{equation}
  E_s\coloneqq U_s(h-2U_s)-F_s .
\end{equation}
The degree-four and degree-three terms cancel, and \(E_s(s)=-F_s(s)\ne0\).

**Sufficient guard.** Reduce \(D_s/E_s\) to lowest terms. If its numerator or denominator has a finite root away from the zeros of \(\zeta p_3\), the conic gives infinitely many genuine three-fresh rational continuations. This needs no simplicity assumption on that root. It does not parametrize the whole splitting surface.

On the conic take \(u=U_s,\ v=(h-U_s+d)/2,\ w=(h-U_s-d)/2\). These are the scaled root coordinates of a Tate point \(x=-F_s,\ y=F_s v\). Double it by a tangent: put \(m=(3x^2-hy)/(2y+hx+p_3)\), \(n=y-mx\), and take
\[
        x_2=m^2+hm-2x,\qquad y_2=-(m+h)x_2-n-p_3 .
\]
The addition rule follows by substituting \(y=mx+n\) into the Tate equation and reflecting the third intersection. Recover all three scaled roots, not just the first, by
\[
       u_2=-p_3/x_2,\qquad v_2=y_2u_2/p_3,\qquad w_2=h-u_2-v_2.
\]
Thus a rational conic point gives three rational clocks after the inverse scaling. In terms of \(u=U_s\), the first scaled coordinate is
\[
                   u_2=\frac{uD_s}{E_s}.
\]
For instance, the tangent slope is \((3F_s-hv)/(v-w)\), and substitution gives this formula.

At a guarded root, \(u\) and \(p_3\) are nonzero. If \(u_2\) has a zero there, \(p_3/u_2\) gives a pole in the middle symmetric coefficient \(B_2=u_2(h-u_2)+p_3/u_2\). If \(u_2\) has a pole there, \(-u_2^2\) gives the pole instead, with no cancellation. If an old clock \(a\) were identically a root, that coefficient would instead be \(U_a(h-U_a)+p_3/U_a\), which is polynomial for an old nonzero \(a\) and has no finite pole except possibly at zero for \(a=0\). The pole also prevents the cubic discriminant from vanishing identically: its term \(-4B_2^3\) has strictly lowest order at that finite place. Thus all three new clocks are distinct and fresh outside finitely many conic parameters.

The same pole rules out \(L(0)\equiv0\) when \(\theta\ne0\): the coefficient of \(B_2\) in the reconstructed \(L(0)\) is \(-\alpha\theta/(\zeta-\theta)\), nonzero and regular at the guarded root, while the rest is regular there. When \(\theta=0\), the earlier formula \(L(0)=G(0)+\alpha P(0)/\zeta\) applies. For generic conic parameters the nonzero old clocks are off \(\phi\)'s zero and satisfy the old affine weight identities without poles because \(Q\) has no old zeros. The old origin weight stays fixed. The three fresh weights are also nonzero: their correction numerator is \(X\phi\), and no fresh clock is zero or \(\zeta\). The signed quadrature and affine criterion then construct the three actual rows. The old simple-root guard is a special case: \(D_s=(h-3U_s)^2+4E_s\), so at an old guarded root of \(D_s\) the denominator is nonzero. Failure of the pole guard does not exclude a continuation.

**Existing control.** In the six-distinct control of the splitting-surface calculation, take \(s=1/3\). Then
\[
 D_s=-(1013600871\zeta^2-2071743642\zeta-265507153)/53144100,
\]
which is squarefree and coprime to \(\zeta p_3(h-3U_s)\). At \(\zeta_0=1/2\), choose \(d_0=h-U_s\); the horizontal line \(d=d_0\) gives the second base value \(\zeta=4293397/2780798\). Using that point and the tangent formulas above, the exact rational reconstruction checks the affine old weights, all six quadrature moments, three distinct fresh clocks, and nonzero new weights. Evaluation on the physical tableau passes all 17 head and 37 extended rooted conditions, and the seventh-order bush fails. The same head, not a new independently chosen fixture, therefore has a rational exact-order-six continuation in the regular all-fresh chart.
