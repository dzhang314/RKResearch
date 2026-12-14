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
