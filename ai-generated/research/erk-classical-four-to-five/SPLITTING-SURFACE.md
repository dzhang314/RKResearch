# Six distinct old clocks: rational order-six extensions

The fixed-prefix minimum is nine for the full-rank aliased class over
\(\mathbb Q\), whether or not the old quadrature integrates degree five.
The regular case also has a stronger three-fresh-clock construction,
despite the geometry of its ordered splitting surface.

## The regular precision-five splitting surface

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

## Rational continuations whenever the old quadrature integrates degree five

**Theorem.** Let a rational six-stage explicit order-five head have an alias through order four, full numeric rank six through that order, six distinct clocks, and no clean nonzero clock. If its old quadrature integrates degree five, it has infinitely many rational order-six continuations by three rows with three distinct fresh clocks. The minimum is nine, and their order is exactly six. In the regular chart \(R_1\alpha\ne0\) one may in addition require \(L(0)\ne0\). Neither \(R_1\ne0\) nor squarefreeness of \((X-\theta)P(X)\) is a hypothesis of the theorem.

The [prefix-null test](SUFFIX-OBSTRUCTIONS.md#a-prefix-null-test-that-forces-a-longer-sequential-suffix) gives the lower bound \(s\ge q+3\) for an order-\(q\) extension, so it supplies both minimality and failure at order seven. It remains to construct the affine weights.

**Common identity.** Let \(P\) be monic on the five nonzero sites, \(N=XP\), and \(G=\alpha X^4+\beta X^3+\chi X^2+\cdots\) interpolate their defects. At each old clock \(s\), the first defect weight \(m_s=b_s g_s\) satisfies \(m_sN'(s)=s(R_1s+\lambda)\) by its three zero moments and the zero origin defect, where \(R_1=\sum b_s s^3g_s\). These two coefficients cannot both vanish, since otherwise the only active clock could be zero. The squared-defect moment gives
\[
  R_1(\beta+\alpha S)+\lambda\alpha=0,
\]
where \(S,E\) are the first two elementary symmetric sums on \(P\). For split monic \(Q\) on three fresh distinct clocks, correct the old weights (extended by zero) by \(\Phi(t)/(NQ)'(t)\) at each of the nine sites. For \(\deg\Phi\le2\), quadrature through degree five is preserved. It suffices that
\[
 \Phi(G-L)+X(R_1X+\lambda)Q\equiv0\pmod P,\qquad \Phi(0)L(0)=0,
\]
with \(L\) affine and \(\Phi\) nonzero at the three new sites. Indeed these are exactly [(AF1)](SUFFIX-OBSTRUCTIONS.md#an-affine-test-for-three-added-rows-at-an-aliased-head) after clearing denominators and nonvanishing of the new weights. This checks even dormant old clocks without dividing by \(g_s-L(s)\).

**Regular branch.** Suppose \(R_1\alpha\ne0\), and put \(\theta=-\lambda/R_1\), \(\lambda_z=z-\theta\), \(c=R_1/(\alpha\lambda_z)\). Seek
\[
 R_1(X-\theta)Q+c(X-z)(G-L)=c\alpha P,\qquad \Phi=cX(X-z).
\]
For scaled roots \(u_i=\lambda_z(z-x_i)\) this is equivalent to
\[
 \sum u_i=h=(3z+\theta)\lambda_z+(\beta z-\chi+\alpha E)/\alpha,
 \qquad \prod u_i=p=\lambda_z P(z).
\]
Indeed the top three coefficients agree by the squared moment and the sum; the product is evaluation at \(z\), so division by \(c(X-z)\) gives an affine \(L\). No step needs \(\theta\) off the old sites.

Choose a nonzero old \(a\ne\theta\) with \(h(a)\ne0\) (at least four candidates and \(h\) quadratic). For any nonzero old \(s\ne a,\theta\), set
\[
 U=\lambda_z(z-s),\qquad F=P(z)/(z-s),\qquad D=(h-U)^2-4F.
\]
At \(a\), the at least three values \(U(a)\) are distinct and nonzero. Choose \(s\) to avoid \(h(a),h(a)/2\). The degree of \(D\) is at most two because \(h-U=2z^2+(s-S)z+\cdots\) and \(F=z^4+(s-S)z^3+\cdots\). The conic \(d^2=D\) has a smooth rational point at \(z=a,d=h(a)-U(a)\ne0\). Its component there is rational with nonconstant \(z\), even if the conic splits. The triple \((U,(h-U+d)/2,(h-U-d)/2)\) satisfies the desired sum and product, and specializes to \((v,w,0)\) with \(v,w\ne0,\ v\ne w,\ v+w\ne0\).

For any triple of distinct entries iterate
\[
 T_i=-\frac{u_i(u_j-u_k)^2}{(u_i-u_j)(u_i-u_k)}.
\]
The product is unchanged by cancellation of the squared Vandermonde and its sign. For the sum, the numerator is the value at \(u_i\) of \(-X(h-X)^2+4p\), with remainder of quadratic coefficient \(h\) modulo \(\prod(X-u_i)\). Lagrange interpolation gives \(\sum T_i=h\). At the chosen rational point this sends \((v,w,0)\) to \((-w^2/(v-w),v^2/(v-w),0)\), hence \(r=-v/w\) to \(r^{-2}\). Since \(r\in\mathbb Q^\times\setminus\{\pm1\}\), all iterates are defined and have distinct entries there. The absolute value of any nonzero prime valuation of \(r\) doubles at each iteration, so the ratios never repeat even modulo inversion. Thus infinitely many unordered triples occur over the conic function field, with infinitely many distinct middle symmetric coefficients \(B\).

A prescribed old clock \(b\), including zero, can force at most one \(B\) since the monic cubic with sum \(h\), product \(p\) must then have root \(\lambda_z(z-b)\ne0\) as a function. Also
\[
 L(0)=G(0)+\alpha P(0)/z+\alpha\theta\lambda_z Q(0)/z.
\]
Its coefficient of \(B\) is \(-\alpha\theta/\lambda_z\), or if \(\theta=0\) the expression is a nonzero rational function of \(z\). Therefore among even the first eight iterates counting the initial triple, one avoids every old site and has \(L(0)\ne0\) generically. Exclude finitely many conic parameters for poles, collisions, zeros of \(\Phi\) on the new clocks (impossible generically since \(p\ne0\) and zero is old), or vanishing denominators. There remain infinitely many rational choices. A fixed \(Q\) permits only finitely many \(z\) since \((z-\theta)^2Q(z)=P(z)\) cannot be an identity with \(P\) squarefree.

**When \(R_1=0\).** Then \(\lambda\ne0\), \(\alpha=0\), and \(\deg G=3\): otherwise \(\int X^jG=0\) for \(j=1,2,3\) by precision five, impossible by positivity of \(\int XG^2\). Take generic rational roots \(x,y,z\) with \(x+y+z=-\chi/\beta\). Then \(L=G-\beta Q\) is affine and \(\Phi=-\lambda X/\beta\) gives the common identity exactly. Avoiding old sites and collisions suffices.

**When \(R_1\ne0,\ \alpha=0\).** The squared moment forces a quadratic
profile. The [quadratic construction below](#quadratic-profiles)
works without the degree-five precision assumption and applies here.

The conic iteration replaces the earlier [sufficient pole test](https://github.com/dzhang314/RKResearch/blob/f0871efb059b7f9e3b51f03ef555a6d65a66d055/ai-generated/research/erk-classical-four-to-five/SPLITTING-SURFACE.md#from-a-boundary-conic-to-three-fresh-rational-clocks). It does not parametrize the whole splitting surface. This is a written proof, not a Lean certificate.

**Existing control.** In the six-distinct control of the splitting-surface calculation, take \(s=1/3\). Then
\[
 D_s=-(1013600871\zeta^2-2071743642\zeta-265507153)/53144100,
\]
which is squarefree and coprime to \(\zeta p_3(h-3U_s)\). At \(\zeta_0=1/2\), choose \(d_0=h-U_s\); the horizontal line \(d=d_0\) gives the second base value \(\zeta=4293397/2780798\). Using that point and the tangent formulas in the historical pole-test proof, the exact rational reconstruction checks the affine old weights, all six quadrature moments, three distinct fresh clocks, and nonzero new weights. Evaluation on the physical tableau passes all 17 head and 37 extended rooted conditions, and the seventh-order bush fails. The same head, not a new independently chosen fixture, therefore has a rational exact-order-six continuation in the regular all-fresh chart.

## Rational continuations without degree-five quadrature

**Theorem.** Let a rational six-stage explicit order-five head have an alias through order four, full numeric rank six through that order, six distinct clocks, and no clean nonzero clock. If \(R_0=\sum b_s s^5-1/6\ne0\), it admits infinitely many rational continuations of exact order six by three rows. These can reuse old clocks. The minimum is nine, and exactness follows from the [prefix-null test](SUFFIX-OBSTRUCTIONS.md#a-prefix-null-test-that-forces-a-longer-sequential-suffix), which would require ten stages at order seven. Use the [affine test](SUFFIX-OBSTRUCTIONS.md#an-affine-test-for-three-added-rows-at-an-aliased-head); the following argument need only make (AF1) and quadrature hold with three distinct nonzero-weight new sites.

Use the same polynomials and old moment identities as above. Put \(m=(R_1X+\lambda)/R_0\) and \(r=R_1/R_0\).

**One construction for cubic and quartic profiles.** Suppose \(\deg G\ge3\). For two numbers \(a,b\), set
\[
 H=(X-a)(X-b),\qquad D=\alpha(X+S-a-b)+\beta.
\]
The degree-six and degree-five coefficients of \(HG-DP\) cancel. We require its degree-four coefficient to equal \(r\).

* For a cubic, \(R_1=0\) by the squared moment and \(m\) is a nonzero constant. The requirement is \(a+b=S+\chi/\beta\).
* For a quartic, \(R_1\ne0\) by the same moment. Put \(\theta=-\lambda/R_1\), so \(\beta+\alpha S=\alpha\theta\), \(m=r(X-\theta)\), and \(D=\alpha(X+\theta-a-b)\). The requirement is
\[
       (a-\theta)(b-\theta)=\rho,\qquad
       \rho=(r-\chi+\alpha E+\theta\beta)/\alpha .
\]

First take the cubic or a quartic with \(\rho\ne0\). Choose any nonzero old \(a\) with \(m(a)\ne0\); the requirement fixes \(b\) rationally, and \(m,D\) are nonzero at both \(a,b\). Put
\[
 J=\gcd(P,H),\quad k=\deg J,\quad F=P/J,\quad U=H/J.
\]
Recycle the roots of \(J\), so \(k=1\) or \(2\), including \(k=1\) if \(a=b\). Seek a monic \(q\) on \(3-k\) fresh clocks and affine \(L\) satisfying
\[
                       U(G-L)-DF=mq.                           \tag{I}
\]
Indeed \(UG-DF-mq\) already has degree at most \(3-k\) by the high coefficients just matched. For \(k=2\), \(U=1\): use any generic monic linear \(q\). For \(k=1\), \(U=X-b\): choose split monic quadratic \(q\) with
\[
                    q(b)=-D(b)F(b)/m(b)\ne0.
\]
The value is nonzero because \(P\) is squarefree and \(J\) has removed every common site. The two offsets from \(b\) can have any prescribed nonzero product, avoiding old clocks and collisions generically. In either case division by \(U\) gives an affine \(L\). Differences of admissible \(q\)'s are multiples \(\tau U\) with infinitely many rational \(\tau\); \(L\) then changes by \(-\tau m\). Thus one may avoid \(g_s=L(s)\) at every recycled clock.

Correct the old totals on \(Nq\) by numerator \(\Phi=-R_0XU\) by the same barycentric identity, namely add \(\Phi(t)/(Nq)'(t)\) at each site, taking zero baseline at fresh clocks. Its degree is \(3-k\) with leading coefficient \(-R_0\), so the \(9-k\) nodes give signed degree-five quadrature. The origin is unchanged. At nonzero old sites the correction is \(-R_0U(s)/(P'(s)q(s))\), and \(b_sg_s=R_0m(s)/P'(s)\). Hence (I) gives (AF1) at every untouched old clock. At each recycled clock \(s\), give the old stage its (AF1) weight. The new stage receives
\[
 \frac{b_sg_s}{g_s-L(s)}
   -\frac{R_0U(s)}{P'(s)q(s)}
 =-\frac{R_0D(s)F(s)}{P'(s)q(s)(g_s-L(s))}\ne0.
\]
Fresh weights are nonzero because \(q,U\) have no common root. This proves the assertion in these cases.

**The quartic with \(\rho=0\).** Put \(W=(X-\theta)G-\alpha P\), cubic with leading coefficient \(r\). In fact \(P(\theta)\ne0\): otherwise \(W/(X-\theta)\) is quadratic with leading coefficient \(r\) and agrees with \(g_s\) at every active nonzero site since the dirty site \(\theta\) would be dormant. For this quadratic \(V\), the old marked moments give \(\int_0^1 X^jV=0\) for \(j=1,2,3\), the last by \(R_1-rR_0=0\). This contradicts \(\int_0^1 XV^2>0\).

Choose split monic cubic \(q\) with \(q(\theta)=W(\theta)/r\ne0\), again by a fixed product of offsets, and take \(L=(W-rq)/(X-\theta)\), affine by cancellation. This gives (I) with \(J=1,\ F=P,\ U=(X-\theta)^2,\ D=\alpha(X-\theta)\). The same correction works, now with all three clocks fresh.

### Quadratic profiles

This part also works with \(R_0=0\). If \(\deg G\le2\), the two marked equations \(\int_0^1 XG=\int_0^1 X^2G=0\) give \(G=g_2(X^2-6X/5+3/10)\), \(g_2\ne0\). Put \(K=R_1-R_0g_2=\int_0^1 X^3G=g_2/600\ne0\). Take free rational \(a\), \(b=3/(10a)\) and \(L=g_2(a+b-6/5)X\). Use the [two-value cubic split](SUFFIX-OBSTRUCTIONS.md#a-split-from-two-polynomial-values-in-the-quadratic-case) with
\[
 U=\frac{KP(a)}{a(R_1a+\lambda)},\qquad
 V=\frac{KP(b)}{b(R_1b+\lambda)},\qquad \delta=a-b.
\]
For the resulting split monic cubic \(q\) with these values at \(a,b\), the identity
\[
                    \Phi(G-L)+X(R_1X+\lambda)q=KP
\]
defines polynomial \(\Phi\) by division by \(g_2(X-a)(X-b)\). It has degree at most three with cubic coefficient \(-R_0\), giving precisely the needed correction on \(Nq\). The identity pays (AF1) on nonzero old nodes, \(L(0)=0\) frees the origin, and \(\Phi\) is nonzero at any fresh root by the right-hand side.

For clarity, the three clock functions are
\[
 b+\frac{V(U+\delta^3)}{\delta^2(U+V)},\qquad
 b+\frac{\delta(U+V)}{V-\delta^3},\qquad
 b-\frac{\delta(V-\delta^3)}{U+\delta^3}.
\]
As \(a\to\infty\), \(V=O(a^2)\). The first is bounded and nonconstant: when \(a=b=\sqrt{3/10}\), \(U=V\) is finite nonzero since the old clocks and any root of \(R_1X+\lambda\) are rational, so the first expression has a double pole there. If \(R_1\ne0\), \(U\sim\kappa a^3,\ \kappa=K/R_1\ne0\). The last two have leading terms \(-\kappa a,a/(\kappa+1)\), distinct over \(\mathbb Q\), unless \(\kappa=-1\) when the last has pole order at least two. The denominator \(U+\delta^3\) is not identically zero by evaluation at \(a=b\). If \(R_1=0\), \(U\sim(K/\lambda)a^4,\ V=O(a)\); the first tends to zero, the second grows quadratically, and the third tends to \(\lambda/K\ne0\). This third function is nonconstant, taking distinct values at \(a=b=\pm\sqrt{3/10}\). These specializations check identities only. Generic rational choices avoid all denominators, old sites and collisions.

The [exact checker](verify-six-clock-splitting-surface.py) also constructs a head with old clocks \((0,1/4,1/3,1/2,33/40,1)\) and \(R_0=-43/28800\). It recycles \(1/4\) and appends two fresh clocks, checks all 37 rooted equations, and finds a nonzero seventh-order bush defect. The general proof is written, not formalized in Lean.
