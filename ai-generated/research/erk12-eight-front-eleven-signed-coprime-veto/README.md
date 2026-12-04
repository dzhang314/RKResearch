# Eleven live suffix rows: the coprime signed branch is impossible at distinct clocks

This concerns the scaled eight-row Cash–Karp inlet with all eleven suffix rows live, and the fourteen nonrough clocks pairwise distinct. The weights can have either sign. The packet excludes the case where two concrete output interpolation polynomials are relatively prime. It does not exclude the common-factor case, repeated clocks, or an arbitrary 19-stage method.

Use the normalized profiles and original marked equations from the previous packets. Let \(E\) be the size-six chain-minus-bush difference and \(\Delta\) any size-seven branch difference. The nonzero active size-five defect is required: exact size-five branches were already excluded at distinct clocks. On the eleven active nodes with polynomial \(N_{11}\), use the seven and six linear marked equations to write
\[
 b_i E_i=\frac{u(c_i)}{N_{11}'(c_i)},\qquad
 b_i\Delta_i=\frac{v(c_i)}{N_{11}'(c_i)},\qquad
 0\ne u,\quad \deg u\le3,\quad\deg v\le4.
\tag{1}
\]
The two true squared-tree equations make the interpolant \(W\) of \(uE\) on the active clocks have degree at most eight. The hypothesis is \(\gcd(u,W)=1\). In particular \(u\) has no active zero, since \(W=uE\) there. The true mixed equation is
\[
 \sum_i b_i E_i\Delta_i
 =\sum_i\frac{v(c_i)W(c_i)}{u(c_i)N_{11}'(c_i)}=0.
\tag{2}
\]
We also use \(b_iW(c_i)=u(c_i)^2/N_{11}'(c_i)\). For example if \(\deg u\le2\) and \(\deg W\le6\), this implies \(\int W X^j=0\) for \(j=0,\ldots,5\) by exact degree-eleven scalar quadrature and the barycentric sum, so \(W\) is a nonzero multiple of \(P_6\).

## Adjoint interpolation

Use the first adjoint difference if it is nonzero; its numerator \(p\) has degree at most two on the fourteen retained clocks. Otherwise the terminal clock is one, and the second adjoint difference is nonzero at the penultimate clock, with coefficient \(b_a(1-a)^2/2\). It has a numerator \(p\) of degree at most two on the thirteen retained clocks excluding the terminal. In both cases \(p\ne0\). Let \(U_E,U_\Delta\) be the interpolants of \(pE,p\Delta\) on the applicable retained clocks. Their degrees are at most seven and eight, by the actual marked adjoint conditions.

At every retained active node \(uU_E=pW\) and \(uU_\Delta=vU_E\). The first polynomial difference has degree at most ten. It vanishes identically for the first adjoint (eleven active zeros). For the second adjoint, with polynomial \(L_{10}\) of the ten nonterminal active clocks, write
\[
 u U_E-pW=\lambda L_{10}.
\tag{3}
\]
For any **actual** branch difference \(\Delta\) whose old-endpoint value is zero, the other difference \(uU_\Delta-vU_E\) has degree at most eleven, and vanishes at the at-least-ten retained active clocks, at the origin and at the old endpoint. Consequently
\[
 uU_\Delta=vU_E
\tag{4}
\]
identically for every such difference. At both old clocks, these zeros follow from the actual zero endpoint and origin values of \(E,\Delta\), not an interpolation assumption.

## Every endpoint-zero branch is affine in the size-five defect

First suppose the alias in (3) is zero, also covering the first-adjoint case. Then \(u\mid p\), so \(\deg u\le2\), \(p=uq\) and \(U_E=qW\). If \(\deg W\ge7\), the degree bound on \(U_E\) gives \(\deg W=7\) and \(q\) constant. If \(\deg W\le6\), the moment observation above makes \(W\) a nonzero multiple of \(P_6\); since \(U_E(0)=0\) and \(P_6(0)\ne0\), \(q\) is a nonzero multiple of \(X\). In either case \(\deg U_E=7\). It follows from (4) that \(u\mid v\), unless \(u\) and \(q\) share the single linear factor \(X\). In that exception \(\deg u=1\) (since \(\deg p\le2\)) and evaluating (2) by partial fractions gives \(v(0)=0\): the polynomial part of \(vW/X\) has degree at most nine, its only possible pole is the nonactive origin, and \(W(0)\ne0\). Thus \(u\mid v\) also in that case. Equation (4) then gives \(\deg(v/u)\le1\). The endpoint and midpoint selectors \(p(s),p(s/2)\) are nonzero: these clocks are nonzero, so \(q\) is nonzero there, and at any such retained root of \(u\), \(U_E=qW\ne0\) would contradict the actual equality \(U_E(c)=p(c)E(c)\).

Now suppose the alias in (3) is nonzero. This requires the second adjoint. Any zero of \(p\) at the nonactive endpoint or midpoint would also be a zero of \(U_E\) there, contrary to (3), so both selectors are nonzero. If \(\deg u\le2\), the degree-ten alias requires \(\deg W=8\). Let \(d=\gcd(u,U_E)\). Equation (4) implies \(v=(u/d)r\) and \(U_\Delta=r(U_E/d)\). When \(\deg(u/d)\le1\), the polynomial \(U_E/d\) cannot have degree at most five. Indeed on the ten retained active clocks
\[
 b_i (U_E/d)(c_i)
 =\frac{p(c_i)(u/d)(c_i)}{N_{11}'(c_i)}.
\]
Testing against \(P_6\), the full barycentric sum of the right side is zero because its numerator degree is at most nine. Only the terminal correction survives, which by (3) is a nonzero multiple of
\(\lambda L_{10}(1) P_6(1)/(u(1)d(1))\).
If \(\deg(U_E/d)\le5\), exact quadrature would identify the left side with the zero integral of \(P_6(U_E/d)\), a contradiction. Thus \(\deg(U_E/d)\ge6\) in that case. In particular \(\deg d\le1\), because a divisor of degree at least two would imply \(\deg(u/d)\le1\) and \(\deg(U_E/d)\le5\).

* If \(d\) is constant and \(\deg u=3\), \(v/u\) is already affine by \(\deg v\le4\). If \(d\) is constant and \(\deg u\le2\), the ratio has degree at most two. For \(\deg u=2\) this uses \(\deg v\le4\); for \(\deg u\le1\) it uses \(\deg U_E\ge6\) and (4). Since \(\deg W=8\), (2) rules out a quadratic ratio: the numerator \((v/u)W\) would have degree ten and nonzero leading coefficient in its barycentric sum.
* If \(d\) is linear, then \(r\) has degree at most two. For \(\deg u=3\) this follows from \(\deg v\le4\); otherwise it follows from \(\deg(U_E/d)\ge6\) and \(\deg U_\Delta\le8\). The rational function in (2) is \(rW/d\), with polynomial part of degree at most nine. Its only pole is the root of \(d\), which is not an active clock and is not a root of \(W\), by relative primality with \(u\). The partial fraction sum in (2) therefore forces \(d\mid r\). Thus again \(v/u=r/d\) is affine.

In both cases of (3), every actual endpoint-zero difference is an affine multiple of \(E\) on the active clocks by (1), and at the midpoint by the polynomial identity (4) and its nonzero selector.

## The first two active rows give three incompatible ratios

Rescale to the old endpoint one. The earlier exact rooted-tree calculation supplies the endpoint-zero combinations with residuals
\(B(CK+\mathbf Z)-J(XK)-J^2K\) and
\(B(C^2K+\mathbf Z)-J(X^2K)-J^2K\),
where \(K=X(X-1/2)(X-1)\), \(J\) is integration from zero, and \(\mathbf Z=BK(\mathbf c)\). Their ratios to the basic defect \(BK-JK\) must be affine. At rows with no suffix taps these two ratios are respectively \(X\) and \(X(2X+1)/3\), by the exact integral identities checked in the ten-output packet.

The old midpoint and the first active row both have zero suffix taps, with nonzero basic defect and distinct clocks. They make the first affine ratio equal to \(X\) identically. At the second active row, the only suffix tap \(\beta\) comes from the first active clock \(h\). For the second clock \(x\), this ratio identity gives \(\beta(h-x)K(h)=0\), because \(Z(h)=0\). Thus \(\beta=0\). The second active row also has no suffix taps and has nonzero basic defect. Now the second affine ratio has to take the values of the genuine quadratic \(X(2X+1)/3\) at the old midpoint and the first two distinct active clocks. This is impossible.
