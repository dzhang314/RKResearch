# Three physical abscissae determine at most three complete unordered clean grids

**Theorem.** On the real nineteen-stage ERK12 late-surplus full-spread, one-adjoint-escape chart with head lengths \((2,3)\), fix only \(c_3,c_6,c_{17}\). There are at most **three** possible eleven-label nonterminal clean grids (as unordered sets), including their division into seven early and four late labels. There is no hypothesis on \(c_8,c_{10},c_{11},c_{12}\), a generic prefix rank, or a chosen ordering of the two late new labels. The mechanism is a cubic whose leading coefficient never vanishes for an actual tableau. The proof also identifies a real **open family** satisfying the abstract primary-moment, interpolation and backward Cauchy equations. Those equations alone cannot exclude the entire chart. This is not a finiteness assertion for the full coefficients of any tableau, or an improved unrestricted stage bound.

## 1. Remove the invisible degree-six term

Keep the [actual primary interpolant \(P\)](../erk12-late-surplus-two-three-two-clock-pole-filter/README.md) of \(F(X)/(X-\xi)\) on the seven early clean abscissae, with \(F=XD_5\). The calibrated affine pole \(\xi\) is determined by \(t=c_3,z=c_6/t\) before any late stage: for the explicit formula and the two nonzero anchor readings see the [five known readings](../erk12-late-surplus-two-three-fixed-inlet-reverse-cubic/README.md#the-five-known-readings-define-the-moment-matrix). The [coprimality theorem](../erk12-late-surplus-two-three-coprimality/README.md) gives \(F(\xi)\ne0\), so no clean label is \(\xi\). Write \(d=1-c_{17}\). For any polynomial \(p\), put
\[
 m_j(p)\coloneqq\int_0^1(1-X)^j p(X)\,dX,\qquad
 h_0(p)\coloneqq m_0(p)-p(1)/42.                                       \tag{1}
\]
The [primary theorem](../erk12-late-surplus-two-three-primary-clock-recovery/README.md) gives \(m=m_2(P)\ne0\). Set \(\eta\coloneqq m_1(P)/m\). Define \(P_*(X)\) by
\[
 \deg P_*\le5,\quad P_*(0)=0,\qquad
 (m_1,m_2,m_3,m_4,m_5)(P_*)=(\eta,1,3d,8d^2,20d^3).                 \tag{2}
\]
These are nonsingular linear equations: if \(P_*=Xf\) has all five moments zero, then \(f\), of degree at most four, is orthogonal to all degree-at-most-four polynomials for the positive weight \(X(1-X)\), and hence is zero. In monomial bases the five-by-five determinant is \(1/31052236723200000\). In particular (2) constructs \(P_*\) directly without knowing a single early clean label. Since \(m_1(F),\ldots,m_5(F),h_0(F)\) all vanish and \(F\) has degree six, subtraction of the leading multiple of \(F\) from \(P/m\) proves
\[
 P=mP_*+\lambda F,\qquad
 \mu_0\coloneqq h_0(P_*)=2640d^3-2640d^2+900d+20\eta-120.             \tag{3}
\]
This polynomial normalization does not claim that the original numerical lift has grade five.

## 2. Both the four late labels and the pole have explicit equations

The [four-atom reconstruction](../erk12-late-surplus-two-three-primary-clock-recovery/README.md#determine-the-unordered-pair-without-a-tail-search) gives
\[
 \begin{aligned}
 N&\coloneqq d^2(4d\eta-1),&
 D&\coloneqq1-4d^2\eta^2-3d\eta+2d^2\mu_0,\\
 J_*(X)&\coloneqq
 (Y-d)(Y-2d)\big[D Y^2-(2dD+2\eta N)Y+N\big],\qquad Y=1-X .
 \end{aligned}                                                         \tag{4}
\]
For an actual tableau \(D,N\ne0\). The physical late quartic is \(J=J_*/D\); its roots are \(c_{13},c_{14},c_{15}=c_{16},c_{17}\). Let \(L/F\) be the terminal-removed Lobatto Cauchy row and define
\[
 W(X)\coloneqq \operatorname{rem}_F(LP_*J_*)/X .                       \tag{5}
\]
By the preceding [pole criterion](../erk12-late-surplus-two-three-two-clock-pole-filter/README.md#3-six-cauchy-remainders-collapse-to-one-evaluation), on the chart this is a nonzero polynomial of degree at most two in \(X\), and \(W(\xi)=0\). Here the difference between \(P\) and \(mP_*\) is a multiple of \(F\), and the nonzero factors \(m,D\) do not affect the zero. Thus fixing \(d,\eta\) gives at most two possible poles.

Now regard \(W(\xi)\) instead as a polynomial in \(\eta\) with the actual \(d,\xi\) held fixed. Because (2) is linear in \(\eta\) and (4) is at most quadratic in it, the degree is at most three. The exact coefficient of \(\eta^3\), with precisely the normalization (4)–(5), is
\[
               -4d^2(\xi+d-1)(\xi+2d-1).                              \tag{6}
\]
One can compute (6) just by taking the \(\eta\) term of \(P_*\), the \(\eta^2\) term of \(J_*\), and reducing their product with \(L\) modulo \(F\). The replay checks the polynomial identity symbolically **before** specializing \(d,\xi\). The coefficient cannot vanish: \(d\ne0\), and \(1-d,1-2d\) are actual clean labels, so neither equals \(\xi\). Thus fixing \(d,\xi\) gives at most three possible values of \(\eta\), including nongeneric or repeated-root cases.

## 3. The two measured calibration anchors recover both remaining scalars

The actual distinct early labels \(j_1=2t,j_2=zt\) have \(F(j_i)\ne0\): their normalized forward weight-vector readings are \(-4/3\) and \(-z^3(3z^2-15z+20)/12\), nonzero, and the calibrated marker there is nonzero as well. Inserting (3) at these interpolation knots yields
\[
                 m\,\frac{P_*(j_i)}{F(j_i)}+\lambda
                              =\frac1{j_i-\xi}\qquad(i=1,2).           \tag{7}
\]
The two right sides differ. Therefore equal left coefficients of \(m\) rule a candidate out; otherwise these two linear equations uniquely determine \(m,\lambda\). In particular \(m\) cannot be zero. The seven early knots are then exactly the roots of
\[
                 F(X)-(X-\xi)\big[mP_*(X)+\lambda F(X)\big].           \tag{8}
\]
The polynomial is not identically zero, by evaluation at \(\xi\). It has degree at most seven and the actual seven distinct roots, so its degree is exactly seven (and in particular \(\lambda\ne0\)). Equations (4) and (8) determine the two unordered grids for each surviving \(\eta\). This proves the claimed three-grid bound from the three physical clocks. Assigning roots to ordered stage positions and satisfying the forward rooted-tree equations are further restrictions.

## 4. Why additional forward information really is needed

Take \(d=1/4,\eta=7/8\). Formula (2) gives \(P_*=\tfrac{105}{2}X(30X^3-48X^2+21X-2)\), while the monic \(J=(X-\tfrac12)(X-\tfrac34)(X^2+2X-1)\). For this monic quartic,
\[
               \operatorname{rem}_F(LP_*J)=7X(2X-1)(6X-5)/64 .         \tag{9}
\]
The pole \(1/2\) is forbidden by coprimality, but \(\xi=5/6\) is a **simple**, nonfixed root. Use \(m=1,\lambda=1000\). Equation (8) then has seven simple real roots, including zero, all disjoint from the four simple real late roots and from the pole. Neither grid contains 1. With \(H_7\) the monic early hull and \(Q=X-5/6\), the replay actually constructs the nonzero quadratic \(T\) and checks \(L H_7J+TQ^2=0\bmod F\). The four signed measured amplitudes exist too: take the Lagrange cardinal weights of the first four adjusted moments from (1) at the four reflected nodes. The quartic and its first multiple have zero adjusted moments by (4), so the next two moments agree as well. The Hermite relations are (2). Since the pole is a simple real root, all eleven knots are simple real and disjoint, the relevant denominators are nonzero, and the Cauchy remainder is nonzero, these properties persist in an open neighborhood in \((d,\eta,m,\lambda)\) following that pole root. This is an open family for the **abstract subsystem**, not a family of ERK tableaux satisfying the as-yet-unused physical forward inlet and charge.

There is a related redundancy. At a late knot \(j=1-s\) with \(F(j)\ne0\), the partial fraction expression for \(R=\operatorname{rem}_F(LPJ)\) gives
\(R(j)/F(j)=-w_sJ'(j)\): divide the polynomial \(J(X)\) by \(X-j\) and use the four-atom measure (the terminal-removed quadrature is exact). Here \(w_s\) is the measured amplitude for the primary, not the ordinary tableau weight. For each of the three \(s\ne2d\), the [Hermite cardinal formula](../erk12-late-surplus-two-three-primary-clock-recovery/README.md#determine-the-unordered-pair-without-a-tail-search) says \(s^2(2d-s)w_s J'(j)\) is independent of \(s\). Consequently the old equality of nondouble backward ratios, where defined, is automatic once these full moment identities are imposed. The nonzero pole condition (5) and the physical forward equations should not be discarded with it.

Run `python3 check.py` (SymPy). The proof uses standard scalar linear algebra, exact polynomial arithmetic and real root counts. It is not a native Lean theorem.
