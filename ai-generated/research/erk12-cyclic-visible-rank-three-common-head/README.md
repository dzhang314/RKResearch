# Both quartic ranks give the same paid length-three head tests

**Scope.** Work over the reals with an original strictly explicit eighteen-stage tableau of ordinary rooted-tree order twelve and genuine pure sextic rank six. Assume the non-eigen, clock-noninvariant cyclic visible-stable case, and measured head length \(r=3\). There is no quartic-rank hypothesis here. An active original origin is impossible. For a quiet raw origin, the head is a cubic divisor of shifted Legendre \(L_6\) and the proof gives a paid first-dormant primitive. For a quiet living origin, it gives the four original dormant clocks and two forward and backward primitive marks, including their next physical site. The quiet cases are reduced, not excluded by this packet.

## 1. The two genuine quartic marks without a quartic rank assumption

Use one-based original physical stages. Let \(E_j,F_j\) be the numerical and pure rooted grade-\(j\) spaces, \(\mathbf c\) the original abscissae, \(C=\operatorname{diag}(\mathbf c)\), and \(\boldsymbol\ell^{\mathsf T}\) the first reflected residual. Call a site active if \(\ell_i\ne0\) and dormant living if \(\ell_i=0\) but \(b_i\ne0\). The literal invariant core \(U\) has dimension \(5-r=2\), and consists of the two individual axes at the nonorigin sites with \(b_i=\ell_i=0\). The measured flag gives \(F_5=U+\mathbf w\mathcal P_2(\mathbf c)\), \(F_6=U+\mathbf w\mathcal P_3(\mathbf c)\), and at least five distinct effective head clocks outside the literal core. Here \(\mathcal P_a\) denotes polynomials of degree at most \(a\), evaluated and multiplied coordinatewise.

Exactly as in the [rank-four paid-mark theorem](../erk12-cyclic-visible-quartic-four-higher-marks/README.md), the clock advance gives \(F_4\subseteq U+\mathbf w\mathcal P_1(\mathbf c)\). Applying the same argument to a vector and its first clock mark in \(F_4\) gives \(F_3\subseteq U+\mathbb R\mathbf w\): the two affine polynomial representations differ by the clock factor \(X\), and equality on at least five distinct effective clocks forces the first polynomial to be constant.

If \(\dim F_4=4\), the rank-four theorem gives \(\mathbf w,C\mathbf w\in F_4\), and set \(\mathbf h=\mathbf w\). Otherwise \(F_3\) cannot be contained in \(U\). Indeed the [native length-three quartic theorem](../erk12-eighteen-native-minimum-rank-three-quartic/ERK12WidthEighteenMinimumRankThreeQuartic.lean), with the original strict width-eighteen tableau, ordinary order twelve, actual sextic rank six, the measured length-three head, and \(F_3\subseteq U\), gives \(F_4=U+\mathbf w\mathcal P_1(\mathbf c)\), which has dimension four since the two head marks are independent modulo \(U\). This contradicts the assumed quartic rank inequality. Thus choose an actual \(\mathbf v\in F_3\) with nonzero constant head coefficient and divide by it. This gives \(\mathbf h\in F_3\) of the form \(\mathbf h=\mathbf w+\mathbf u_0\), with \(\mathbf u_0\in U\), so \(C\mathbf h\in F_4\).

In both cases the head change preserves the quintic and sextic flags: multiplication of \(\mathbf u_0\) by any polynomial in \(C\) stays in \(U\). It preserves the weighted profile since \(b_i(\mathbf u_0)_i=0\) at every original physical site. We have

$$
 F_5=U+\mathbf h\,\mathcal P_2(\mathbf c),\qquad
 F_6=U+\mathbf h\,\mathcal P_3(\mathbf c),\qquad
 \mathbf h,C\mathbf h\in F_4,\quad C^2\mathbf h\in F_5 .
 \tag{1}
$$

Use the actual degree-four cyclic trace as in the rank-four theorem: \(\boldsymbol\ell\odot\mathbf h\in\operatorname{Ann}(E_6)\) since \(\mathbf h\in E_4\), and this entire annihilator is the degree-four scalar band weighted by \(\boldsymbol\ell\). Thus \(h_i=R(c_i)\) on active sites for some polynomial \(R\) of degree at most four. Two active sites with the same clock would agree on the head, the core, and scalar polynomials, hence on all of \(E_5\) by (1). The whole physical clock fibre is onto, so they would have to be the same physical site. The vanishing scalar residual moments through degree ten now give at least twelve distinct active clocks by Vandermonde. The degree-four trace of \(C\mathbf h\in F_4\) then agrees identically with \(XR\), because its difference has degree at most five and at least twelve distinct roots. Consequently

$$
 h_i=R(c_i)\ (\ell_i\ne0),\qquad \deg R\le3,\qquad
 b_i h_i=\ell_iP_0(c_i),\quad P_0\ne0,\quad\deg P_0\le2 .
 \tag{2}
$$

Here \(R\ne0\); otherwise (2) would make \(P_0\) vanish at every active clock.

## 2. There are enough genuine dormant sites

Let \(D\) be the monic hull of distinct dormant living clocks, of degree \(d\). At least twelve active physical sites and the two distinct quiet raw core sites give \(d\le4\); a quiet raw origin is a third quiet raw site, in which case \(d\le3\). For \(\deg f\le8-d\), the same pointwise scalar cancellation as in the rank-four theorem gives

$$
 \int_0^1 R(X)D(X)f(X)\,dX=\sum_i b_iR(c_i)D(c_i)f(c_i)
 =\sum_i\ell_iP_0(c_i)D(c_i)f(c_i)=0 .
 \tag{3}
$$

The two total degrees are at most eleven and ten, respectively. If \(d\le2\), the square test \(f=RD\) is allowed and is impossible. If \(d=3\), the same test applies when \(\deg(RD)\le5\); otherwise \(RD\) is a nonzero scalar multiple of \(L_6\) because it has degree six and is orthogonal through degree five. In that case it does not vanish at zero.

If the origin is active, \(R(0)=h_1=0\) by the actual pure origin condition. If the origin is quiet living, \(D(0)=0\) instead. Thus either of those origin types forces \(d=4\), with four distinct original dormant physical sites and distinct clocks. A quiet raw origin necessarily gives \(d=3\), \(\deg R=3\) and \(RD\) proportional to \(L_6\). In all three cases some dormant living stage is nonorigin. Its head is zero by (2). Its clock cannot be zero, because the original origin also has zero head, and (1) would then force the two distinct off-core sites to agree on \(E_5\), contrary to the actual whole-fibre restriction. Thus the first nonorigin dormant living stage has nonzero clock \(x\).

## 3. Both forward marks and both backward marks are actual

Choose the unique core vector \(\mathbf u\in U\) matching \(R(\mathbf c)-\mathbf h\) on the two core sites, and define

$$
 \mathbf s_0\coloneqq R(\mathbf c)-\mathbf h,\qquad
 \mathbf s\coloneqq\mathbf s_0-\mathbf u .
 \tag{4}
$$

The vector \(\mathbf s\) can be supported only at dormant living sites and possibly the quiet raw origin. The original core vector \(\mathbf u\) is required only to be in \(U\subseteq F_5\), not in \(F_4\). For \(k=0,1,2\), the difference \(C^k\mathbf s-(X^kR)(\mathbf c)\) is in \(F_5\) by (1) and core invariance, and \(\deg X^kR\le5\). Hence

$$
 AC^k\mathbf s-\bigl(J(X^kR)\bigr)(\mathbf c)\in F_6\qquad(k=0,1,2)
 \tag{5}
$$

by the actual forward grade advance and the actual primitive defect. At the first nonorigin dormant site of clock \(x\), all \(F_6\) values vanish. Its only possible earlier support input is the physical origin, which has clock zero. Thus \(\int_0^x X^kR(X)\,dX=0\) for \(k=1,2\). If the origin is active, it is not in the support even at \(k=0\), so that integral vanishes too. In the active case \(R(X)=X S(X)\) with \(\deg S\le2\), and substituting \(X=xY\) gives weighted orthogonality of \(S(xY)\) against all polynomials of degree at most two with weight \(Y\) on \([0,1]\), contradicting its positive square integral. This substitution is valid for either sign of \(x\). Thus the active origin is excluded in both quartic ranks.

For the backward pairing, let \(j\) be any actual dormant living stage. Its individual coordinate \(\mathbf e_j\) lies in \(E_6\) because every row in the entire sixth annihilator has \(j\)-th coefficient \(\ell_j P(c_j)=0\), regardless of peers at the same clock. For \(k=0,1\), \(C^k\mathbf s_0\) has genuine scalar model \(X^kR\) with pure error in \(F_4\) by the two quartic marks in (1); also \(\deg X^kR\le4\). Crucially,

$$
 \mathbf b^{\mathsf T}\!\bigl(C^k\mathbf s\odot A\mathbf e_j\bigr)
 =\mathbf b^{\mathsf T}\!\bigl(C^k\mathbf s_0\odot A\mathbf e_j\bigr)
 = b_j\int_{c_j}^1 X^kR(X)\,dX\qquad(k=0,1).
 \tag{6}
$$

The first equality uses \(b_i\mathbf u_i=0\) individually at every original site, not a quartic-grade assumption on \(\mathbf u\). For the second, \(\mathbf e_j\) has scalar model of degree at most six with pure error in \(F_6\); its advance has ordinary primitive model and pure error in \(F_7\). The mixed product pays through grade \(4+7=11\). Moving the primitive to the other factor by Fubini on \([0,1]\) gives a backward primitive of degree at most five, which can still pair with the original \(\mathbf e_j\) at grade \(6+5=11\). This is the same exact rooted-grade argument as in the [dormant length-two proof](../erk12-cyclic-visible-rank-two-dormant-living-origin/README.md), and does not assume the clocks lie in \([0,1]\).

For the remaining quiet living origin, denote the dormant clocks in their actual physical order by \(0,x,z,y\). All are distinct. Equations (5) and (6) give the following necessary constraints:

$$
 \begin{gathered}
 \int_0^x XR(X)\,dX=\int_0^x X^2R(X)\,dX=0,\qquad
 \int_y^1 R(X)\,dX=\int_y^1 XR(X)\,dX=0,\\
 \int_0^z X(X-x)R(X)\,dX=0,\qquad
 \int_z^1 (X-y)R(X)\,dX=0 .
 \end{gathered}
 \tag{7}
$$

For the last dormant read at \(y\), strict triangularity kills every term of the left-hand side of (6). At the intermediate dormant stage of clock \(z\), only the origin and \(x\) can contribute to (5), and the origin dies for both positive marks. Subtracting \(x\) times the first marked equation from the second gives the first cross primitive in (7). In (6) at the same physical stage, only the last dormant support \(y\) can contribute. Subtracting \(y\) times the unmarked equation from the marked one and dividing by the nonzero ordinary weight of the stage gives the second cross primitive in (7). Neither subtraction assumes that any individual matrix coefficient is nonzero. The proof keeps the original physical chronology and does not use numerical ordering of \(x,z,y\).
