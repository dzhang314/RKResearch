# Genuine length-four head tests and the active-origin exclusion

**Scope.** Let a real original strictly explicit eighteen-stage tableau have ordinary rooted-tree order twelve and genuine pure sextic rank six. Assume its first residual is nonzero and not a clock eigenrow, its second reverse space escapes the reflected clock, and the cyclic sextic is in the visible-stable case. Assume its measured head has length four. No assumption is made on the quartic rank, the total number of zero weights, or the numerical ordering of the original abscissae. We exclude the active physical origin and reduce the two quiet origin cases to exact scalar conditions.

## 1. A true cubic head from the quadratic defect

Use one-based original stages. Write \(E_j,F_j\) for the true numerical and pure rooted grade-\(j\) spaces, \(\mathbf c=A\mathbf1\), \(C=\operatorname{diag}(\mathbf c)\), and \(\boldsymbol\ell^{\mathsf T}\) for the first reflected residual. An active site has \(\ell_i\ne0\); a dormant living site has \(\ell_i=0\) and \(b_i\ne0\). The [literal core theorem](../erk12-native-actual-cyclic-literal-core/README.md) and the measured head give a one-dimensional invariant core \(U\), spanned by the axis of the unique nonorigin stage with \(b_i=\ell_i=0\), and the actual spaces

$$
 F_5=U+\mathbf w\,\mathcal P_3(\mathbf c),\qquad
 F_6=U+\mathbf w\,\mathcal P_4(\mathbf c),\qquad
 b_iw_i=\ell_iP_0(c_i),\quad P_0\ne0,\quad \deg P_0\le1 .
 \tag{1}
$$

Here \(\mathcal P_j\) denotes polynomials of degree at most \(j\), evaluated and multiplied coordinatewise. The core has zero read at the origin. There are at least six distinct effective head clocks (an off-core coordinate with nonzero head at each such clock). Successive clock peels give

$$
 F_4\subseteq U+\mathbf w\,\mathcal P_2(\mathbf c),\quad
 F_3\subseteq U+\mathbf w\,\mathcal P_1(\mathbf c),\quad
 F_2\subseteq U+\mathbb R\mathbf w .
 \tag{2}
$$

Indeed a vector in \(F_j\) and its clock advance both lie in \(F_{j+1}\); their fitted polynomials modulo the core differ by multiplication by \(X\) on those six distinct effective clocks. Starting at \(F_5\), the first polynomial difference has degree at most four and the next two have even smaller degree. They vanish identically, decreasing the allowed head degree by one at each genuine grade.

Let \(\mathbf q=2A\mathbf c-\mathbf c^{\odot 2}\in F_2\) be the actual quadratic defect. Its value at original stage 2 is \(-c_2^2\ne0\): strictness gives this value, and \(c_2=0\) would make its entire row duplicate the origin, contradicting the known ordinary order-twelve width-seventeen floor after exact duplicate-row contraction. This is the same actual nonzero defect used in the [length-five exclusion](../erk12-cyclic-visible-rank-five-quadratic-exit/README.md).

First suppose \(\mathbf q\notin U\). By (2) it has a nonzero constant head coefficient, and (1) gives \(b_i q_i=\ell_i H(c_i)\) for a polynomial \(H\) of degree at most one. Mixed product payment and the [actual cyclic adjoint flag](../erk12-cyclic-native-flags/README.md) fit \(q_i=R(c_i)\) on active sites for a polynomial \(R\) of degree at most two: \(\mathbf q\odot E_8\subseteq E_{10}\), and the entire annihilator of \(E_8\) is the degree-two scalar band weighted by \(\boldsymbol\ell\). If \(R=0\), then \(b_iq_i=0\) also on active sites, so the visible equality \(F_5\cap\ker\operatorname{diag}(\mathbf b)=U\) would imply \(\mathbf q\in U\). Thus \(R\ne0\).

Let \(D\) be the monic hull of the distinct dormant living clocks and \(d=\deg D\). Then \(\int_0^1 RDF=0\) for all polynomials \(F\) of degree at most \(9-d\): ordinary order twelve evaluates the integral as \(\sum b_i R(c_i)D(c_i)F(c_i)\); active sites replace \(b_iR(c_i)\) by \(\ell_i H(c_i)\), all other sites give zero, and the total residual degree is at most ten. If \(d\le3\), \(F=RD\) gives a positive square contradiction. Hence a first nonorigin dormant living site \(j\) exists. Its clock \(x\) is nonzero: the origin and \(j\) are off core and have zero head by purity at the origin and by (1) at \(j\). If they had the same clock they would read the same on all of \(E_5\), by scalar-plus-pure decomposition and (1). The whole physical clock fibre is onto, a contradiction.

Subtract the exact core coordinates from \(R(\mathbf c)-\mathbf q\), obtaining a vector supported only at dormant living sites and possibly the quiet origin. For \(k=1,2,3\), its \(k\)-th clock mark differs from \((X^kR)(\mathbf c)\) by a vector of \(F_5\): the actual \(C^k\mathbf q\) belongs to \(F_{2+k}\), and the core term stays in \(U\). The input polynomial has degree at most five. Therefore its advance under \(A\) differs from \(J(X^kR)(\mathbf c)\) by a genuine \(F_6\) vector, where \(J\) is the ordinary primitive vanishing at zero. At the first nonorigin dormant stage \(j\), the pure vector vanishes by (1) and no prior input survives the clock mark, since any origin support has \(c_1=0\). This gives \(\int_0^x X^kR(X)\,dX=0\) for \(k=1,2,3\). Rescaling \(X=xY\) gives orthogonality of the nonzero polynomial \(R(xY)\) to its own degree-at-most-two span with weight \(Y\) on \([0,1]\), contrary to positivity. No assumption about injective active clocks was used for this case.

Consequently \(\mathbf q\in U\). Since \(q_2\ne0\), the literal core is exactly the coordinate axis of original stage 2. Let \(\mathbf v=A\mathbf q\). It lies in \(F_3\) and has \(v_2=0\) by strictness and the literal support of \(\mathbf q\). If it lay in \(U\), it would be zero; then the entire original second column would be zero, and its weight is zero by the literal core description. The [exact dead-column crop](../erk12-eighteen-native-minimum-no-dead-source/README.md) would give a forbidden ordinary strict width-seventeen tableau. Thus

$$
 \mathbf v\in F_3\setminus U,\qquad
 \mathbf v=\mathbf u_0+\mathbf w Q(\mathbf c),\quad
 \mathbf u_0\in U,\quad Q\ne0,\quad \deg Q\le1 .
 \tag{3}
$$

For \(\mathbf t\in E_7\), \(\mathbf v\odot\mathbf t\in E_{10}\). The entire annihilator of \(E_7\) is the true degree-three weighted residual band. As above this gives a polynomial \(R\) such that

$$
 v_i=R(c_i)\quad(\ell_i\ne0),\qquad \deg R\le3,\qquad
 b_i v_i=\ell_i P_0(c_i)Q(c_i)\quad\text{at all original sites}.
 \tag{4}
$$

The weighted identity uses \(b_i(\mathbf u_0)_i=0\) individually on the literal core. Again \(R\ne0\), since otherwise \(\mathbf v\) would lie in \(F_5\cap\ker\operatorname{diag}(\mathbf b)=U\).

## 2. Distinct dormant fibres and the original count

At any clock \(a\) with \(Q(a)\ne0\), there is at most one active physical site. If two active sites shared it, (3)–(4) and the zero active reads of \(U\) would force equal head values \(R(a)/Q(a)\). The two sites would then agree on all of \(E_5\) by (1), contradicting the whole-fibre restriction theorem. Since \(Q\ne0\) and has degree at most one, there is at most one exceptional clock. At such an exceptional clock, the restriction of \(E_5\) to its active physical coordinates lies in the span of the all-ones vector and the restricted \(\mathbf w\), since \(U\) vanishes there and scalar clock polynomials are constant there. The full physical fibre restriction is onto, so there are at most two active physical sites in that clock fibre.

For the count, the native cyclic adjoint theorem gives at least six distinct actual active clock values, independent of pooling. At least five are nonexceptional and each carries a single nonzero physical residual coefficient. Thus even after pooling *only for the scalar Vandermonde argument*, the residual functional \(\sum_i\ell_i f(c_i)\) is nonzero. Its moments through degree ten vanish, so at least twelve distinct clock pools have nonzero residual total. In particular at least twelve actual physical sites are active. There is one quiet raw nonorigin core site, so there are at most five dormant living physical sites; if the origin is quiet and raw, there are at most four.

All dormant living physical stages have zero head by (1), and are off core. Any two such stages with the same clock would then agree on all of \(E_5\), contrary to the whole physical fibre restriction. Also no nonorigin dormant living site can have clock zero, since it would agree on \(E_5\) with the original origin, which also has zero head and is off core. Thus the degree \(d\) of the dormant living hull \(D\) counts these actual physical sites, with distinct clocks, not pooled weights.

As in the preceding square test, the polynomial profile (4) gives

$$
 \int_0^1 R(X)D(X)F(X)\,dX
 =\sum_i b_i R(c_i)D(c_i)F(c_i)
 =\sum_i \ell_i(P_0 Q)(c_i)D(c_i)F(c_i)=0
 \quad(\deg F\le8-d).
 \tag{5}
$$

The ordinary total degree is at most eleven, the residual total degree at most ten. Both sides in the middle equality agree on active sites by (4), and are zero at all other sites by the dormant hull or zero weight. If \(d\le2\), the square test \(F=RD\) is allowed and contradicts positivity. If \(d=3\), the same square test works when \(\deg(RD)\le5\); otherwise \(RD\) is a nonzero multiple of shifted Legendre \(L_6\) by its degree six and orthogonality through degree five. In the latter case \(RD\) does not vanish at zero. Therefore the quiet raw origin leaves \(d=3\) or \(4\), and the quiet living origin, with \(D(0)=0\), leaves \(d=4\) or \(5\).

## 3. Exact original forward and backward tests

Let \(\mathbf u\in U\) agree with \(R(\mathbf c)-\mathbf v\) on the one core site, and use

$$
 \mathbf s_0\coloneqq R(\mathbf c)-\mathbf v,\qquad
 \mathbf s\coloneqq\mathbf s_0-\mathbf u.
 \tag{6}
$$

The vector \(\mathbf s\) can be supported only on dormant living sites and possibly the quiet raw origin. For \(k=0,1,2\), \(C^k\mathbf v\in F_{3+k}\subseteq F_5\), and the scalar polynomial \(X^kR\) has degree at most five. After the core subtraction and genuine \(A\)-advance we obtain

$$
 AC^k\mathbf s-\bigl(J(X^kR)\bigr)(\mathbf c)\in F_6\qquad(k=0,1,2).
 \tag{7}
$$

Every true \(F_6\) vector vanishes at a dormant living site by (1). By (5), \(d\ge3\). Thus there is a first nonorigin dormant living site with nonzero clock \(x\). The only possible earlier support of \(\mathbf s\) is the original origin, of clock zero. Hence (7) gives the first two forward marks

$$
 \int_0^x XR(X)\,dX=\int_0^x X^2R(X)\,dX=0 .
 \tag{8}
$$

If the origin is active, its support in \(\mathbf s\) is absent even for \(k=0\), so \(\int_0^x R(X)\,dX=0\) as well. In this case \(R(0)=v_1=0\) by its true pure origin value and (4). Write \(R(X)=X S(X)\). The three forward equations give orthogonality of \(S(xY)\) to all polynomials of degree at most two with weight \(Y\) on \([0,1]\), by substitution \(X=xY\) valid for either sign of \(x\). Since \(\deg S\le2\), its positive square is a contradiction. This excludes the active origin.

For the quiet living origin, choose the last dormant living site physically, with clock \(y\). Its individual coordinate axis lies in \(E_6\), because the entire sixth annihilator is \(\boldsymbol\ell^{\mathsf T}\mathcal P_4(\mathbf c)\) and every such row vanishes at its coordinate, even if any other physical site shares its clock. For \(k=0,1\), \(C^k\mathbf s_0\) has actual grade at most four with scalar model \(X^kR\) and appropriate pure error. The [grade-eleven model pairing and Fubini calculation](../erk12-cyclic-visible-rank-two-dormant-living-origin/README.md) therefore give

$$
 \mathbf b^{\mathsf T}\!\bigl(C^k\mathbf s\odot A\mathbf e_j\bigr)
 =\mathbf b^{\mathsf T}\!\bigl(C^k\mathbf s_0\odot A\mathbf e_j\bigr)
 = b_j\int_y^1 X^kR(X)\,dX \qquad(k=0,1),
 \tag{9}
$$

where \(j\) is the last dormant living site. The core subtraction in the first equality is invisible because \(b_i u_i=0\) at every original coordinate; it need not be treated as a lower-grade approximation. In the second equality \(A\mathbf e_j\) has grade seven with ordinary primitive model, so the product grade is at most eleven. Transferring the primitive by Fubini gives a backward primitive of degree at most five, which still pairs with \(\mathbf e_j\) at grade at most eleven. Strict triangularity at this actual last dormant column kills the left-hand side: all the support of \(\mathbf s\) is physically at or before it. Since \(b_j\ne0\),

$$
 \int_y^1 R(X)\,dX=\int_y^1 XR(X)\,dX=0 .
 \tag{10}
$$

The remaining quiet raw and quiet living cases are now explicit scalar problems with the original forward marks (8), and with the two backward marks (10) also available in the quiet living case. This packet does not exclude these quiet origin cases or the wholly raw cyclic alternative.
