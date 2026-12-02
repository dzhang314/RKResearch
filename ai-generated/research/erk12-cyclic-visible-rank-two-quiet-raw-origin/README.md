# A quiet raw origin is impossible in the visible length-two chart

**Scope.** Let a real strictly explicit eighteen-stage tableau have ordinary order twelve and pure sextic rank six. Assume the non-eigen, clock-noninvariant cyclic case, with visible-stable pure space and length-two head. The original physical origin cannot satisfy both \(b_1=0\) and \(\ell_1=0\), where \(\boldsymbol\ell^{\mathsf T}\) is the first reflected residual. There is no assumption on the total number of zero weights. This is a written exclusion of this subcase, not an end-to-end Lean theorem or the exclusion of the rest of the visible chart.

## 1. The quiet raw origin forces a quartic head

Write \(E_j,F_j\) for the genuine numerical and pure spaces of rooted grade \(j\), and \(\mathbf c,C\) for the abscissae and their diagonal matrix. Call a physical site active if \(\ell_i\ne0\) and raw if \(b_i=0\). The [literal core theorem](../erk12-native-actual-cyclic-literal-core/README.md) identifies the core \(U\) with the three coordinate axes at nonorigin sites where \(b_i=\ell_i=0\). The [genuine quartic geometry](../erk12-native-cyclic-rank-two-quartic-four/README.md) and the length-two head give

$$
F_j=U+\mathbf w\,\mathcal P_{j-4}(\mathbf c)\qquad (j=4,5,6),
\tag{1}
$$

where the polynomial evaluations multiply the head \(\mathbf w\) coordinatewise. The [visible-stable profile](../erk12-native-actual-cyclic-raw-dichotomy/README.md) and the [genuine fourth-grade active trace](../erk12-native-cyclic-rank-two-active-clocks/README.md) give nonzero \(P_0\) of degree at most three and \(R\) of degree at most four such that

$$
 b_i w_i=\ell_i P_0(c_i)\quad\text{for all }i,\qquad
 w_i=R(c_i)\quad\text{when }\ell_i\ne0.
\tag{2}
$$

The same active-trace module certifies that all active physical abscissae are distinct. The first residual kills scalar powers through degree ten. This follows from the [true adjoint flag](../erk12-cyclic-native-flags/README.md), which places the first residual in \(\operatorname{Ann}(E_{10})\). Equivalently,

$$
 \sum_{i=1}^{18}\ell_i c_i^k=0\qquad(0\le k\le10).
\tag{3}
$$

There are at least twelve active physical sites. Otherwise the Vandermonde equations (3) on their distinct abscissae make every residual coefficient zero, contrary to the non-eigen premise.

Suppose now \(b_1=\ell_1=0\). The true sextic adjoint flag gives \(\mathbf e_1\in E_6\) because all of its annihilator is a scalar clock band weighted by \(\boldsymbol\ell\). The original coordinate vector \(\mathbf e_1\) is raw and has origin read one. The [actual lost-origin model](../erk12-eighteen-native-legendre-six-model/ERK12WidthEighteenLegendreSixModel.lean) places \(\mathbf e_1-L_6(\mathbf c)\) in \(F_6\), where \(L_6\) is shifted Legendre, normalized by \(L_6(0)=1\). Thus for some \(\mathbf u\in U\) and \(Q\in\mathcal P_2\),

$$
 \mathbf e_1-L_6(\mathbf c)=\mathbf u+\mathbf w\,Q(\mathbf c).
\tag{4}
$$

At the at least twelve distinct active abscissae, the origin and core terms vanish. So the polynomial \(L_6+RQ\), of degree at most six, vanishes identically. In particular \(\deg R=4\), \(\deg Q=2\), and the roots of \(R,Q\) partition the six distinct real roots of \(L_6\).

## 2. The dormant ordinary weights have to be at the two other roots

The three physical core sites and the physical origin are four distinct residual-null sites without ordinary weight. Since at least twelve of the eighteen original sites are active, there are at most two sites with \(\ell_i=0\) and \(b_i\ne0\). Take the monic hull of their distinct abscissae:

$$
 D(X)\coloneqq\prod_{a\in\{c_i:\,\ell_i=0,\ b_i\ne0\}}(X-a),\qquad
 d\coloneqq\deg D\le2.
\tag{5}
$$

For every real polynomial \(f\) of degree at most \(7-d\), ordinary quadrature and (2) give

$$
 \begin{aligned}
 \int_0^1 R(X)D(X)f(X)\,dX
 &=\sum_{i=1}^{18} b_iR(c_i)D(c_i)f(c_i)\\
 &=\sum_{i=1}^{18}\ell_iP_0(c_i)D(c_i)f(c_i)=0 .
 \end{aligned}
\tag{6}
$$

The first equality uses total degree at most \(4+d+(7-d)=11\). At residual-null living sites the second equality holds because \(D(c_i)=0\); at residual-null raw sites both summands are zero; on active sites it is precisely (2). The last equality uses (3) and total degree at most \(3+d+(7-d)=10\). No weight or head value was divided out.

If \(d\le1\), we may take \(f=RD\) since \(4+d\le7-d\). The nonzero real polynomial \(RD\) cannot have zero square integral: its zeros in \((0,1)\) are finite, so its square is strictly positive on a subinterval. Hence \(d=2\). Now \(RD\) has degree six and is orthogonal to every polynomial of degree at most five. Its leading coefficient can be matched by a nonzero multiple of \(L_6\), also orthogonal to those polynomials. The difference has degree at most five, and using the difference itself as an integrand shows its square integral is zero, so the difference is identically zero. Therefore \(RD\) is proportional to \(L_6=-RQ\). The two residual-null living sites have distinct abscissae, precisely the two roots of \(Q\).

## 3. The first off-core head zero is impossible

There exists a first physical nonorigin site \(j\) outside the core with \(w_j=0\), because either residual-null living site has zero head by (2). Its clock is an \(R\)-root if active and a \(Q\)-root otherwise, by (2) and the previous section.

Every vector in \(F_6\) vanishes at \(j\) by (1). Each original core column has zero entry in row \(j\), because \(A\mathbf e_k\in F_5\) for every literal core axis \(\mathbf e_k\in F_4\). Every earlier nonorigin off-core site has nonzero head by choice of \(j\), so it is active by (2) and has \(w_i=R(c_i)\). At the origin \(c_1=0\); at and beyond \(j\) strict triangularity removes all coefficients. Since \(AC\mathbf w\in F_6\), this proves

$$
 0=(AC\mathbf w)_j=\bigl(A(\mathbf c\odot R(\mathbf c))\bigr)_j
    =\int_0^{c_j} X R(X)\,dX.
\tag{7}
$$

The last equality uses the actual primitive defect \(A(\mathbf c\odot R(\mathbf c))-(J(XR))(\mathbf c)\in F_6\), since \(XR\) has degree five. The [exact quartic hull certificate](../erk12-cyclic-visible-exact-seven-first-zero-exit/check.py) shows that for each quartic hull of four shifted Legendre roots and every one of the six target roots this integral is nonzero. The scale of \(R\) is nonzero and does not affect that conclusion. This contradicts (7).

The same argument applies in particular to the six-zero chart whenever the original origin is both raw and residual-null. It makes no conclusion for a living origin or an active raw origin.
