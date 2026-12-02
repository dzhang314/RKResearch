# An active original origin is impossible in the visible length-two chart

**Scope.** Let a real strictly explicit eighteen-stage Runge–Kutta tableau have ordinary order twelve and pure sextic rank six. In the non-eigen, clock-noninvariant cyclic visible-stable case with length-two head, its original physical origin cannot have nonzero first residual. There is no assumption on the origin's ordinary weight or on the total number of zero weights. This is a written proof with an exact rational polynomial replay, not an end-to-end Lean theorem or a width-eighteen exclusion.

## 1. The scalar orthogonality forces three dormant clocks

Use one-based original stage indices. Write \(\mathbf c,C,\boldsymbol\ell^{\mathsf T}\) for the original abscissae, their diagonal matrix, and the first reflected residual. A physical site is active if \(\ell_i\ne0\) and dormant living if \(\ell_i=0\) but \(b_i\ne0\). In the [actual length-two geometry](../erk12-native-cyclic-rank-two-quartic-four/README.md),

$$
 F_j=U+\mathbf w\,\mathcal P_{j-4}(\mathbf c) \qquad (j=4,5,6).
 \tag{1}
$$

Here \(F_j\) is the real pure space at rooted grade \(j\), and \(U\) consists precisely of the three coordinate axes at simultaneously weight-zero and residual-null nonorigin sites. The original physical origin is never a core site. By the [visible mask](../erk12-native-actual-cyclic-raw-dichotomy/README.md) and the [actual active trace](../erk12-native-cyclic-rank-two-active-clocks/README.md), there are real polynomials \(P_0\ne0\) of degree at most three and \(R\) of degree at most four such that

$$
 b_iw_i=\ell_i P_0(c_i)\quad\text{at every site},\qquad
 w_i=R(c_i)\quad\text{at every active site}.
 \tag{2}
$$

All active physical clocks are distinct. Moreover, the [true first residual](../erk12-cyclic-native-flags/README.md) annihilates ordinary polynomial values through degree ten. The eleven Vandermonde equations therefore force at least twelve active physical sites, since the residual is nonzero. Thus \(R\ne0\): if it vanished identically, (2) would make \(P_0\) vanish at every active clock.

Suppose \(\ell_1\ne0\). Strictness gives \(c_1=w_1=0\), because \(\mathbf w\in F_4\) is a genuine anchored pure vector. Therefore \(R(0)=0\). The three distinct residual-null core sites imply that there are at most three dormant living sites. Let \(D\) be their distinct-clock hull:

$$
 D(X)\coloneqq\prod_{a\in\{c_i:\,\ell_i=0,\ b_i\ne0\}}(X-a),
 \qquad d\coloneqq\deg D\le3.
 \tag{3}
$$

For every \(f\) of degree at most \(7-d\), the same division-free quadrature argument as in the [quiet raw origin proof](../erk12-cyclic-visible-rank-two-quiet-raw-origin/README.md) gives

$$
 \int_0^1 R(X)D(X)f(X)\,dX
 =\sum_i b_iR(c_i)D(c_i)f(c_i)
 =\sum_i\ell_iP_0(c_i)D(c_i)f(c_i)=0 .
 \tag{4}
$$

The first equality uses total degree at most eleven. The middle equality uses (2) on active sites; both terms are zero on residual-null sites because either \(b_i=0\) or \(D(c_i)=0\). The last equality uses total degree at most ten. In particular no ordinary weight or head value is divided out.

If \(d\le1\), choose \(f=RD\) in (4) and contradict the positive integral of a nonzero real polynomial squared. If \(d=2\), then either \(\deg(RD)\le5\) and the same choice works, or \(RD\) is of degree six and orthogonal to all polynomials of degree at most five. In the latter case it is a nonzero multiple of the shifted Legendre \(L_6\), by matching leading coefficients and squaring the degree-at-most-five difference. This is impossible at zero, since \(R(0)=0\) but \(L_6(0)=1\).

It follows that \(d=3\): there are exactly three dormant living sites with distinct clocks, and twelve active physical sites. In (4) we may use all degrees through four. If \(\deg R\le2\), then \(f=RD/X\) is a nonzero polynomial of degree at most four, and (4) is the impossible vanishing of \(\int_0^1 Xf(X)^2\,dX\). Positivity here requires only the interior \(X>0\); a zero at the endpoint does not affect it. Therefore \(\deg R=3\) or \(4\).

## 2. The first off-core head zero gives two ordinary primitive equations

The dormant living sites all have \(w_i=0\), by (2). They are nonorigin and off-core since the origin is active. Hence we may choose the first physical nonorigin off-core site \(j\) with \(w_j=0\), and put \(x\coloneqq c_j\). Its clock is a root of \(R\) if it is active, and otherwise a root of \(D\), since a residual-null nonorigin off-core site must be living. Also \(x\ne0\). Indeed, if \(x=0\), (1) says the origin and \(j\) agree on every vector of \(F_5\). They agree on scalar polynomial vectors, hence on the entire genuine numerical fifth space. The [true full-fibre restriction](../erk12-cyclic-native-fibres/README.md) is onto all physical coordinates in that very same clock fibre, so the two distinct stages cannot agree on all those vectors.

Every vector in \(F_5\) or \(F_6\) vanishes at \(j\). In particular \(A\mathbf e_i\in F_5\) for each coordinate axis of \(U\), so each individual core coefficient \(A_{ji}=0\). At every earlier nonorigin off-core site the head value is nonzero by choice of \(j\). Such a site must be active by (2) and the literal core characterization, so \(w_i=R(c_i)\). At the origin \(w_1=R(0)=0\). At or after \(j\), strictness kills the row coefficients. Therefore the genuine vanishing of \(A\mathbf w\in F_5\) and \(AC\mathbf w\in F_6\) at \(j\) is exactly the vanishing of the same row applied to \(R(\mathbf c)\) and \(\mathbf c\odot R(\mathbf c)\). Ordinary [native primitive defects](../../lean/RKCert/ReviewedNative/GradedPrimitives.lean), at degrees four and five, respectively, give

$$
 \int_0^x R(X)\,dX=\int_0^x X R(X)\,dX=0 .
 \tag{5}
$$

Thus (5) concerns the genuine row with the original core coefficients removed individually. It uses no change of physical chronology.

## 3. A finite rational obstruction to the scalar equations

Put \(t\coloneqq1/x\), and take monic \(S,T\) defined by

$$
 R(xY)=\operatorname{lc}(R)\,x^{\deg R}Y S(Y),
 \qquad D(xY)=x^3 T(Y).
 \tag{6}
$$

The substitution \(X=xY\) is valid for either sign of \(x\). Each transformed integral is multiplied by a nonzero scalar power of \(x\), and the limits are oriented from 0 to 1 in (5) and from 0 to \(t\) in (4). In particular there is no restriction to \(x>0\). Equations (4)–(5) become

$$
 \int_0^1 Y S(Y)\,dY=\int_0^1 Y^2 S(Y)\,dY=0,\qquad
 \int_0^t Y^{k+1}S(Y)T(Y)\,dY=0\quad (k=0,\ldots,4).
 \tag{7}
$$

Since \(x\) is a root of \(R\) or \(D\), we have \(S(1)=0\) or \(T(1)=0\). The degree of \(S\) is two or three, and that of \(T\) is three. The first two identities in (7) force \(S=J_2\) in degree two, or \(S=J_3+uJ_2\) in degree three, where

$$
 J_2(Y)\coloneqq Y^2-\frac65Y+\frac3{10},\qquad
 J_3(Y)\coloneqq Y^3-\frac{12}{7}Y^2+\frac67Y-\frac4{35}.
 \tag{8}
$$

These monic polynomials satisfy both equations by direct integration. The homogeneous constant-plus-linear problem has positive definite moment matrix for weight \(Y\), hence no nonzero solution; this verifies the claimed uniqueness or affine span.

For completeness, form the matrix of the five equations on the coefficients of \(T\). If \(S(1)=0\), use columns corresponding to \(B=1,Y,Y^2,Y^3\); otherwise we must have \(T(1)=0\), and may use \(B=(Y-1),(Y-1)Y,(Y-1)Y^2\). The \(k\)-th entry of a column is

$$
 \sum_{a\ge0}\frac{[Y^a](S B)}{a+k+2}\,t^a.
 \tag{9}
$$

This divides a row of (7) only by \(t^{k+2}\), which is nonzero. In each case the column coefficients of the monic \(T\) form a nonzero kernel vector. Thus all maximal minors vanish. The [exact rational replay](check.py) clears rational denominators, divides out only a nonzero constant and the largest common power of \(t\) of each individual nonzero minor, and checks the following cases.

- Degree two, \(S(1)=0\): impossible, since \(J_2(1)=1/10\).
- Degree two, \(T(1)=0\): the ten stripped minors have gcd 1 in \(\mathbb Q[t]\).
- Degree three, \(S(1)=0\): \(u=-2/7\), and the five stripped minors have gcd 1 in \(\mathbb Q[t]\).
- Degree three, \(T(1)=0\): the exact reduced lexicographic Gröbner basis in \(\mathbb Q[u,t]\), with \(u>t\), consists of \((u-8/21)^3,\ t(u-8/21)^2,\ t^2(u-8/21),\ t^3\). In particular all the minors cannot vanish at \(t\ne0\).

The gcd and Gröbner computations take place over the rationals, not at selected primes, and the case disjunction does not require that the two root alternatives are disjoint. This contradicts (7), hence \(\ell_1\ne0\) is impossible in the stated chart. The case of a residual-null living origin is left open by this proof.
