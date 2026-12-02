# Seven original zero weights force a six-node Gaussian residue rule

**Scope.** Let a real strictly explicit Runge–Kutta tableau have eighteen physical stages and ordinary order twelve. Assume the true pure sextic rank is six. Its first reflected residual is not a clock eigenrow, and its actual second adjoint space is not clock invariant. In the visible stable cyclic alternative, suppose exactly seven original weights are zero. Then the physical origin has zero weight and zero first residual. Exactly twelve physical sites have nonzero first residual: nine with nonzero ordinary weight and three raw sites. The two remaining ordinary living sites have positive weights and sit at distinct Gaussian abscissae. Four additional, virtual Gaussian masses arise as exact scalar residues of the nine physical living sites with active first residual. This is a written structural theorem, not a width-eighteen exclusion or an end-to-end Lean certificate.

Use one-based physical indices. Let \(E_j\) and \(F_j\) be the genuine grade-\(j\) numerical and pure spaces (rooted size at most \(j+1\)). Let

$$
\mathbf c\coloneqq A\mathbf 1,\qquad
C\coloneqq\operatorname{diag}(\mathbf c),\qquad
\boldsymbol\ell^{\mathsf T}\coloneqq\mathbf b^{\mathsf T}\!A-\mathbf b^{\mathsf T}(I-C).
\tag{1}
$$

A site is **active** when \(\ell_i\ne0\), and **raw** when \(b_i=0\). These are properties of original physical coefficients, not of sums at a common abscissa.

## 1. Exact physical sites and the literal origin

The [visible mask](../erk12-native-actual-cyclic-raw-dichotomy/README.md) and [physical raw count](../erk12-native-actual-cyclic-raw-census/README.md) give an invariant core \(U\), of dimension \(u\le3\), supported on precisely the nonorigin simultaneously raw and residual-null sites. There are at most \(2u\) nonorigin raw sites and \(2u+1\) raw sites altogether. Therefore \(u=3\), the origin is raw, and the six nonorigin raw sites consist of the three core sites and exactly three active raw sites. The true head has length two. For a true head \(\mathbf w\) we have

$$
F_4=U+\mathbb R\mathbf w,\qquad
F_5=U+\mathbf w\,\mathcal P_1(\mathbf c),\qquad
F_6=U+\mathbf w\,\mathcal P_2(\mathbf c),
\tag{2}
$$

where \(\mathcal P_j\) consists of scalar polynomials of degree at most \(j\), with coordinatewise evaluation and multiplication. The [rank-four quartic theorem](../erk12-native-cyclic-rank-two-quartic-four/README.md) gives the first equality. The same visible mask gives a nonzero polynomial \(P_0\) of degree at most three such that

$$
 b_i w_i=\ell_i P_0(c_i) \qquad\text{at every original site }i.
\tag{3}
$$

This is the existing reflected profile after the affine substitution \(X\mapsto1-X\), which does not change its degree.

Here is the active-clock distinctness needed below. The [true cyclic flag](../erk12-cyclic-native-flags/README.md) gives \(\operatorname{Ann}(E_6)=\boldsymbol\ell^{\mathsf T}\mathcal P_4(\mathbf c)\), since reflection is an invertible affine substitution. If \(\mathbf f\in E_4\) and \(\mathbf v\in E_6\), their coordinatewise product lies in \(E_{10}\), and \(\boldsymbol\ell^{\mathsf T}\) annihilates \(E_{10}\). Thus coordinatewise multiplication of \(\boldsymbol\ell\) by \(\mathbf f\) is a row of that fourth-degree band. On the active physical coordinates, \(\mathbf f\) is a scalar polynomial in \(\mathbf c\) of degree at most four. In particular, \(\mathbf w\in F_4\) has the form

$$
 w_i=R(c_i)\quad\text{if }\ell_i\ne0,\qquad \deg R\le4.
\tag{4}
$$

Two active sites at the same abscissa agree on \(\mathbf w\) by (4), on all of \(U\) because neither belongs to the core support, and on every scalar clock polynomial. By (2) and [scalar-plus-pure decomposition](../../lean/RKCert/ReviewedNative/GradedSeparation.lean), they agree on all of \(E_5\). This contradicts the [onto restriction to each entire physical fibre](../erk12-cyclic-native-fibres/README.md) unless the sites coincide. So all active sites have distinct abscissae. The scalar columns in \(E_{10}\) give \(\sum_i\ell_i c_i^k=0\) for \(0\le k\le10\). Therefore the number \(m\) of active sites is at least twelve: otherwise the Vandermonde matrix on those distinct abscissae forces every active residual coefficient to vanish.

By (3), the three active nonorigin raw abscissae are three distinct roots of \(P_0\), hence are all its roots and it has degree three. If the physical origin were active, its abscissa would be distinct from the other active abscissae and would supply a fourth root. Thus the origin is residual-null. The exact sixth annihilator now shows that the literal origin axis \(\mathbf e_1\) lies in \(E_6\) and is wholly raw.

## 2. The Legendre model factors through the genuine head

By the [native lost-origin model](../erk12-eighteen-native-legendre-six-model/ERK12WidthEighteenLegendreSixModel.lean), the scalar model of the original raw column \(\mathbf e_1\) is the shifted Legendre polynomial \(L_6\) with \(L_6(0)=1\). For some \(\mathbf u\in U\) and \(Q\in\mathcal P_2\),

$$
 \mathbf e_1-L_6(\mathbf c)=\mathbf u+\mathbf w\,Q(\mathbf c).
\tag{5}
$$

At every active physical coordinate, the origin indicator and the core both vanish, and (4) applies. Hence \(L_6+RQ\), of degree at most six, vanishes at all \(m\ge12\) distinct active abscissae. Thus \(L_6=-RQ\) identically, with \(\deg R=4\) and \(\deg Q=2\). The [checked real Legendre root theorem](../erk12-eighteen-native-gauss-real-root-boxes/README.md) gives six distinct real roots in \((0,1)\). Both factors therefore split with simple real roots and their root sets are disjoint.

At a residual-null living site, \(w_i=0\) by (3). It is neither the raw origin nor a core site, so (5) gives \(L_6(c_i)=0\). There are eleven total living physical sites, \(m-3\) of them active, so there are exactly \(14-m\le2\) residual-null living sites. The argument does not presume their abscissae distinct. At an active living site, \(P_0(c_i)\ne0\) because the three roots of \(P_0\) are the three other, distinct active raw abscissae. By (3) and (4) this gives \(R(c_i)\ne0\).

## 3. The exact scalar residue replacement

Define the monic active and active-living hulls and the residual numerator by

$$
 H(X)\coloneqq\prod_{\ell_i\ne0}(X-c_i),\qquad
 W(X)\coloneqq\prod_{\ell_i b_i\ne0}(X-c_i),\qquad
 N(X)\coloneqq\sum_{\ell_i\ne0}\ell_i\,\frac{H(X)}{X-c_i}.
\tag{6}
$$

All factors use distinct real abscissae. In particular \(N(c_i)=\ell_i H'(c_i)\) on the active sites, so \(N\ne0\). The eleven vanishing moments of \(\boldsymbol\ell\) show \(\deg N\le m-12\): the expansion of \(N/H=\sum_{\ell_i\ne0}\ell_i/(X-c_i)\) at infinity has its coefficients of \(X^{-1},\ldots,X^{-11}\) equal to zero. The three active raw abscissae are exactly the roots of \(P_0\), so \(H=P_0W/\operatorname{lc}(P_0)\).

At an active living site the derivative of this factorization is \(H'(c_i)=P_0(c_i)W'(c_i)/\operatorname{lc}(P_0)\). Both \(P_0(c_i)\) and \(R(c_i)\) are nonzero there. Thus (3) gives

$$
 N_0\coloneqq\operatorname{lc}(P_0)N,\qquad
 b_i=\frac{N_0(c_i)}{R(c_i)W'(c_i)}
 \qquad(\ell_i b_i\ne0).
\tag{7}
$$

The polynomials \(W\) and \(R\) have only simple real roots and have no common root. For any polynomial \(f\) of degree at most eleven, \(N_0 f\) has degree at most \(m-1\), whereas \(RW\) has degree \(m+1\). The coefficient of \(X^{-1}\) in the partial fraction expansion of \(N_0 f/(RW)\) is therefore zero. Computing it as the sum of the residues at those simple roots proves

$$
 \sum_{\ell_i b_i\ne0} b_i f(c_i)
   =\sum_{R(a)=0}\omega_a f(a),\qquad
 \omega_a\coloneqq-\frac{N_0(a)}{R'(a)W(a)}.
\tag{8}
$$

This equality does not assume that an active living abscissa avoids a root of \(Q\). It only uses the proved disjointness of \(W\) and \(R\).

The four virtual abscissae in (8), together with the \(14-m\) original residual-null living sites, pay every ordinary scalar quadrature moment through degree eleven. If their union contained fewer than six distinct real abscissae, the square of its nonzero monic hull would have degree at most ten and evaluate to zero on every quadrature site, despite its strictly positive integral on \([0,1]\). Thus there are exactly six distinct abscissae, \(m=12\), and the two original residual-null living sites occupy the two \(Q\)-roots, distinct from the four \(R\)-roots. There are nine active living sites and three active raw sites. The previous numerator bound makes \(N\) a nonzero constant. Exactness on the squared degree-five cardinal polynomials gives strictly positive mass at each of the six Gaussian nodes. These are therefore the unique six-node Gaussian weights.

It follows, in addition, that \(W\) has an odd number of roots between any two consecutive roots of \(R\). Indeed, the positive weights in (8) and the nonzero constant \(N_0\) force the sign of \(W\) at the ordered \(R\)-roots to alternate, as the sign of \(R'\) alternates there. This constrains numerical abscissae, not their physical stage order.
