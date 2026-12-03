# A single eighth-rank increase excludes the zero-partner fourth fit

Consider a real 25-stage explicit Runge–Kutta tableau of ordinary order sixteen. Use grades equal to tree order minus one and the pure ranks \(f_j\) of the [full-fibre reconstruction](../erk16-width25-eighth-nine-literal-two-first-seed-labels-complete/README.md). Suppose \(f_8=9\), the first reverse seed has exactly two numerical labels, and \(E_7\) is uniform on each of its two full physical first-seed fibres. Delete their two finishers as in that reconstruction. Write \(B,\boldsymbol\beta,\mathbf h\) for the resulting 23-stage matrix, output weights, and cyclic row. Use the reflected clocks \(y_i=1-c_i\). Let \(I\) be the physical support of \(\mathbf h\), and \(H\) the coordinate space of nonorigin axes with \(h_i=\beta_i=0\).

Assume all numerical \(h\)-pools vanish and the actual fourth fit is nonzero with zero partner. **Then \(f_7=8\) is impossible.** No physical terminal is assumed literal or of unit abscissa. In particular the result applies to the open branch without a live weight after the last \(h\)-site. It does not exclude \(f_7=7\) with zero partner, a zero fourth fit, or nonuniform original fibres.

The idea is to locate the live exterior abscissae before testing the unknown quartic. One rank of growth makes the ordinary polynomial associated to each live exterior coordinate axis an interpolation polynomial on all such stages. A genuine exterior unit stage fixes one polynomial explicitly and places all the physical evaluations on a single Gauss–Lobatto grid.

## 1. The quartic and an exterior unit stage

The [low-fit theorem](../erk16-width25-eighth-nine-two-first-seed-double-crop-low-fits/README.md) with the [full-fibre product transfer](../erk16-width25-eighth-nine-literal-two-first-seed-labels-complete/README.md#3-transfer-the-low-weighted-tests-and-the-original-terminal-debit) gives a nonzero \(Q\) of degree at most four, and \(\mathbf w\in F_4\), such that
\[
 h_i w_i=h_iQ(y_i),\qquad \beta_i w_i=0 . \tag{1}
\]
In particular \(\beta_iQ(y_i)=0\) on \(I\). Define the contrast row by
\[
 V_i\coloneqq\beta_iQ(y_i). \tag{2}
\]
Whenever \(i\notin I\) and \(\deg M\le2\), the true reverse formula is
\[
 \sum_j B_{ji}M(y_j)V_j
       =\beta_i\int_0^{y_i}M(Y)Q(Y)\,dY. \tag{3}
\]
The scalar quadrature of \(\boldsymbol\beta\) is exact through degree fifteen in the forward or reflected variable. These are transferred original conditions, not a claim of order sixteen for the crop.

At least four distinct **nonzero** reflected labels carry nonzero \(V_i\). Otherwise let \(Z\) be the monic hull of those at most three labels. Scalar quadrature gives zero for the integral of \(Y[Q(Y)Z(Y)]^2\): its weighted value vanishes at every stage and its degree is at most fifteen. Its integral over \([0,1]\) is strictly positive since \(QZ\ne0\).

Moreover some physical \(V_i\ne0\) must have \(y_i=0\). Otherwise let \(v\) be the physically last contrast label, and \(r\) the last contrast with a different label. Both are nonzero. Use \(1,Y,Y^2\) at \(v\) and \(Y-v,Y(Y-v)\) at \(r\) in (3). All later physical contributions vanish, including repeats of \(v\). The [unweighted five-row calculation](../erk16-width25-eighth-nine-four-first-seed-sites-blind-four-ordered/README.md#2-the-positive-quadratic-after-exact-normalization) reduces the remaining two equations on two Legendre columns to determinant \(x^4(x-1)^6(10x^2-15x+6)/9\), with \(x=r/v\ne0,1\). It cannot vanish over the reals since \(40(10x^2-15x+6)=(20x-15)^2+15\). This would force \(Q=0\).

## 2. One exterior unit fixes the grid

By the exact midpoint annihilator \(E_8^\perp=\mathbf h\odot\mathbb R[Y]_{\le4}(\mathbf y)\), every exterior axis is in \(E_8\). Every \(F_7\) column vanishes at **every** live exterior coordinate: its componentwise product with any \(E_8\) column is a pure test of order at most sixteen, and the \(F_7\) factor is uniform on the full original fibres. Thus its \(\boldsymbol\beta\)-weighted row lies in that annihilator. If \(F_7\) were invariant under the clock, the [forward Hermite gain](../erk-native-paid-forward-primitives-and-hermite/README.md) would give an increase of at least four into \(F_8\); the assumed increase is one. Hence \(F_8=F_7+CF_7\), and **\(F_8\) also vanishes at every live exterior coordinate**.

Take an exterior contrast \(t\) from Section 1 with \(y_t=0\), so \(c_t=1\). Write its axis in the separated \(E_8\) decomposition as \(p(\mathbf c)\) plus an \(F_8\) column. The strict origin gives \(p(0)=0\), and \(p(c_i)=\delta_{it}\) at every live exterior stage. In particular \(p(1)=1\). The transferred original pure moments give
\[
 \int_0^1 X^j p(X)\,dX=\beta_t,\qquad 0\le j\le7 . \tag{4}
\]
The unique such anchored polynomial of degree at most eight is \(p(X)=\beta_t X L_8'(X)\), where \(L_8\) is shifted Legendre normalized at one. Integration by parts verifies (4) by degree-seven orthogonality; uniqueness follows from positivity of the \(X\)-weighted Gram matrix on polynomials of degree at most seven. Since \(L_8'(1)=72\), the weight is \(\beta_t=1/72\).

Consequently every live exterior stage lies on the nine-point Lobatto grid consisting of the endpoints and the seven roots of \(L_8'\). The grid is invariant under reflection, so it is also the grid for \(y_i\). Distinct live exterior stages must have distinct labels: the polynomial component of either one's axis takes values 1 and 0 there by the same \(F_8\)-vanishing. No step treats \(t\) as the physical last stage.

## 3. Every missing contrast node is a root of the quartic

The six or more distinct \(h\)-labels each cost at least two physical sites because all signed \(h\)-pools vanish. Also \(\dim H\ge3\) by the low-fit theorem. The contrast is disjoint from \(I,H\), so it uses at most \(23-12-3=8\) physical positions. At least one grid label is missing from the contrast. Reflected zero is not missing by Section 1.

For each missing node \(u\), take its degree-eight cardinal polynomial on the nine grid nodes. Its product with \(Q\) has degree at most twelve. The transferred ordinary quadrature integrates this product to zero because the contrast has no support at \(u\). The nine-point Lobatto rule integrates it to the fixed weight of \(u\) times \(Q(u)\). Thus \(Q(u)=0\). For completeness, the fixed rule is exact through degree fifteen: division by \(Y(Y-1)L_8'(Y)\) leaves a remainder of degree at most eight, and integration by parts and Legendre orthogonality kill the hull times every polynomial of degree at most six. Its weights are nonzero: at an interior node use \(Y(1-Y)\) times the squares of the six other interior factors; at an endpoint use \(Y\) or \(1-Y\) times \((L_8')^2\). These positive-integral polynomials of degree at most fifteen vanish at every other node.

If **two or more** nodes are missing, choose two \(u,w\). Let \(v\) be the last nonzero reflected contrast label and \(r\) the last such contrast with a different label. The multipliers \(Y,Y^2\) at \(v\) and \(Y(Y-v)\) at \(r\) in (3) kill all later contributions, including the reflected-zero site. Thus
\[
 \int_0^v YQ(Y)\,dY=\int_0^v Y^2Q(Y)\,dY
 =\int_0^r Y(Y-v)Q(Y)\,dY=0,\qquad Q(u)=Q(w)=0 . \tag{5}
\]
The four grid nodes \(u,w,v,r\) are distinct and nonzero, with the endpoint 1 allowed. The exact check in Section 5 shows that (5) has no nonzero quartic solution.

## 4. One missing node: both physical orders of the unit

If just one node is missing, eight distinct exterior contrast stages saturate the physical budget. Hence \(|I|=12\) and \(\dim H=3\). By the [blind-three forward comparison](../erk16-width25-eighth-nine-four-first-seed-sites-blind-three-positive/README.md#1-the-genuine-forward-mask-and-the-true-contrast), \(H=F_4\cap H\): a nonzero fit requires \(f_4\ge4\), since otherwise \(F_4=F_3+CF_3\subset H\), and the fit kernel has codimension one. With \(q(X)=Q(1-X)\), subtract from \(q(\mathbf c)-\mathbf w\) its component on the blind axes. This gives \(\boldsymbol\theta\) vanishing on \(I,H\) and taking \(q(c_i)\) at every exterior contrast. At each of these live exterior receivers the true forward comparison gives
\[
 \sum_j B_{ij}M(c_j)\theta_j=\int_0^{c_i}M(X)q(X)\,dX,\qquad
                  \deg M\le2. \tag{6}
\]
Only the genuine grades through \(F_7\) enter this comparison.

The physical origin cannot be in \(I\). Otherwise purity in (1) gives \(q(0)=0\). Write \(q=X\bar q\), with \(\deg\bar q\le3\). Use \(1,X,X^2\) in (6) at the first nonzero support clock \(a\), and \(X-a,X(X-a)\) at the first different one; all earlier support is suppressed. The resulting three and two weighted primitive conditions on \(\bar q\) are the [paid cubic obstruction](../erk16-paid-physical-weak-ingress/README.md#4-the-cubic-gate-and-the-remaining-forward-replacements). Both nonzero support clocks exist by Section 1. This contradiction puts the origin among the eight live exterior contrasts, at reflected label 1, because \(H\) excludes the origin by definition. The missing node \(u\) is therefore proper.

Let \(s,v\) be the reflected labels of the physically first and last **proper** contrasts. They exist and are distinct. If the unique forward unit stage occurs before the first proper contrast, the forward masks \(X,X^2\) at the unit see no earlier support except the origin. The three reverse masks \(1,Y,Y^2\) stop at \(v\). This is the early-unit five-row system checked below.

Otherwise the same two forward masks at \(s\) kill the origin, and the two reverse masks \(Y,Y^2\) at \(v\) kill the unit. Changing variables in the forward moments gives
\[
 \int_s^1(1-Y)^jQ(Y)\,dY=\int_0^v Y^jQ(Y)\,dY=0
       \quad(j=1,2),\qquad Q(u)=0 . \tag{7}
\]
Here \(s,v,u\) are distinct proper nodes. Both chronologies are excluded by the following exact check.

## 5. Exact replay and remaining cases

The standard-library replay.py rebuilds \(L_8'\) by Rodrigues' coefficient formula, checks seven simple proper roots at the split prime 1033, and evaluates all determinants in the monomial basis through degree four. It tests all \(8\cdot7\binom62=840\) systems (5), all 210 systems (7), and the seven systems from the early-unit alternative. Their determinant products mod 1033 are 117, 726, and 921 respectively. Run:

    python3 -B replay.py | diff -u replay.expected.txt -

All grid nodes are algebraic and integral at places over 1033 since the leading coefficient of \(L_8'\) is a unit there. The simple reduction and endpoint checks keep distinct choices distinct, and the moment denominators are units there. The modular determinants therefore prove the fixed-grid nonsingularities over the reals without reducing an unknown real tableau.

In the uniform zero-\(h\)-pool no-late chart, the nonzero-partner [large](../erk16-width25-eighth-nine-two-first-seed-zero-pools-affine-gauss-exit/README.md) and [small](../erk16-width25-eighth-nine-two-first-seed-zero-pools-affine-small/README.md) cases were previously excluded. The new result forces **zero fourth fit whenever \(f_7=8\)**. Conversely if \(f_7=7\), the intermediate ranks are flat and the [flat-rank proof](../erk16-width25-eighth-nine-two-first-seed-double-crop-repeat-exit/README.md) forces a positive fourth fit and \(m-n\le6\), where \(m\) is the number of physical \(h\)-sites and \(n\ge6\) their number of labels. Zero pools give \(m\ge2n\), hence \(m=12,n=6\), and the partner then must be zero. Neither of these two surviving branches is excluded here. The real ERK16 stage lower bound is still 25.
