# Transport of the measured order-nine conditions between Cauchy donors

For this construction it is unnecessary to search over the individual knots, weights, and central coefficient of the seven-stage donor **once its normalized Cauchy pole, contrast, and scale are fixed**. Two donors with the same such data have precisely the same reduced equations on a following block of measured rows. Keep the abscissae and coefficients among those new rows, and recompute their nine coefficients on the old rows by a linear solve. The two eighth-order conditions and four named ninth-order conditions then pass or fail together. In fact, after the eighth-order conditions and the first two ninth-order conditions hold, **one fixed quartic polynomial supplies a sufficient remaining condition**. In the nonsingular case given below it is also necessary.

This is a transport theorem for measured stage profiles, not an assertion of an order-fourteen tableau. It concerns the exceptional-clock Cauchy pilots, not the other abscissa in the [complete fixed-donor list](../dirk14-degree-nine-complete-nonaliased-ninth-pilots/README.md).

## Which donors are covered?

Use coordinates \(x=c/\lambda\), dividing \(A\) by the same nonzero scale. Thus the old clean abscissae are 0 and 1. Start with a seven-stage order-seven endpoint donor of the [Christoffel family](../../upper-bounds/rational/dirk_rational_seventh_order_endpoint_christoffel_seed_and_true_nonlinear_shared_pole_20261123.md), with output row \(\boldsymbol\beta^\top\), and append its output as physical row 8. In this note \(C=\operatorname{diag}(\mathbf x)\) in these normalized coordinates; \(m_i\coloneqq\boldsymbol\beta^\top\mathbf x^{\odot i}\), so \(m_i=1/(i+1)\) for \(0\le i\le6\). Write \(E_0,E_1\) for extraction at the original zero and clean unit rows. The two seed adjoint identities are
\[
 \boldsymbol\beta^\top A=\boldsymbol\beta^\top(I-C),\qquad
 \boldsymbol\beta^\top C A=\tfrac12\boldsymbol\beta^\top(I-C^2).                  \tag{1}
\]
Pad seed functionals by zeros on the two appended stages.

Append one [rank-preserving Cauchy pilot](../dirk14-degree-seven-cauchy-pilot-rank-five-old/README.md) at an off-seed abscissa \(r\). Its normalized contrast \(F\) and diagonal \(\sigma\) have the following properties on the first nine stages. On scalar polynomials and on all original nine-component columns, respectively,
\[
 F(X^n)=\alpha r^n-\sum_{j=0}^{n-1}r^j m_{n-1-j},\qquad
 FA=g_0 E_0+g_1 E_1+g_2\boldsymbol\beta^\top+g_3\boldsymbol\beta^\top C+\sigma F.       \tag{2}
\]
Here \(F\) is \((\mathbf e_9^\top-\eta)/v\), with \(\eta_i=v\beta_i/(x_i-r)\) on the original seven slots. Polynomial division proves the first identity. The second is the defining physical pilot-row identity. Its coefficients are fixed by \(r,\alpha,\sigma\): on polynomials of degree at most three its left side is \(F\) of the primitive from zero, with the four earlier functionals independent there. The two compatible branches for \(\alpha,\sigma\) need not have the same reduced equations.

Assume the five functionals in (2) are independent on scalar polynomials through degree four, annihilate the actual \(F_6\), and that \(\dim F_6=4\), \(F_7=F_6+\langle\mathbf d\rangle\), where \(\mathbf d=C^3\mathbf h\) and \(\mathbf h=A\mathbf x^{\odot2}-\mathbf x^{\odot3}/3\). Then they determine the unique polynomial of degree at most four representing each old column modulo \(F_6\). The hypotheses hold in both replayed donors. The Cauchy pilot has \(h_9=0\), and \(F(\mathbf d)=F(C\mathbf d)=0\): dividing a power difference by \(X-r\) reduces these identities to the seed moments of \(\mathbf h\) through degree three and its zero Cauchy evaluation. Assume \(D\coloneqq\boldsymbol\beta^\top C\mathbf d\ne0\). In the finite-pole family this follows from the nonzero seed amplitude: on the six nonzero knots, \(\beta_i h_i\) is a nonzero fixed multiple of \((x_i-r)/\prod_{k\ne i,\ x_k\ne0}(x_i-x_k)\). Its fourth moment is that multiple by Lagrange interpolation of the degree-five monic polynomial \(X^4(X-r)\).

## Seven columns independent of the donor's higher scalar moments

Normalize two original defect vectors by
\[
 \mathbf u\coloneqq\mathbf d/D,\qquad
 t\coloneqq\boldsymbol\beta^\top C^2\mathbf u,\qquad
 \mathbf v\coloneqq C\mathbf u-t\mathbf u.                                                \tag{3}
\]
Their pairs of values under \((\boldsymbol\beta^\top,\boldsymbol\beta^\top C)\) are \((0,1)\) and \((1,0)\). All their other old evaluations vanish. Thus these columns remove precisely the two old evaluations in which the unknown higher moments appear. Define
\[
 \begin{aligned}
 \mathbf s_6&\coloneqq\mathbf x^{\odot6}-m_7\mathbf u,&
 \mathbf s_7&\coloneqq\mathbf x^{\odot7}-m_7\mathbf v-m_8\mathbf u,\\
 \mathbf a&\coloneqq A\mathbf s_6-\mathbf x^{\odot7}/7,&
 \mathbf k&\coloneqq\mathbf a-(\boldsymbol\beta^\top\mathbf a)\mathbf v
                           -(\boldsymbol\beta^\top C\mathbf a)\mathbf u,\\
 \mathbf g&\coloneqq A\mathbf u+\mathbf v+(t/2)\mathbf u,&
 K&\coloneqq g_1+g_2/7+\sigma F(X^6)-F(X^7)/7 .
 \end{aligned}                                                                         \tag{4}
\]
The old values are given by the following table. Every entry depends only on the normalized Cauchy data; even \(F(X^7)\) uses moments only through six.
\[
\begin{array}{c|rrrrr}
 &E_0&E_1&\boldsymbol\beta^\top&\boldsymbol\beta^\top C&F\\\hline
 \mathbf x^{\odot5}&0&1&1/6&1/7&F(X^5)\\
 \mathbf s_6&0&1&1/7&0&F(X^6)\\
 \mathbf u&0&0&0&1&0\\
 \mathbf v&0&0&1&0&0\\
 \mathbf s_7&0&1&0&0&F(X^7)\\
 \mathbf k&0&0&0&0&K\\
 \mathbf g&0&0&0&0&g_3
\end{array}                                                                             \tag{5}
\]
For example (1) gives \(\boldsymbol\beta^\top A\mathbf u=-1\) and \(\boldsymbol\beta^\top C A\mathbf u=-t/2\), while (2) gives \(FA\mathbf u=g_3\). This proves the last row. Similarly \(F\mathbf a=K\) because \(F A\mathbf x^{\odot6}\) contains \(g_3m_7\), canceled by subtracting \(m_7 FA\mathbf u\). The other columns follow directly from (1)–(4).

On a suffix of measured stages with normalized abscissae \(y_i\), retain the lower-triangular block \(T\) of coefficients between suffix stages, including each new diagonal. Each new row can be restored on the nine old donor slots uniquely: integrate the five scalar polynomials of degree through four with the chosen suffix taps subtracted, and annihilate the four old \(F_6\) columns. If an old column has polynomial representative \(p\), and prescribed values \(f_i\) on the suffix, its row action is therefore
\[
 (A\mathbf f)_i=\int_0^{y_i}p(x)\,dx+\sum_{j\le i}T_{ij}\bigl(f_j-p(y_j)\bigr).       \tag{6}
\]
Exactness through size seven also requires the degree-five moment; this is precisely the first row of (5) with suffix values \(y_i^5\). Conversely this moment and annihilation of \(F_6\) give the actual size-through-seven conditions by extension and multiplication of the children.

Put \(j(y)=\lambda y J_6(1-\lambda y)\) and use the [Jacobi shape space](../dirk14-degree-nine-jacobi-ninth-rigidity/README.md) \(V=\operatorname{span}\{\lambda yJ_5(1-\lambda y),j(y),y j(y)\}\). The order-eight requirements are that \(\mathbf a,A\mathbf u\) on measured stages are \(\kappa j,\eta j\), respectively, for constants \(\kappa,\eta\). These are an invertible recombination of the two old profiles \(\boldsymbol\rho_6,A\mathbf d\). Once they hold, the seven suffix values for (5) are, in order,
\[
       y^5,\quad y^6,\quad0,\quad0,\quad y^7,\quad \kappa j(y),\quad\eta j(y).          \tag{7}
\]
The four named order-nine conditions are now that
\[
       A\mathbf v,\qquad A\mathbf s_7-\mathbf x^{\odot8}/8,\qquad
       A\mathbf k,\qquad A\mathbf g                                                       \tag{8}
\]
belong to \(V\) on the measured stages. In fact subtracting lower-order multiples of \(j\) and taking invertible linear combinations recovers \(AC\mathbf d,\boldsymbol\rho_7,A\boldsymbol\rho_6,A^2\mathbf d\). At the old clean unit stage the four values in (8) are \((1,-1/8,0,0)\); all vanish at the origin. Equations (5)–(7) prove the claimed transport for the full suffix, not just for one choice of three sites. As in the [four-profile theorem](../dirk14-degree-nine-four-measured-ninth-conditions/README.md), when the eight indicated physical defect columns are independent and there are at most seven unmeasured rows, the four ninth-order tests are sufficient for every original ninth-order tree, not merely necessary.

## One remaining quartic test

For a scalar polynomial \(p\), write its suffix quadrature residual as
\[
 R(p)_i\coloneqq\int_0^{y_i}p(x)\,dx-\sum_{j\le i}T_{ij}p(y_j).                         \tag{9}
\]
For this paragraph include 0 and 1 by putting \(R(p)_0=0\), \(R(p)_1=\int_0^1p\); the subscripts denote abscissae, not tableau indices. Assume the physical unit-anchor scale satisfies \(J_6(1-\lambda)=0\), so \(j(0)=j(1)=0\), as in both tested donors. Define
\[
              Q(X)\coloneqq X(X-1)(5X^2-5X+1).                                          \tag{10}
\]
This is, up to scale, the only quartic annihilated by \(E_0,E_1,\int,\int X\). Thus the last two rows of (5) have polynomial parts proportional to \(Q\).

Suppose the size-five scalar moment, the two eighth-profile conditions and the first two ninth-profile conditions above already hold. **If \(R(Q)\in V\), then both remaining ninth-profile conditions hold.** To see this, let \(p_5,p_6,p_u,p_v,p_7\) be the polynomial parts of the first five rows of (5). The six polynomials
\[
 p_u,\quad p_v,\quad Q,\quad X^5-p_5,\quad X^6-p_6,\quad X^7-p_7                          \tag{11}
\]
span \(X(X-1)\mathbb R[X]_{\le5}\): the first three are independent quartics-or-lower by their integrals and first moments, and the others have successive exact degrees. Their quadrature residuals all belong to \(V\), by (5)–(10): those of the last three are respectively zero, \(-\kappa j\), and minus the second profile in (8). In particular \(R(j)\in V\). The elementary polynomial identity in the normalization of the linked Jacobi source is
\[
 \lambda\int_0^y j(x)\,dx=
    \tfrac{3}{56}\lambda yJ_5(1-\lambda y)-\tfrac{3}{56}j(y)+\tfrac18\lambda y j(y).    \tag{12}
\]
It gives \(Tj\in V\) by (9), with zero values at the two original sites for the vector \(Tj\). Equation (6) now puts both remaining profiles in \(V\).

More precisely the last two values in (8) are \(K R(Q)/F(Q)+\kappa Tj\) and \(g_3 R(Q)/F(Q)+\eta Tj\). Hence if \(K\eta-g_3\kappa\ne0\), the single quartic condition is **equivalent** to the last two. No necessity is asserted on the singular branch. This makes searching over extra seed knots or over a new independent condition for each of the last two profiles unnecessary.

## Independent physical replay

The replay retains the three abscissae and all six suffix-to-suffix coefficients from the first seed's certified twelve-row partial construction. For each of two distinct seeds it restores the full physical rows from the original tree defects, checks (1), (2), (5) and (7), and independently enumerates all 85, 115 and 286 genuine profiles of sizes through seven, eight and nine. The seventh scalar moments differ by more than \(6\cdot10^{-7}\), yet all four transformed residuals agree. In each seed the first two vanish, the last two do not, and 48 individual ninth-order trees have certified nonzero residuals. The fixed quartic fails and \(K\eta-g_3\kappa\ne0\). Thus this particular failure cannot be fixed by exchanging the initial seven-stage seed at fixed pole, branch, scale, and measured suffix. The replay certifies nonvanishing by separation; equations above, not interval containment of zero, supply the identities. No unrestricted stage count changes, and the transport theorem is not formalized in Lean.

    sha256sum -c SHA256SUMS
    PYTHONDONTWRITEBYTECODE=1 SYMPY_GROUND_TYPES=flint python -B replay.py | diff -u expected.txt -
