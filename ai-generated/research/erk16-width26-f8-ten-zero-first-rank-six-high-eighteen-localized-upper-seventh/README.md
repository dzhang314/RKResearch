# The localized upper-capacity case needs seventh-grade rank eight

Take the original real width-26 strictly explicit order-sixteen tableau of the [seed-only eighteen-site hull reduction](../erk16-width26-f8-ten-zero-first-rank-six-high-eighteen-seed-only-hulls/README.md). In its remaining **upper** capacity, \(f_8=10\), the first reverse seed is zero, \(\dim L_6=6\), the quadratic reverse seed \(\mathbf d\) has at least fifteen numerical labels on eighteen physical sites, and \(P=E_8^\perp\) is seed-supported. Here \(q=h-3=2\), there are five distinct live offseed clocks including the literal origin and terminal, and \(J\) is their monic quartic complement in the fixed nine-point Lobatto hull. The extra in \(P=D_6+\mathbb R\mathbf h_{\rm loc}\) is supported at one numerical seed clock \(\xi\) and has zero sum; it appears with nonzero coefficient in the ordinary fit of \(J\). The actual silent offseed kernel \(K\) has rank two, is invariant under \(C=\operatorname{diag}(\mathbf c)\), and lies in their three-dimensional physical axis space \(S\).

Then \(f_7\ne7\). As the original ranks satisfy \(7\le f_7\le8\), any surviving tableau in this case must have \(f_7=8\). The first clock and late seed-block restrictions below hold also at \(f_7=8\). They do not exclude that alternative, the lower-capacity quintic, or an entire physical width.

## 1. Determine the two exceptional clocks

Let \(\mathbf u\in F_4\) have uniform seed trace \(J\), and let \(a,b\) be the clocks of the first positive and penultimate live offseed rows in physical order. Write \(i_b\) for the physical index of the latter. These are distinct proper Lobatto nodes. As all \(F_7\) reads vanish on the live offseed rows, the actual \(A K\subset F_5\) reads there vanish. The real action of \(C\) on the one-dimensional quotient \(S/K\) is multiplication by a clock \(\zeta\), and the actual silent component of \(\mathbf u\) has nonzero quotient: otherwise applying the genuine first mask \(XJ\) at \(a\) would give the nonzero fixed-grid primitive equal to zero.

More explicitly, for \(j=1,2\) the true vector \(C^j\mathbf u\) is in \(F_{4+j}\subset F_6\) and its actual advance is zero on live offseed rows. Its seed trace is \(X^jJ\). Its silent offseed inputs have quotient equal to \(\zeta^j\) times that of \(\mathbf u\). The only earlier live offseed input at \(a\) is at clock zero (its mask vanishes). Thus the actual degree-at-most-six forward primitive at \(a\) gives
\[
 \int_0^a X^jJ(X)\,dX=-\alpha\zeta^j,\qquad
 \zeta=\frac{\int_0^a X^2J(X)\,dX}{\int_0^a XJ(X)\,dX},
\]
where \(\alpha\) denotes the common scalar read of the silent component up to a fixed normalization. The attached exact test pays the denominator.

For the reverse port, the ordinary fit of \(\mathbf u\) is \(\mathbf dP_0(\mathbf c)+\beta\mathbf h_{\rm loc}\), with \(\beta\ne0\) and \(\deg P_0\le2\) by its three true clock marks into \(F_7\). For \(Q=(1-X)J\) and \(Q=X(1-X)J\) the degree is at most six; the true reflected scalar credits through degree six lie in \(D_6\) and vanish offseed. In the seed part of the reflected read, multiplying \(P_0\) by the corresponding factor gives degree at most four and hence its \(N=A^\mathsf T\) advance lies in \(ND_5\subset D_6\). The localized part is just multiplied by that factor at \(\xi\). The only later live offseed site is the terminal, killed by \(1-X\). Consequently
\[
 \xi=\frac{\int_b^1 X(1-X)J(X)\,dX}{\int_b^1(1-X)J(X)\,dX},
 \qquad
 b_{i_b}\int_b^1(1-X)J(X)\,dX
             =\beta(1-\xi)(N\mathbf h_{\rm loc})_{i_b}.
\]
The attached exact dyadic replay checks both denominators and the noncoincidence of the ratios for every choice of four proper roots of \(J\) and every ordered distinct pair \((a,b)\) in the complementary proper roots. There are \(210\) checks of each. It also checks the separation of each ratio from each of the nine fixed Lobatto points, \(1890\) checks per ratio. Hence \(\xi\ne\zeta\), neither clock is a Lobatto node, and the late reflected read \((N\mathbf h_{\rm loc})_{i_b}\ne0\).

## 2. Earn a true pure indicator at \(\xi\)

The [upper-capacity rank reduction](../erk16-width26-f8-ten-zero-first-rank-six-high-eighteen-seed-only-hulls/README.md#4-the-separate-localized-upper-capacity) supplies an actual nonuniform \(\mathbf v\in F_4\) with \((C-\xi I)\mathbf v\in K\), and \(F_3\subset K+\mathbb R\mathbf v\). All its live offseed reads are zero. On the silent quotient \(S/K\), \((C-\xi I)\) acts by the nonzero scalar \(\zeta-\xi\), so the entire silent offseed component of \(\mathbf v\) lies in \(K\); subtract it. The resulting \(\mathbf v\) is seed-supported, nonzero, and supported only at \(\xi\).

Both \(\mathbf d\odot\mathbf v\) and \(\mathbf b\odot\mathbf v\) lie in the genuine \(P\). Since they are supported only at \(\xi\), their degree-five polynomial parts vanish on at least fourteen other seed labels. Thus
\[
             \mathbf d\odot\mathbf v=\tau\mathbf h_{\rm loc},
           \qquad \mathbf b\odot\mathbf v=\nu\mathbf h_{\rm loc},
                        \qquad \tau\ne0 .
\]
On each physical nonzero coordinate of \(\mathbf v\) this says \(b_i/d_i=\nu/\tau\), independent of the coordinate. But the actual seed fit for \(J\) gives
\[
       J(\xi)\frac{b_i}{d_i}=P_0(\xi)+\frac{\beta}{\tau}v_i .
\]
Since \(\beta\ne0\), the nonzero \(v_i\) are all the same constant. After scaling \(\mathbf v\) is the true indicator \(\mathbf1_B\) of an original subset \(B\) of the seed fibre \(\xi\). Its separate ordinary and quadratic signed sums are zero by those weighted fits. There are between two and four physical elements of \(B\): its \(\mathbf d\)-sum is zero with all entries nonzero, and eighteen physical seed sites in at least fifteen labels allow at most four at one label. Since \(N\mathbf h_{\rm loc}\) has a nonzero read at the penultimate live offseed row, at least one member of \(B\) is physically later and has a nonzero tap from that row. No sign or positivity of \(b_i\) on this block is assumed.

Write \(V=K+\mathbb R\mathbf1_B\). This is a true invariant rank-three subspace, contained in \(F_4\), with \(F_3\subset V\). The actual spaces include \(V+ \operatorname{span}(\mathbf u,C\mathbf u,\ldots,C^j\mathbf u)\) at grade \(4+j\). These sums have rank \(4+j\) for \(0\le j\le3\): on all numerical seed labels other than \(\xi\), the head traces are \(J(X)X^j\), independent on the more than \(j\) nonzero labels there. If \(f_7=7\), strict growth forces equality at all those four grades.

## 3. Pass to a causal quotient at rank seven

Suppose now \(f_7=7\). Realize the quotient by \(V\) on retained physical positions. On the three silent offseed sites, \(S/K\) has dimension one, with defining functional \(\ell\) supported only on the clock \(\zeta\), since \(\ell C=\zeta\ell\). Retain its latest nonzero position \(j_*\), with read \(\ell/\ell(e_{j_*})\), and remove the other two silent coordinates. In \(B\), drop the earliest representative \(i_0\) and take, for each later member \(i\), the read \(x_i-x_{i_0}\). Retain all other coordinates unmodified. The resulting map \(\Pi\) has kernel \(V\), commutes with the clock action on these retained labels, and uses only original indices not later than the named row. The section \(R\) that fills the removed coordinates with zero and the retained ones with their input values has \(\Pi R=I\) and commutes with clock. Thus \(T=\Pi A R\) is strictly lower triangular in the retained physical order: an output row uses only original indices at most its index, and an input column affects only indices at least its own.

Subtract \(J(\xi)\mathbf1_B\) from \(\mathbf u\) if needed, so its values on \(B\) are zero. Set \(\boldsymbol\lambda=\Pi\mathbf1\), \(\mathbf x\) equal to the numerical clock on each quotient read, and \(\mathbf g=\Pi\mathbf u\). At a given numerical clock keep the first nonzero \(g\)-read and subtract a multiple of that earlier read from each later nonzero \(g\)-read at that same clock, making them zero. Adjust \(R\) by the causal inverse of this retained-coordinate change. This still commutes with clock and preserves strictness of \(T\). It leaves all previously zero \(g\)-reads unchanged, in particular the live offseed rows. Call a row with \(g_i\ne0\) a head, and a row with \(g_i=0\) clean. The heads now have distinct clocks. Among all heads, at most two have \(\lambda_i x_i^2=0\): outside the single retained silent read \(\boldsymbol\lambda\) was one at every original head (the differences on \(B\) have \(g=0\)); among the distinct clocks at most one is zero.

Write scalar powers and their products with \(\boldsymbol\lambda,\mathbf g\) componentwise. The exact quotient equations are
\[
\begin{aligned}
 T(\boldsymbol\lambda\odot\mathbf x^{\odot m})
    &=\frac{\boldsymbol\lambda\odot\mathbf x^{\odot(m+1)}}{m+1}
                     +\mathbf g\odot\pi_m(\mathbf x),
                      &&1\le m\le5,\quad\deg\pi_m\le\max(1,m-3),\\
 T(\mathbf g\odot\mathbf x^{\odot j})
    &\in\mathbf g\odot\mathbb R[X]_{\le j+1}(\mathbf x),
                      &&0\le j\le2 .
\end{aligned}
\]
Indeed every reconstruction error is in \(V\), with \(AV\subset F_5\), whose quotient is \(\mathbf g\mathbb R[X]_{\le1}(\mathbf x)\). The true degree-\(m\) scalar primitive discrepancy is in \(F_{m+1}\); its quotient is zero up to grade three and \(\mathbf g\mathbb R[X]_{\le m-3}(\mathbf x)\) thereafter. Each \(\mathbf g\) input lifts from \(C^j\mathbf u\in F_{4+j}\) and advances to \(F_{5+j}\), where the stated cyclic flag is exact. This proves both identities on the original quotient, without replacing the tableau by an order-equivalent smaller one.

## 4. Four-head Hermite obstruction

Take the first clean row with \(\lambda_i x_i\ne0\). One exists among the proper live offseed rows. All earlier clean scalar inputs \(\lambda_j x_j^m\) vanish for \(m\ge1\). The true row annihilates the three head probes \(g_j x_j^\ell\), \(0\le\ell\le2\). If it had at most three preceding heads, their coefficients would all vanish by Vandermonde, since their clocks are distinct, contradicting its scalar value \(\lambda_i x_i^2/2\). Thus there are at least four preceding heads.

Use the first \(n\) of those heads, for \(n=3,4\), and also \(5\) if a fifth head precedes the clean row. Write \(\Lambda_n(X)=\prod_{i=1}^n(X-x_i)\), \(\rho_i=\lambda_i/g_i\), and \(k_i=\rho_i x_i^2\). Scale the head block by dividing output rows by \(g_i\) and multiplying input columns by \(g_i\). Its top Newton coefficient on the first \(n\) heads is some \(t_n\) times the top Newton coefficient of the first \(n-1\) input heads: strictness omits the last input, and the actual advance of each head monomial of degree at most \(n-3\) has degree at most \(n-2\). These inputs exist up through degree two. The scalar corrections have degree below \(n-1\) for \(m\le n\), so taking these top coefficients for \(m=1,\ldots,n\) gives
\[
  \sum_{i=1}^n
     \frac{k_i H(x_i)-t_n\rho_i(x_i-x_n)(X^2H)'(x_i)}
                                                        {\Lambda_n'(x_i)}=0,
                \qquad \deg H\le n-1 .
\]
At most two \(k_i\) vanish; in each of \(n=3,4,5\) some is nonzero. Thus \(t_n\ne0\), as otherwise interpolation would make all \(k_i=0\).

For clarity, the resulting Hermite comparison is proved explicitly, in the form of the [related five-head argument](../erk16-low-label-forward-three-invariant-hermite/README.md). The displayed functional is represented by the sum of the residues at the finite poles of
\[
              \frac{H(X)B_n(X)}{\Lambda_{n-1}(X)^2(X-x_n)}
\]
for a unique polynomial \(B_n\) of degree at most \(n-2\). The underlying jet space has \(2n-1\) coordinates, double at the first \(n-1\) sites and simple at the last. The \(n\) polynomial tests are independent there by evaluation. Each such rational function has zero residue at infinity in that test degree, and the \(n-1\) numerator coefficients give independent functionals (their values at the \(n\) sites are read by the derivative coefficients at the double sites and by the value at the last). This proves the representation. Comparing the two coefficients at each pole gives
\[
\begin{aligned}
 B_n(x_i)&=-t_n k_i\Lambda_n'(x_i)\quad (i<n),&
 B_n(x_n)&=k_n\Lambda_n'(x_n),\\
 \frac{B_n'(x_i)}{B_n(x_i)}
   &=\frac{\Lambda_n''(x_i)}{\Lambda_n'(x_i)}
               +\frac2{x_i}-\frac{1+1/t_n}{x_i-x_n}
                          &&(i<n,\ k_i\ne0).
\end{aligned}
\]
At a double site with \(k_i=0\), both coefficients of its functional vanish: this holds whether \(x_i=0\) (the \(X^2H\) derivative vanishes) or \(\lambda_i=0\). Hence \(B_n,B_n'\) both vanish there. In the nonzero ratio formula the ratio of the value coefficient to the derivative coefficient in the displayed test is \(2/x_i-1/[t_n(x_i-x_n)]\); the remaining denominator derivative adds \(\Lambda_n''/\Lambda_n'-1/(x_i-x_n)\). This also verifies the signs.

For consecutive \(n,n+1\), the values at the first \(n-1\) sites give
\[
   B_{n+1}=\frac{t_{n+1}}{t_n}(X-x_{n+1})B_n+\alpha_n\Lambda_{n-1}.
\]
At each \(i<n\) with \(k_i\ne0\), compare the logarithmic derivatives above, obtaining
\[
 -\alpha_n/k_i=-(x_i-x_n)+t_{n+1}(1+1/t_n)(x_i-x_{n+1}).
\]
Direct evaluation at \(x_n\) gives
\(\alpha_n=-t_{n+1}(1+1/t_n)(x_n-x_{n+1})k_n\), the same equation if \(k_n\ne0\).

At \(n=3\), \(B_3\ne0\), and a zero \(k_i\) at either of its two double sites would force a double root of a polynomial of degree one. Thus \(k_1,k_2\ne0\). If \(k_3=0\), the last-site equation would give \(\alpha_3=0\). The same is impossible even without assuming \(k_3=0\): the preceding affine right-hand side would vanish at two distinct \(x_i\), forcing \(x_3=x_4\). Thus \(\alpha_3\ne0,\ k_3\ne0\), and an affine polynomial \(D\) takes values \(1/k_i\) on the first three heads.

The first three values of \(D B_4+t_4\Lambda_4'\) are zero, and its degree is at most three, so it is \(c\Lambda_3\) for a scalar \(c\). Differentiating at those sites and using the given ratio yields
\[
                 \frac2{x_i}+\frac{D'(x_i)}{D(x_i)}
                   =\frac{1+(1-c)/t_4}{x_i-x_4},\qquad 1\le i\le3 .
\]
After clearing denominators the polynomial comparison has degree at most two and three distinct roots, hence is an identity. If \(D(0)\ne0\), its constant term forces \(x_4=0\); if \(D(0)=0\), divide out the factor \(X\) with \(D(X)\) a nonzero multiple of \(X\), and again its constant term forces \(x_4=0\). Thus \(k_4=0\). If a fifth head precedes the first clean, apply the consecutive comparison at \(n=4\): \(\alpha_4=0\) by the last-site equation, and two nonzero \(k_i\) from the first three would again force \(x_4=x_5\), impossible.

Exactly four heads therefore precede the first clean nonzero row, of clock \(y\). On every earlier coordinate, the two inputs \(\mathbf g\odot\mathbf x^{\odot j}\) and \(\boldsymbol\lambda\odot\mathbf x^{\odot(j+2)}D(\mathbf x)\) agree for \(j=1,2\). They agree at the first three heads by the \(1/k_i\) values, at the fourth by its zero clock, and at the earlier clean rows because \(\lambda_i x_i=0\). Strictness and the actual quotient identities give
\[
                       \int_0^y X^3D(X)\,dX=0,\qquad
                       \int_0^y X^4D(X)\,dX=0 .
\]
Divide by the nonzero scaling powers of \(y\) and substitute \(X=yt\). The positive \(t^3\)-weighted Gram on affine polynomials on \([0,1]\) forces \(D(yt)=0\), contradicting the three nonzero values. This finishes the scoped rank-seven exclusion.

No fifth-degree pure head or nonexistent higher forward primitive is used. The surviving localized upper case is at \(f_7=8\), and the supplemental clock checks alone have no global stage-bound consequence.
