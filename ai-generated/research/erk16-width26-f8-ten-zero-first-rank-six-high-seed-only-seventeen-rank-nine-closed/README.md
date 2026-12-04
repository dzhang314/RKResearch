# The seventeen-seed rank-nine seed-only chart is impossible

Consider a real strictly explicit order-sixteen Runge–Kutta tableau on 26 original rows, with \(f_8=10\), zero first reverse seed, actual \(\dim L_6=6\), at least fifteen numerical quadratic seed labels on exactly seventeen physical seed sites, and seed-supported \(P=E_8^\perp\). Then
\[
                              \dim(P+CP)\ne9.
\tag{1}
\]
This excludes the full rank-nine chart at seventeen sites, not the rank-eight chart or the entire physical width. The proof is structural, with no new numerical arithmetic.

## 1. The actual grade-five head becomes cyclic through grade seven

Use the [earned rank-nine pure flag](../erk16-width26-f8-ten-zero-first-rank-six-high-seed-only-seventeen-rank-nine-pure-shape/README.md). It gives \((f_4,f_5,f_6,f_7)=(4,6,7,8)\), an actual clock-invariant rank-five \(K\) supported on silent offseed axes, and
\[
                 F_5=K+\mathbb R\mathbf w,\qquad
                 F_6=K+\operatorname{span}(\mathbf w,C\mathbf w) ,
\tag{2}
\]
with the two head directions independent modulo \(K\). Also \(\mathbf b\odot\mathbf w\in E_{10}^\perp=D_4\), so on seed
\[
                              b_i w_i=d_i P_3(c_i)
\tag{3}
\]
for a polynomial \(P_3\) of degree at most three. Every actual \(F_7\) vector is quiet at all living offseed stages by seed-supported \(P\).

The actual \(F_6\) is not invariant under \(C\). Otherwise the clock-fibre projectors preserve it, so it kills the ordinary mass separately on each numerical clock; the [actual grade-six outgoing gain](../erk16-width26-f8-ten-zero-first-rank-six-high-offseed-seventeen-ninth-rank/README.md#1-the-original-fifth-seed-trace-cannot-vanish) then demands at least three dimensions in \(F_7/F_6\), not one. By (2), noninvariance is exactly \(C^2\mathbf w\notin F_6\). Hence the actual eighth-dimensional \(F_7\) is
\[
                          F_7=K+\mathbf w\mathbb R[X]_{\le2}(\mathbf c) .
\tag{4}
\]
This earns the next clock mark; it is not assumed from the dimension profile.

Take the causal quotient by \(K\) as in the [one-head primitive construction](../erk16-two-clean-grade-six-one-head/README.md#1-two-actual-head-probes-and-five-scalar-primitives). In each clock fibre use read covectors with distinct rightmost physical pivots, with kernel the fibre part of \(K\), and take the triangular right section. As \(K\) is supported on silent offseed axes, all seed and all living offseed coordinates may remain individual reads. The quotient clock is the scalar clock \(x_i\) on its \(i\)-th read, the constant-value vector is \(\boldsymbol\lambda=\Phi\mathbf1\), and the head is \(\mathbf g=\Phi\mathbf w\). Normalize at every clock by keeping its earliest nonzero \(g_i\) and subtracting its scaled copy from later nonzero head reads at that same clock; this leaves every already zero read unchanged. The actual quotient advance \(T=\Phi A S\) is strictly lower triangular, all heads now have distinct clocks, and the two head-probe and scalar equations are
\[
\begin{aligned}
 T\mathbf g&\in\mathbf g\mathbb R[X]_{\le1}(\mathbf x),&
 T(\mathbf g\odot\mathbf x)&\in\mathbf g\mathbb R[X]_{\le2}(\mathbf x),\\
 T(\boldsymbol\lambda\odot\mathbf x^{\odot m})
   &=\frac{\boldsymbol\lambda\odot\mathbf x^{\odot(m+1)}}{m+1}
           +\mathbf g\odot\pi_m(\mathbf x),&
       \deg\pi_m&\le1\quad(1\le m\le5).
\end{aligned}\tag{5}
\]
Indeed a reconstruction error is in \(K\), whose advance is in the actual \(F_6\); the scalar discrepancies through input degree five are also in \(F_6\). The two probe advances follow from \(A\mathbf w\in F_6\), \(A(C\mathbf w)\in F_7\) and (2),(4). These are the exact equations of the earlier two-clean argument, even with a stronger last correction degree. The literal live offseed terminal survives the quotient, and its read has \(g_i=0,\lambda_i=1,x_i=1\).

## 2. A single clean read already rules out four head clocks

For clarity the following strengthening applies to any causal equations (5), over a characteristic-zero field. Call a read with \(g_i\ne0\) a head and a read with \(g_i=0\), \(\lambda_i x_i\ne0\) a nonzero clean read. Suppose that there is at least one nonzero clean read. Then there are at most three head clocks, and there cannot be two distinct nonzero clean clocks.

Let \(a\) be the first nonzero clean read. The first three sections of the [exact two-clean Hermite analysis](../erk16-two-clean-grade-six-one-head/README.md) use only the first clean read and the equations (5). They prove there are exactly three heads before it, of distinct clocks \(x_1,x_2,x_3\), with \(a=x_3\) (here \(a\) also denotes its clock). If \(\rho_i=\lambda_i/g_i,\ k_i=\rho_i x_i^2,\ \Lambda_3(X)=\prod_{i=1}^3(X-x_i)\), then \(k_1,k_2,k_3\ne0\). The same computation gives the first-clean functional
\[
      \sum_{i=1}^3
             \frac{\rho_i(X^2H)'(x_i)}{\Lambda_3'(x_i)}
                                =\gamma H(a)
                           \qquad(\deg H\le4)
\tag{6}
\]
for some nonzero \(\gamma\). To recall why no second clean clock enters these conclusions, its row annihilates the two basic head probes, hence needs at least three earlier heads. Their two top Newton tests at \(n=3,4\) compare the constant and affine Hermite numerators and forbid four heads before that row. The first-clean Hermite numerator then forces a collision with the third head. All scalar powers used there are \(m\le5\) with the corrections of (5).

Now any distinct nonzero clean clock \(b\) before the fourth head is impossible. Indeed use the first such clean read: only those three heads precede it, and all other earlier nonzero clean inputs are at clock \(a\). Its two probe equations make its vector of head taps proportional to the first clean row's head taps (possibly zero), since the three-head annihilator of degrees zero and one is a line. Subtracting that multiple of the first clean row's scalar equations shows, for constants \(\sigma,\eta\),
\[
                b^{m+1}=\sigma a^{m+1}+(m+1)\eta a^m,\qquad m=1,\ldots,5 .
\tag{7}
\]
Division by \(a^m\) and a second difference in \(m\) contradict \(b/a\notin\{0,1\}\). In particular, if no fourth head exists this proves the assertion about a second distinct nonzero clean clock.

If a fourth head exists, it is after \(a\). Before that head, all intervening nonzero clean scalar inputs are at \(a=x_3\) by (7). On the first four heads take the top Newton output coefficient after dividing the original row outputs by \(g_i\). The two head probes imply that the head-only part of this functional is a scalar multiple of the first-three input top coefficient: it discards the fourth input by strictness and annihilates polynomials of degree at most one since their outputs have degree at most two. The only earlier clean scalar contributions go into the fourth head row and are a constant multiple of \(a^m\) for the input exponent \(m\). Multiplying the scalar equation by \(m+1\), and writing \(H=X^{m-1}\), the top correction \(\pi_m\) vanishes and the first-three head coefficient is exactly the left hand side of (6) times a scalar. Consequently
\[
             \sum_{i=1}^4 \frac{k_i H(x_i)}{\Lambda_4'(x_i)}
                            =\gamma_1 H(a)+\gamma_2 (X^2H)'(a)
                               \qquad(\deg H\le4)
\tag{8}
\]
for fixed scalars \(\gamma_1,\gamma_2\), with \(\Lambda_4(X)=\prod_{i=1}^4(X-x_i)\). The four values and the derivative at \(a=x_3\) are independent on degree-at-most-four polynomials, by Hermite interpolation (a polynomial annihilated at four distinct nodes and doubly at the third has five zeros with multiplicity). The right hand side of (8) uses only the value and derivative at \(x_3\). Thus the \(x_1,x_2\) coefficients on its left are zero, contradicting \(k_1,k_2\ne0\). This proves the strengthening without requiring an independently earned second clean clock to force existence of the fourth head.

## 3. The original signed fit forces one of the forbidden alternatives

If \(P_3\ne0\) in (3), at least \(n-3\ge12\) distinct seed labels have \(P_3(c_i)\ne0\), and each corresponding physical stage has \(w_i\ne0\) since \(d_i\ne0\). The causal quotient preserves every seed row read before duplicate-clock normalization. That normalization therefore preserves at least one head at each of these distinct clock labels, even if an earlier silent quotient read is retained at a label instead of a later seed row. This gives at least four head clocks, forbidden above.

If \(P_3=0\), every actual ordinary living stage is a clean read: onseed (3) and \(b_i\ne0\) force \(w_i=0\); offseed \(F_7\) is quiet. All these living coordinates remain individual zero-head reads, with \(\lambda_i=1\); normalization leaves them unchanged. There are at least eight distinct nonzero numerical clocks with nonzero ordinary pooled weight. Otherwise form the monic hull \(L\) of at most seven such nonzero clocks and test \(X L(X)^2\), of degree at most fifteen, in the actual scalar order conditions. Its quadrature sum is zero, including the zero clock and all canceled signed pools, but its real integral is positive. In particular there are at least two distinct nonzero clean clocks, again forbidden.

Thus (3) cannot hold for the earned rank-nine flag. This completes (1), with no stage-count claim for the other seed-only rank or smaller physical seed supports.