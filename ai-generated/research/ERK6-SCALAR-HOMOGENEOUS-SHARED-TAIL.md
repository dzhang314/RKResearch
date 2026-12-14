# A common clock-tail reduction for five- and six-clock scalar homogeneous ERK6

**Scope.** Six stages, scalar time-dependent homogeneous order at least six. The algebraic identities below hold over a field in which \(6!\ne0\); the statements excluding real degeneracy use an ordered field. They restrict and in one generic chart reconstruct candidates, not exclude five-clock tableaux as a class.

## The same terminal equation for simple and double poles

Suppose the first four clocks are distinct, \(c_1=0\), and \(X=c_5\ne0\) is not one of them. The final clock \(Y=c_6\) may be distinct, equal \(X\), or repeat an earlier clock. Write
\[
 F(t)\coloneqq\prod_{i=1}^4(t-c_i),\quad
 I_j\coloneqq\int_0^1 t^jF(t)\,dt,\quad
 D\coloneqq I_0-I_1,\quad N_Y\coloneqq YI_0-I_1,\quad U\coloneqq N_Y/D.
 \tag{1}
\]
Here and below the integrals are rational polynomial functionals. The adjoint \(B_1=\mathbf b^\mathsf T\!A\) has the \((1-t)\) quadrature moments through degree four; thus \(D=(B_1)_5F(X)\ne0\) by the adjacent tall path. Form \(Q(u)\) by the [pole coefficient formula](ERK-SCALAR-FIXED-CLOCK-POLE-TEST.md) on the complement \((1-Yz)\prod_{i=1}^4(1-c_i z)\), and let \(H(u)=[Q(u)-Q(0)]/u\) as a polynomial, including the derivative value at zero. Then
\[
 H(U)=D. \tag{2}
\]
This condition is independent of \(X\). In particular it stays meaningful when the two last stages coalesce or the fifth weight vanishes.

To see it, the constant coefficient in the pole formula is exactly \(Q(0)=\int_0^1 (t-Y)F(t)\,dt=-N_Y\), by term-by-term integration. If \(X\ne Y\), quadrature gives \(-N_Y=b_5(X-Y)F(X)\), and the normalized tail at \(X\) is \(b_5+(B_1)_5u/(X-Y)\). If \(b_5\ne0\), its root is \(U\), and \(Q(U)=0\) is precisely (2). If \(b_5=0\), compare the coefficient of \(u^2\) in the pole numerator: the incoming factor has constant 1, so \(Q'(0)=(B_1)_5 F(X)=D\). If \(X=Y\), the same coefficient comes only from the unique path visiting the two consecutive copies and no other stage, of weight \((B_1)_5\). The complement product supplies \(F(X)\) after scaling by \(X\), so again \(Q'(0)=D\). In the last two cases \(U=0\).

Write \(S,T,V\) for the elementary sums of degrees one, two, and three of the first three nonzero clocks, \(v=I_0/D\), and \(z=Y-1\). Direct expansion gives
\[
 720(H(U)-D)=z\bigl[
 v^2(v-6)z^2
 -v(6vS-11v-30S+66)z
 -6(6vS-5vT-6v-30S+20T+36)\bigr]. \tag{3}
\]
Thus, if no early clock is 1, fixed early four clocks admit at most two non-1 terminal clocks. Indeed the bracket could vanish identically only if \(v=0\) or 6. The latter would force \(S=T=0\), impossible for three distinct nonzero elements of an ordered field. The former forces \(T=3S/2-9/5,\ V=S/2-4/5\) using \(I_0=0\), so the early cubic \(t^3-St^2+Tt-V\) has root 1. In the five-clock case **without** clock 1, the repeated clock is necessarily terminal, as below. Then \(I_0\ne0\) and \(X=I_1/I_0\), whether the terminal repeat is an early clock (only the fifth node survives in \(F,tF\)) or the fifth clock itself (both last stages contribute the same clock value). Thus the fifth clock is uniquely fixed by the early four in both repeat chronologies.

For comparison, when the final distinct-clock abscissae are fixed the [simple-pole reconstruction](ERK-SCALAR-FIXED-CLOCK-POLE-TEST.md) tries the finite incoming divisors. Formula (2) is a constraint before any such reconstruction, shared with a confluent terminal pair.

## A common pair-path parameter space

Let \(n=5\) or \(6\) be the number of **distinct** clocks, let \(\Pi(t)=\prod_{\xi}(t-\xi)\), and let \(m_\xi\) be the clock masses. Let \(W_{ab}\) be the total unordered pair weight. Write \(S_{ab}=W_{ab}\) off the diagonal and \(S_{aa}=2W_{aa}\). For moment degrees \(i+j\le4\), \(v_i^\mathsf T(S-\mathbf m\mathbf m^\mathsf T)v_j=0\), where \(v_i=(a^i)_a\). Since \(w_a=1/\Pi'(a)\) annihilates degrees below \(n-1\), the kernel has basis the symmetrized outer products \(C^i\mathbf w\,(C^j\mathbf w)^\mathsf T\) with \(0\le i\le j\le n-1,\ i+j\le2n-7\). These vectors are independent by Vandermonde; their number is \(6\) or \(12\), exactly the symmetric dimension minus the nine prescribed entries. Consequently
\[
 S_{ab}=m_a m_b+\frac{P(a,b)}{\Pi'(a)\Pi'(b)},\qquad
 P(a,b)=\tfrac12[L(a)+L(b)]+(a-b)^2 J(a,b). \tag{4}
\]
Here \(P\) is symmetric of total degree at most \(2n-7\); \(L(t)=P(t,t)\) interpolates \(-[m_a\Pi'(a)]^2\) at the singleton clocks. There are four or six such clocks, so \(L\) is unique. Symmetry makes the difference divisible by \((a-b)^2\), leaving a symmetric \(J\) of degree at most one or three. Thus there are two free pair parameters at five clocks, six at six clocks.

At a terminal repeat \(\xi\) with first copy at \(i\), the \(B_1\) moment gives, for each singleton \(a\),
\[
 W_{\xi a}=m_a A_{\mathrm{stage}(a),i}
       +m_a(1-a)-\!\sum_{\substack{b\ne\xi\\\mathrm{stage}(b)>\mathrm{stage}(a)}}W_{ab}. \tag{5}
\]
Indeed aggregate the adjoint column at singleton \(a\): its edges into either copy of \(\xi\) add all of \(W_{\xi a}\) except the possible early contribution into \(a\). Before the first \(\xi\), (5) is linear in the two parameters; after it, it fixes the corresponding incoming tap if the singleton mass is nonzero.

For an adjacent late double, \(W_{\xi\xi}=m_\xi(1-\xi)\) because the only \(x\)-edge is the terminal adjacent one. In early order \((0,a,b,c)\), stage 2 fixes \(\mu+a\nu\) in \(J(s,t)=\mu+\nu(s+t)\). The stage-3 sum then fixes \(\nu\) except when \(a=c+\xi\): its remaining coefficient is
\[
 \frac{b(b-a)(a-c-\xi)}
      {\Pi'(b)c\xi(a-c)(a-\xi)}.
\]
This comes from the \(0,b\) and \(a,b\) terms in (4). The final early row-sum check is the diagonal relation \(W_{\xi\xi}=m_\xi(1-\xi)\). With this determinant nonzero and nonzero singleton masses for the rows being recovered, all first four rows follow. The normalized incoming quotient at stage 5 is then the entire cubic \(Q_\xi(u)/u\) up to normalization at zero, because transfer and tail have degree zero after their universal factors. Its coefficients recover row 5 by descending basis degrees. Gauge \(b_6=1\) and use the \(B_1\) moment row and signed-pair residual to recover row 6. This is generic fixed-clock reconstruction, not an assertion when a singleton mass or the displayed determinant vanishes.

## Rank-one collapse and a marked one-pole output

Put \(T=A+C,\ r=\mathbf b^\mathsf T(T-I)\), and \(\mathbf q=A\mathbf c-C^2\mathbf1/2\). The [scalar homogeneous identities](ERK-SCALAR-FIXED-CLOCK-POLE-TEST.md) give \(r\ne0,\ r\mathbf q=0\), and \(r\) annihilates all degree-four clock polynomials. At five clocks this makes \(r\) a signed pair at the sole repeated clock \(\xi\), with first copy \(i\) and later \(j\). In particular \(\mathbf q\) is a clock vector. If a terminal clock is singleton, \(r_6=0\) forces \(c_6=1\); hence without clock 1 the repeat is terminal.

Delete the later copy and use the transverse coordinate “later minus earlier.” In this basis
\[
 A=\begin{pmatrix}A_0&a\\ \ell&0\end{pmatrix},\quad
 C=\operatorname{diag}(C_0,\xi),\quad
 \mathbf b^\mathsf T=(\mathbf m^\mathsf T,b_j).
\]
The row \(\ell\) is supported strictly before \(j\), and the column \(a\) strictly after \(j\). Also \(\ell\mathbf1=\ell\mathbf c=0\) by consistency and \(r\mathbf q=0\). For any scalar rate with stage diagonal \(D_0\) and value \(f(\xi)\) at the repeated clock, the Schur feedback \(\ell(I-D_0A_0)^{-1}D_0a=0\): the lower-triangular inverse preserves the after-\(j\) suffix. Thus, writing \(K_0=(I-D_0A_0)^{-1}D_0\mathbf1\), the output is the collapsed output plus
\[
 f(\xi)\,[b_j+\mathbf m^\mathsf T(I-D_0A_0)^{-1}D_0a]\ \ell K_0.
\]
For terminal repeat \(a=0\) and \(b_j\ell=\mathbf m^\mathsf T(I-C_0-A_0)\). For the rational rate \(\tau/(1-\theta t)\), put \(\tau=u\theta\), \(R_0=1+\mathbf m^\mathsf T K_0\). Eliminating \(A_0K_0\) via the collapsed stage equation gives
\[
 (1-\theta\xi)R=1+\theta(u-\xi)R_0+\theta(1-u)\mathbf m^\mathsf T C_0 K_0 . \tag{6}
\]
It requires no division by \(u\), and differentiating at \(u=1\) yields one marked clock output.

A second identity at \(u=1\) is shared with all-distinct clocks. Put \(P(\theta)=\prod_i(1-\theta c_i)\), counting repeats. The width-six numerator equals the degree-six truncation of \(P(\theta)/(1-\theta)\), so
\[
 (1-\theta)R(\theta,\theta)=1-P(1)\theta^7/P(\theta),\qquad
 r(I-\theta T)^{-1}\mathbf1=-P(1)\theta^5/P(\theta). \tag{7}
\]
If a clock is 1, the two repeated stage responses at \(u=1\) are equal. Their signed-difference row \(\ell\) has a nonzero last tap at \(j-1\) by the adjacent tall path. Thus the immediately preceding stage must have zero incoming numerator at \(u=1\) at its own nonzero clock; otherwise its new pole cannot be canceled by earlier responses. In particular a singleton clock 1 cannot immediately precede the later repeat, since the exact output has a pole at 1 and the only incoming factor at 1 cannot vanish.

If no clock is 1, then \(j=6\). Let \(P_0=\prod_{\text{distinct }a}(1-\theta a)\), so \(P=(1-\theta\xi)P_0\). Formula (7) and chronological collapse give
\[
 \ell(I-\theta(A_0+C_0))^{-1}\mathbf1
   =-\frac{P(1)}{r_j}\frac{\theta^4}{P_0(\theta)} .
\]
In particular \(\ell\) kills Krylov degrees zero through three but not four. Thus \(\mathbf1\) is cyclic in the collapsed five-clock \(A_0+C_0\). This identifies a genuinely marked endpoint constraint shared with the distinct-clock numerator, without asserting that all candidates satisfying it meet the full scalar jets.

The uncollapsed formula (7) also shows that if no clock is 1, then \(\mathbf1,T\mathbf1,\ldots,T^5\mathbf1\) are independent: \(r\) kills the first five vectors but not the sixth. Any earlier dependence could be advanced by a power of \(T\) to contradict that last evaluation. This argument covers both distinct and repeated clocks.
