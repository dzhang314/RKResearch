# Five scalar primitive equations forbid a nonzero clean clock with one head probe

This is a structural real (in fact characteristic-zero) causal lemma and its application to the original ERK16 rank-eight seed-only seventeen-site chart. It excludes the last two \((f_6,f_7)=(7,9)\) cases there. It needs no exact cyclic \(F_7\) space, no \(A(C\mathbf w)\) head-probe hypothesis, and no new finite arithmetic.

## 1. Statement and causal equations

Consider a strictly lower triangular matrix \(T\), numerical clocks \(x_i\), scalar samples \(\lambda_i\), and a head vector \(\mathbf g\) over a characteristic-zero field. The nonzero entries of \(\mathbf g\) are at distinct numerical clocks. Suppose
\[
\begin{aligned}
 T\mathbf g&=\mathbf g\odot p(\mathbf x),& \deg p&\le1,\\
 T(\boldsymbol\lambda\odot\mathbf x^{\odot m})
     &=\frac{\boldsymbol\lambda\odot\mathbf x^{\odot(m+1)}}{m+1}
          +\mathbf g\odot\pi_m(\mathbf x),&
 \deg\pi_m&\le1\qquad(1\le m\le5).
\end{aligned}
\tag{1}
\]
Then no row can satisfy \(g_i=0,\ \lambda_i x_i\ne0\). The fifth correction is required to be affine, unlike the weaker [earlier two-probe formulation](../erk16-two-clean-grade-six-one-head/README.md).

Let \(a\) be the clock of the first such clean row. Before that row, every clean row has zero scalar inputs for positive powers. For each head, write \(\rho_i=\lambda_i/g_i\), \(k_i=\rho_i x_i^2\). There is an earlier head with \(k_i\ne0\), because otherwise the actual \(m=1\) equation of the first clean row would have zero left side but nonzero \(\lambda_a a^2/2\). The first head with \(k_i\ne0\) is among the first two heads: if two earlier bad heads occur, their scalar inputs and all their predecessors' scalar inputs vanish in the equation with \(m=1\). The affine \(\pi_1\) would have zeros at their two distinct clocks, so vanish identically. At the first good head it would then leave just the nonzero leading scalar output, although no nonzero scalar input precedes it.

## 2. The first clean row cannot follow three heads

Suppose the first three head clocks \(x_1,x_2,x_3\) precede the clean row. Scale the head submatrix by dividing output row \(i\) by \(g_i\) and multiplying input column \(j\) by \(g_j\). Strictness discards the third input from this three-row block, and its top Newton output coefficient annihilates constant inputs, since the first equation of (1) gives an affine output. Therefore this coefficient equals \(t\) times the top two-head input coefficient, for some scalar \(t\). This is just the one-dimensional space of linear functionals of two inputs that kill constants. There are no previous clean scalar contributions to any of these three rows.

Put \(\Lambda_3(X)=\prod_{i=1}^3(X-x_i)\). Take the top coefficient of the second equation of (1) on these three rows. All five affine corrections vanish in this top coefficient. For \(H=X^{m-1}\), multiply by \(m+1\) and use \((X^2H)'=(m+1)X^m\). Because \(\Lambda'_3(x_i)=(x_i-x_3)\Lambda'_2(x_i)\) for \(i<3\), the resulting five identities are exactly
\[
        \sum_{i=1}^3
          \frac{k_i H(x_i)-t\rho_i(x_i-x_3)(X^2H)'(x_i)}
               {\Lambda'_3(x_i)}
                                 =0,\qquad\deg H\le4 .
\tag{2}
\]
The five functionals \(H(x_1),H'(x_1),H(x_2),H'(x_2),H(x_3)\) are independent on polynomials of degree at most four, by Hermite interpolation. Indeed a polynomial killed by all five has five roots with multiplicity. The derivative coefficients of (2) at the first two clocks are
\[
                      -\frac{t k_i(x_i-x_3)}{\Lambda'_3(x_i)}
                                \qquad(i=1,2).
\]
One of \(k_1,k_2\) is nonzero by the first-good argument. Thus \(t=0\). But then all value coefficients \(k_i/\Lambda'_3(x_i)\) vanish by the same Hermite independence, a contradiction. This excludes three preceding heads; no second head probe or fourth-head calculation was used.

## 3. The first clean row cannot follow fewer heads either

At most two head clocks precede it. Let \(I\) denote those at which the scalar input is nonzero; \(x_i=0\) or \(\lambda_i=0\) can simply be discarded. Its five exact scalar equations in (1) read
\[
             \sum_{i\in I}\theta_i (X^2H)'(x_i)
                         =\lambda_a a^2 H(a)
                         \qquad(\deg H\le4)
\tag{3}
\]
with \(\theta_i=T_{ai}\lambda_i\) and \(\lambda_a a^2\ne0\). If \(a\) is distinct from all those head clocks, choose \(H=\prod_{i\in I}(X-x_i)^2\). Its degree is at most four, all left terms vanish, and \(H(a)\ne0\). If \(a\) equals a head clock, first take \(H=(X-a)\prod_{x_i\ne a}(X-x_i)^2\), normalized to \(H'(a)=1\). All terms vanish except the derivative coefficient \(\theta_a a^2\), forcing \(\theta_a=0\) because \(a\ne0\). Then the first squared-product test on just the other head clocks gives the same contradiction. This proves the assertion.

## 4. Realization on the original stages and consequence

Let \(K\subset F_5\) be an original \(C\)-invariant space of silent offseed axes, and suppose the true sixth space is \(F_6=K+\operatorname{span}(\mathbf w,C\mathbf w)\) for actual \(\mathbf w\in F_5\). The inclusion \(AK\subset F_6\) and the scalar primitive errors through input degree five all being in \(F_6\) are the usual actual paid grade advances; also \(A\mathbf w\in F_6\).

Use the causal quotient of the [earlier one-head construction](../erk16-two-clean-grade-six-one-head/README.md#1-two-actual-head-probes-and-five-scalar-primitives): in each clock fibre take read covectors vanishing on the fibre part of \(K\), with distinct rightmost physical pivots. Sort them in the original order and take the causal right section obtained from their triangular pivot matrix. Let \(\Phi\) be the read map and \(S\) the section, \(T=\Phi AS\), \(\boldsymbol\lambda=\Phi\mathbf1,\ \mathbf g=\Phi\mathbf w\). At each numerical clock keep the earliest nonzero head read and subtract its scaled copy from later nonzero head reads at that clock; already-zero reads are unchanged. These lower triangular changes preserve the quotient clock and the strictly lower triangular advance. Causal reconstruction errors lie in \(K\), so their actual \(A\)-advances are in \(F_6\). Thus the quotient scalar corrections and \(T\mathbf g\) are all in the actual \(\Phi F_6=\mathbf g\mathbb R[X]_{\le1}(\mathbf x)\). This is exactly (1), with affine corrections even in the fifth scalar primitive. Any individual nonzero-clock living offseed coordinate with \(w_i=0\) is a forbidden clean read, since axes in \(K\) are silent and that coordinate remains an unchanged individual read.

For the rank-eight high seed-only seventeen-site chart at \((f_6,f_7)=(7,9)\), the [common sextic flag](../erk16-width26-f8-ten-zero-first-rank-six-high-seed-only-seventeen-rank-eight-ninth-common-sextic-flag/README.md) earns this exact actual \(F_5,F_6\) head shape in both remaining cases. The literal living unit terminal is an individual clean read, because \(P\) is seed-supported and all \(F_7\) values vanish there. The lemma proves both cases impossible. Thus no \((f_6,f_7)=(7,9)\) can occur in that chart. The genuinely nonuniform \(f_6=6,f_7=9\) configurations were not reduced to this rank shape here and remain separate. This is not a global ERK16 bound or a native Lean claim.