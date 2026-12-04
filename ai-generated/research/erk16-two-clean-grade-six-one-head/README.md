# Two clean clocks obstruct a grade-four one-head flag already at grade six

This strengthens the [four-head original lemma](../erk16-universal-grade-four-one-head/README.md) in the presence of **two distinct nonzero clean clocks**. It needs exact pure ranks and clock description only through \(F_6\), not \(F_7\).

Let \(A\) be strictly lower triangular in an original physical order, \(\mathbf c=A\mathbf1\), and \(C=\operatorname{diag}(\mathbf c)\), over a characteristic-zero field. Let \(F_2\subseteq\cdots\subseteq F_6\) be column spaces, and assume a \(C\)-invariant subspace \(U\subseteq F_4\) and a genuine column \(\mathbf w\) give
\[
          F_{4+j}=U+\mathbf w\mathbb K[X]_{\le j}(\mathbf c),
            \qquad 0\le j\le2,\qquad \dim(F_6/U)=3 .
\]
Assume the actual advances \(AU\subseteq F_5\), \(A\mathbf w\in F_5\), \(A(C\mathbf w)\in F_6\), and the scalar primitive discrepancies
\[
                A\mathbf c^{\odot m}
                       -\frac{\mathbf c^{\odot(m+1)}}{m+1}\in F_{m+1},
                               \quad 1\le m\le5 .
\]
For a quotient by \(U\) whose clock-homogeneous read covectors use only indices through distinct rightmost physical pivots, suppose there are two distinct nonzero clock values at reads where \(\Phi\mathbf w=0\) and \(\Phi\mathbf1\ne0\). Then these hypotheses are inconsistent. In particular the required reads are supplied by two individual nonzero-clock coordinates outside the support of \(U\) where \(w_i=0\), if such coordinates are kept as individual reads.

## 1. Two actual head probes and five scalar primitives

Use the causal right inverse \(S\) constructed by filling nonpivots with zero and solving the triangular pivot equations. Because the read covectors are clock homogeneous, both \(\Phi C=D\Phi\) and \(CS=SD\) hold, with \(D=\operatorname{diag}(\mathbf x)\) the retained clock. The advance \(T=\Phi AS\) is strictly lower triangular in the retained physical order. At each numerical clock, keep the earliest nonzero read of \(\mathbf g=\Phi\mathbf w\) and subtract its suitable multiple from every later nonzero \(\mathbf g\)-read at that clock. Adjust the section by the inverse lower triangular operation. This preserves strictness, clock commutation and all previously zero \(\mathbf g\)-reads. Call a retained row with \(g_i\ne0\) a head; the heads now have distinct clocks. All other reads are clean. Write \(\boldsymbol\lambda=\Phi\mathbf1\).

The exact scalar equations and head advances are
\[
 \begin{aligned}
 T(\boldsymbol\lambda\odot\mathbf x^{\odot m})
    &=\frac{\boldsymbol\lambda\odot\mathbf x^{\odot(m+1)}}{m+1}
                +\mathbf g\odot\pi_m(\mathbf x),\quad 1\le m\le5,\\
 \deg\pi_m&\le1\ (m\le4),\qquad \deg\pi_5\le2,\\
 T\mathbf g&\in\mathbf g\mathbb K[X]_{\le1}(\mathbf x),\qquad
 T(\mathbf g\odot\mathbf x)\in\mathbf g\mathbb K[X]_{\le2}(\mathbf x).
 \end{aligned}
\]
Indeed every reconstruction error is in \(U\), whose advance is in \(F_5\); the actual scalar primitive discrepancy projects into the stated pure degree. The two head probes lift from \(\mathbf w,C\mathbf w\) and their reconstruction corrections are again in \(F_5\). No statement about the second clock-mark advance is assumed.

Let \(a\) be the first clean nonzero clock with \(\lambda\ne0\). Every earlier clean scalar input with positive exponent vanishes. The row at \(a\) annihilates the two head probes, so there must be at least three preceding heads: at most two would force both tap coefficients after multiplication by \(g_i\) to be zero by Vandermonde, contradicting the scalar output \(\lambda_a a^2/2\). At least one earlier head has \(\lambda_i x_i\ne0\), for the same scalar output reason. The first such head is among the first two heads. Indeed if it were preceded by two or more heads with \(\lambda_i x_i=0\), strictness would make the affine polynomial \(\pi_1\) zero at the first two such distinct clocks; then \(\pi_1\) is zero and the first good head itself has a nonzero scalar output with no earlier nonzero scalar input, impossible.

## 2. The first three heads and the possible fourth before \(a\)

On a list of the first \(n\) heads, scale the strict head submatrix by dividing output rows by \(g_i\) and multiplying input columns by \(g_i\). For \(n=3,4\), the top Newton coefficient of its output is \(t_n\) times the top coefficient of its first \(n-1\) input samples. Strictness omits the last input, and the actual advance of polynomials of degree at most \(n-3\) has degree at most \(n-2\) by the two head probes. If all these heads precede \(a\), there are no earlier clean scalar inputs. Taking top coefficients of the scalar equations for \(1\le m\le n+1\) kills their exact correction polynomials. Set \(H(X)=X^{m-1}\), \(\Lambda_n(X)=\prod_{i=1}^n(X-x_i)\), \(\rho_i=\lambda_i/g_i\) and \(k_i=\rho_i x_i^2\). Then
\[
        \sum_{i=1}^n
         \frac{k_i H(x_i)-t_n\rho_i(x_i-x_n)(X^2H)'(x_i)}
              {\Lambda_n'(x_i)}=0,\qquad \deg H\le n .
\]
The first good head makes some \(k_i\) nonzero, so \(t_n\ne0\) by evaluation interpolation. The value and derivative coefficients are represented by the simple-pole residues of
\[
                      \frac{H(X)B_n(X)}{\Lambda_{n-1}(X)^2(X-x_n)},
                                  \qquad \deg B_n\le n-3 .
\]
The \(n+1\) tests in the \(2n-1\) site-value and derivative coordinates are independent by Hermite interpolation; the \(n-2\) numerator coefficients give exactly the complementary annihilator, by evaluation injectivity and decay at infinity. Matching the derivative coefficients at the double sites and the value at the last site gives
\[
                  B_n(x_i)=-t_n k_i\Lambda_n'(x_i)\quad(i<n),
               \qquad B_n(x_n)=k_n\Lambda_n'(x_n).
\]
In particular \(B_3\) is a nonzero constant and \(k_1,k_2,k_3\ne0\).

If a fourth head precedes \(a\), then \(B_4\) is affine, and the first two values above force \(B_4=(t_4/t_3)(X-x_4)B_3\). Its value at the third head forces \(t_3=-1\). At \(i=1,2\), the value-to-derivative coefficient ratio for the \(n=3\) functional is \(2/x_i-1/[t_3(x_i-x_3)]\); from its constant numerator representation it is \(-\Lambda_3''(x_i)/\Lambda_3'(x_i)+1/(x_i-x_3)\). Thus \(\Lambda_3''(x_i)/\Lambda_3'(x_i)+2/x_i=0\). The \(n=4\) representation cancels \(X-x_4\), giving the value-to-derivative ratio \(-\Lambda_3''(x_i)/\Lambda_3'(x_i)\), whereas the displayed functional gives \(2/x_i-1/[t_4(x_i-x_4)]\). This makes the same sum nonzero, a contradiction. Therefore exactly three heads precede \(a\).

## 3. The first clean clock must equal the third head clock

The pure head coefficients of the row at \(a\), after multiplication by \(g_i\), must equal \(\kappa/\Lambda_3'(x_i)\) for some \(\kappa\ne0\), because they annihilate inputs of degree zero and one. The scalar test gives
\[
            \sum_{i=1}^3
              \frac{\rho_i(X^2H)'(x_i)}{\Lambda_3'(x_i)}
                   -\frac{\lambda_a a^2}{\kappa}H(a)=0,
                                  \qquad \deg H\le4 .
\]
If \(a\) is a fresh clock, its Hermite numerator \(D_1\) over \(\Lambda_3^2(X-a)\) is affine (seven jet coordinates and five test dimensions). Comparing derivative coefficients gives \(D_1(x_i)=k_i\Lambda_3'(x_i)(x_i-a)\). At the first two heads this forces \(D_1=-(B_3/t_3)(X-a)\). Then \(D_1(a)=0\), whereas the simple-site coefficient at \(a\) is nonzero. Thus \(a\) must collide with a head.

In a collision the numerator \(D_1\) over \(\Lambda_3^2\) is constant, and its derivative coefficients give \(D_1(x_i)=k_i\Lambda_3'(x_i)\) at all three. Hence \(D_1=B_3\) and \(t_3=-1\). If the collision were at \(x_i\) with \(i=1\) or \(2\), the \(n=3\) value-to-derivative comparison above would give \(\Lambda_3''(x_i)/\Lambda_3'(x_i)+2/x_i=0\). The constant numerator \(D_1=B_3\) would then require the value-to-derivative ratio of the first-clean functional to be exactly \(2/x_i\), impossible since its extra value coefficient \(-\lambda_a a^2/\kappa\) is nonzero and its derivative coefficient is also nonzero. Therefore \(a=x_3\).

## 4. A second distinct clean clock is impossible

Let \(b\) be the next clean clock with \(\lambda_b\ne0\) and \(b\notin\{0,a\}\). If no fourth head precedes it, its three head coefficients after multiplication by \(g_i\) are proportional to \(1/\Lambda_3'(x_i)\), possibly all zero. Its only earlier nonzero clean scalar inputs are at clock \(a\). Subtracting a scalar multiple of the row equation at \(a\) gives
\[
                         b^{m+1}=\sigma a^{m+1}+(m+1)\eta a^m,
                                \qquad 1\le m\le5 .
\]
After division by \(a^m\), second differences in \(m\) contradict \(b/a\notin\{0,1\}\). Thus there is a fourth head before \(b\), and it occurs after \(a\).

Use the top Newton coefficient on the first four head rows, now allowing earlier clean scalar contributions at clock \(a=x_3\). They occur only in the fourth head row and contribute one constant times \(a^m\). The true polynomial head advance is unaffected; the top Newton output coefficient is still \(t_4\) times the first-three input top coefficient. Substitute the first-clean relation just proved to express that three-head term. Since \(H=X^{m-1}\) and \((m+1)a^m=(X^2H)'(a)\), the resulting relation is
\[
                 \sum_{i=1}^4\frac{k_i H(x_i)}{\Lambda_4'(x_i)}
                              =\gamma H(a)+\delta(X^2H)'(a),
                                  \qquad \deg H\le4,
\]
for constants \(\gamma,\delta\). These four value coordinates and the derivative at \(a=x_3\) are independent on polynomials of degree at most four: a polynomial vanishing on the four nodes and to order two at the third has five roots counting multiplicity. Hence the value coefficients at \(x_1,x_2\) would vanish, contradicting \(k_1,k_2\ne0\). This finishes the sixth-grade obstruction.

## 5. Three original applications

* **High seed-only eighteen sites, lower capacity \(q=h-4=1\).** The [quintic grade-four flag](../erk16-width26-f8-ten-zero-first-rank-six-high-eighteen-quintic-seventh/README.md) earns \(F_4=S+\mathbb R\mathbf w,\ F_3\subset S\), with \(S\) the three literal silent offseed axes. The seed trace relation there ensures independent first two marks of \(\mathbf w\) modulo \(S\). If \(f_6=6\), the true \(F_5,F_6\) are exactly the marked spans used here. Quotient by deleting \(S\). All live offseed reads of \(\mathbf w\) are zero, and their distinct clocks include several nonzero ones. Hence the residual requires \(f_6=7\), and therefore \(f_7=8\).
* **High seed-only eighteen sites, localized upper capacity \(q=h-3=2\).** The [true localized invariant block and first marks](../erk16-width26-f8-ten-zero-first-rank-six-high-eighteen-localized-upper-seventh/README.md#2-earn-a-true-pure-indicator-at-xi) earn \(U=K+\mathbb R\mathbf1_B\), an invariant rank-three subspace of \(F_4\), with the genuine \(J\)-realization \(\mathbf u\) as \(\mathbf w\). At \(f_6=6\) the actual \(F_4,F_5,F_6\) are exactly its three marked spans, by their paid dimensions and independence on seed labels. The causal quotient constructed there leaves all original live offseed coordinates untouched, so two distinct nonzero clean reads are again earned. Thus this residual also requires \(f_6=7,\ f_7=8\).
* **Moderate paired eight labels on sixteen sites, \(f_7=8\).** The [paired-grid theorem](../erk16-width26-f8-ten-zero-first-rank-six-eight-paired-grid/README.md) gives \(F_5\) of rank five, \(F_6=F_5+C F_5\) of rank six, and at least two distinct nonzero ordinary living source coordinates at which the genuine \(F_5\) (carried by \(G\)) is zero. If the maximal \(C\)-invariant part \(U\) of \(F_5\) had rank three, one-drop cyclicity gives \(F_5=U+\mathbf w\mathbb K[X]_{\le1}(\mathbf c)\) and \(F_6=U+\mathbf w\mathbb K[X]_{\le2}(\mathbf c)\). Exactly the grade-four refund in the [universal application](../erk16-universal-grade-four-one-head/README.md#application-to-original-order-sixteen-rank-flags) uses only these first marks, \(CF_4\subset F_5,\ CF_3\subset F_4\), and the degree-three paid gains, to give \(F_4=U+\mathbb R\mathbf w\); it does not require a rank-seven seventh space. Since \(U\) is supported in \(G\), its quotient can retain the two living source rows as original individual clean reads. The stronger obstruction therefore gives maximal invariant rank at most two in the remaining \(f_7=8\) paired chart as well.

These are written exact restrictions. They do not exclude the remaining rank-eight charts or yield an unconditional stage bound.
