# The singleton terminal removes the extra moving direction from the reflected fifth-debut bands

**Exclusion.** In the actual real ordinary width-20 order-14 non-\(C(2)\) cleared three-mask \(f_4=4\) cell, take \((e_6,e_7,e_{11})=(13,14,20)\), nonzero moving ordinary coupling, and singleton exterior terminal. The remaining invariant-rank-three, no-irregular-pole case \(e_8=15\) is impossible. Together with the two previously checked rank cuts, this excludes **the entire singleton exterior terminal subfamily** of this specific cleared-mask, nonzero-coupling rank cell. Neither repeated terminal fibres nor other width-20 rank/coupling cells are covered. No physical deletion or sign restriction is used.

## 1. Exact terminal-zero adjoint bands

Use the original reflected lower triangular transpose \(N=A^{\mathsf T}\) with indices reversed, diagonal reflected clock \(Y=I-C\) in those indices, and true annihilators \(M_j=\operatorname{Ann}E_{13-j}\). Write \(U=U_r\) for the actual three-dimensional invariant reverse core, and \(\alpha=bw\) in reflected column notation. The [uniform square bounds](../dirk14-width-twenty-unmarked-three-masks-live-pole-uniform-ranks/README.md) give
\[
                         M_5\subset U+\alpha\mathcal P_1(Y).
\]
Here the two genuine moving directions are independent modulo \(U\), and the genuine weighted multiplier \(T\) is constant nonzero at rank three. Since \(e_8=15\), \(\dim M_5=5\), so this containment is equality. The [true single-exit quotient bands](../dirk14-width-twenty-unmarked-forward-core-weighted-coupling/README.md) in degrees six and seven then give exactly
\[
     M_5=U+\alpha\mathcal P_1(Y),\quad
     M_6=U+\alpha\mathcal P_2(Y),\quad
     M_7=U+\alpha\mathcal P_3(Y).
\]
Indeed the \(bw\) quotient is the genuine head times \(T\), and its nonzero constant can be absorbed by the polynomial multiplier in each band. These are actual spaces, not dimension guesses.

The true last original physical row becomes the first reflected row, denoted \(s\) for its original index. It has \(Y_s=0\) and is a zero row of \(N\). Its actual \(b_sw_s\ne0\): the terminal weight is nonzero by the already excluded lower width, and \(L_7(1)=w_s S(1)=1\). Moreover \(U\) has zero \(s\) entry because the exterior terminal fibre is a singleton and \(U\) kills its individual constant profile (mask classes are separate). Thus requiring the literal \(s\)-coordinate to vanish in each displayed band forces the polynomial multiplier of \(\alpha\) to have zero constant. With \(\beta=Y\alpha\) and \(M_j^0=M_j\cap\{z_s=0\}\), we have
\begin{equation}
       M_5^0=U+\mathbb R\beta,\qquad
       M_6^0=U+\beta\mathcal P_1(Y),\qquad
       M_7^0=U+\beta\mathcal P_2(Y). \tag{1}
\end{equation}
Both \(Y\) and \(N\) advance the true annihilators by at most one and preserve the zero terminal coordinate. In particular \(NU\subset M_6^0\) and \(N^2U\subset M_7^0\). Keeping the true terminal coordinate in this step is essential: before taking its kernel \(M_5/U\) has two directions, not one.

## 2. Pay every weighted reflected primitive and commutator

Define \(J P(x)=\int_0^xP(t)\,dt\). For a scalar polynomial \(P\) the true reflected primitive defect
\[
                  R(P)=N\bigl(bP(Y)\bigr)-b(JP)(Y)
\]
is the linear combination of the actual \(D_{j+1}\) with coefficients of \(X^j\) in \(P\). Thus \(R(P)\in M_{m+1}\) for \(\deg P\le m\), and its terminal coordinate is literally zero since the terminal row of \(N\) is zero and \(JP(0)=0\). If \(m=5,6\) and \(\deg q\le m-5\), then
\[
             N\bigl(bP(Y)-\beta q(Y)\bigr)-b(JP)(Y)\in M_{m+1}^0,
\]
because \(\beta q(Y)\in M_m^0\) by (1). In particular this uses the original scalar base \(b\), not \(Yb\) or a new tableau.

For the true commutator \(K_N=YN-NY-N^2\), the identity \(XJP-J(XP)-J^2P=0\) gives
\[
   K_N\bigl(bP(Y)\bigr)=Y R(P)-R(XP)-R(JP)-N R(P).
\]
For \(\deg P\le5\) this lies in \(M_7^0\); every term uses the same genuine terminal-zero advance. Hence loss of the constant moving coefficient is not merely an algebraic convention but applies to all projected primitive inputs and commutator corrections.

## 3. Exact causal projection to the weighted fifth-debut obstruction

Use the [weighted refunded theorem's causal same-clock projection](../dirk14-weighted-fifth-debut-invariant-core/README.md) to eliminate \(U\). Here \(U\) is invariant under \(Y\) and kills summation; this suffices for that argument in the actual reflected coordinates. Write \(\pi\) for the quotient projection, \(E\) for zero reinsertion, \(Q=I-E\pi\) onto \(U\), \(X\) for the retained diagonal clock, and \(B=\pi N E\), which is genuinely lower triangular. Put \(v=\pi b\) and \(h=\pi\beta\). Then \(QY=YQ\), \(X\pi=\pi Y\), and the induced sum \(\ell\) satisfies
\[
                         \ell(v X^j)=1/(j+1),\qquad 0\le j\le9 .
\]
Indeed these are the original exact reflected scalar moments, and quotienting by \(U\) does not change summation.

For actual vectors \(z\), the correction \(B\pi z-\pi Nz=-\pi NQz\) lies in \(h\mathcal P_1(X)\). The difference between \(K_B\pi z\) and the projection of \(K_Nz\) uses only \(\pi NU,\pi YNU,\pi N^2U\); by (1) it lies in \(h\mathcal P_2(X)\). More explicitly it is the sum
\[
 \pi NQYz-X\pi NQz+\pi N^2Qz+\pi NQNz-\pi NQNQz .
\]
Thus for \(m=5,6,\ \deg P\le m,\ \deg q\le m-5\), the projected original reads have exactly the hypotheses of the weighted refunded theorem:
\[
     B(vP-hq)-vJP\in h\mathcal P_{m-4}(X),\qquad
     K_B(vP)\in h\mathcal P_2(X)\quad(\deg P\le5).
\]
The proof of that theorem uses these weighted scalar markers, causal triangularity and exact moments, not an ordinary tableau structure after projection. In particular \(\ell\), \(v\), possible zero scalar base entries, and possible repeated head ratios are handled by its weight-sensitive prefix count. The resulting fifth-pivot contradiction therefore applies directly. This closes the \(e_8=15\) residual.

The [higher-\(e_8\) exclusion](../dirk14-width-twenty-unmarked-three-masks-two-local-direction-principle/README.md) handles the other regular rank-three possibilities; the [two-charge exclusion](../dirk14-width-twenty-unmarked-three-masks-singleton-two-charge-exclusion/README.md) covers rank two and rank three with one irregular pole. The uniform rank/pole theorem leaves no further singleton-terminal invariant ranks here.

## Replay

Both exact modes check the terminal-kernel bands, scalar integration commutator, and causal projection identities. The weighted refunded determinant and clock-rank ingress are pinned separately. This is an original mathematical scope join, not a claim of a whole-width Lean theorem.
