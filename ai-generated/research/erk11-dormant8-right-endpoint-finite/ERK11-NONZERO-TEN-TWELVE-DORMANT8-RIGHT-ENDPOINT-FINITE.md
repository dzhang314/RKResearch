# Dormant 8 sharing active 9: finite widths at a right endpoint zero

> **Later result:** The [complete right-endpoint exclusion](../erk11-dormant8-right-endpoint-exit/ERK11-NONZERO-TEN-TWELVE-DORMANT8-RIGHT-ENDPOINT-EXIT.md) now rules out this entire mask.

In the [full-rank dormant-eight chart](../erk11-dormant8-full-moment-rank/ERK11-NONZERO-TEN-TWELVE-DORMANT8-FULL-MOMENT-RANK.md), consider the actual second-pool polynomial \(Q\), of degree at most four. The hypotheses are ordered-field, all-live 17-stage ERK11, two half-clock carriers, both full plateaus, two genuinely new seventh boundaries, and dormant physical row 8 sharing clock \(s\) with active row 9. If \(Q(1)=0\), the widths \((a,b)\) lie in a finite algebraic set. This is a necessary condition, not an exclusion or an improved unrestricted stage bound.

## Actual representative and opposite temporal equation

Use the mixed reciprocal identity \([L_i,R_j]=\delta_{ij}/b_i\), where \(b_i\) is the physical weight. Write \(d=1-b\) and \(R_8=r_s+\eta r_d\). The prior right-endpoint support identity gives
\[
 Q(1)=0\ \Longrightarrow\ k_R(X):=[L_8,r_X]\ \propto\ (X-d)Q(X).
\]
In particular \(k_R(d)=0\). Use the width-only polynomial representative
\[
 Q_{\mathrm{rep}}(X)=\frac{k_R(X)-k_R(d)}{X-d}.
\]
This is polynomial divided difference, including at \(X=d\). On the marker \(k_R(d)=0\), it is a nonzero scalar multiple of the actual \(Q\), so \(Q_{\mathrm{rep}}(s)\ne0\) by liveness at actual active row 9.

The live initial slopes give rational directions \(L_7^\circ,R_{11}^\circ\). Let
\[
 A_R=[L_7^\circ,r_d],\quad B_R=[L_7^\circ,r_s],\quad
 \widehat R=A_Rr_s-B_Rr_d=A_RR_8.
\]
The [dormant weight port](../erk11-dormant8-weight-port/ERK11-NONZERO-TEN-TWELVE-DORMANT8-WEIGHT-PORT.md) gives \(A_R\ne0\).
On the right marker,
\[
 \widehat D=[L_8,\widehat R]=A_R k_R(s)
   =A_R(s-d)Q_{\mathrm{rep}}(s).
\]
Write
\[
 A_L=[\ell_a,R_{11}^{\circ}],\quad L^a=[\ell_a,\widehat R],\quad
 L^0=[D_0,\widehat R],\quad
 \ell_0=[D_0,R_{11}^{\circ}],\quad \ell_1=[D_a,R_{11}^{\circ}].
\]
The actual left condition \([L_9,R_{11}]=0\) is
\(F_9\ell_0 h_L(s)+sA_L p_9/\mathscr P(a)=0\). Its first term is live, so \(A_L\ne0\). Define the measured affine value
\[
 X_L^\sharp=(a-s)\ell_1Q_{\mathrm{rep}}(0)-s\ell_0Q_{\mathrm{rep}}(a)
 =a\ell_1X_L(s).
\]
The actual opposite same-clock equation from \([L_9,R_8]\) and \([L_9,R_{11}]\), multiplied by \(A_R\), is
\[
 a\ell_1 f_L(s)Q_{\mathrm{rep}}(s)(A_LL^0-\ell_0L^a)
 -s\widehat D A_L X_L^\sharp=0.
\]
Substitute the measured diagonal and cancel only the live \(Q_{\mathrm{rep}}(s)\). The remaining necessary equation is
\[
 a\ell_1 f_L(s)(A_LL^0-\ell_0L^a)-s(s-d)A_RA_LX_L^\sharp=0,
 \qquad f_L(s)=s^2(a-s)/a.
\]
The three scalar moments do not give this equation. They are automatic on the right marker, since their integrals on \(Q_{\mathrm{rep}}\) pair \(L_8\) with \(X^j X(1-X)(X-a)\), whose zero at \(a\) leaves the point read at \(s\). The opposite same-clock equation instead uses the physically paid grade-five rows.

## Exact finite projection

Use \(s=C_2/H\), \(z=z_N/z_D\), and the same rational width directions. Take the numerator of \(k_R(d)\) and the numerator of the necessary equation above. Repeated gcd removes only factors of the already earned flags
\[
 a,b,a-d,H,J_0,z_D,C_2z_D-Hz_N,C_2,H-C_2,
 C_2-aH,C_2-dH,z_N-az_D,z_N-dz_D
\]
and of the actual nonzero slope and port numerators
\(r_0,r_1,\ell_0,\ell_1,A_R,\widehat D,A_L\).
The remaining \(D_R,D_L\) have bidegrees \((11,10),(49,43)\).
Over \(\mathbb Q[a,b]\), \(D_R\) is irreducible, primitive in \(b\), and coprime to the exact multivariate remainder of \(D_L\) modulo \(D_R\), which has bidegree \((48,37)\).

Their resultant in \(b\) is nonzero with \(a\)-degree at most
\(10\cdot48+37\cdot11=887\). Every affine common zero projects to a resultant root, including those at a leading-degree loss. Primitive content in \(b\) prevents a vertical fibre, so at most ten \(b\)-values occur at each \(a\)-candidate. No candidate is asserted to satisfy or fail additional tableau equations.

Run the adjacent standalone Python replay with python-flint 0.9.0; it took about 13 seconds. The adjacent core Lean module checks the scalar cancellation over commutative rings on 4.34.1, 4.35.0, 4.36.0 and 4.37.0-rc1. The ordered-field tableau ingress and characteristic-zero finite projection are mathematical.
