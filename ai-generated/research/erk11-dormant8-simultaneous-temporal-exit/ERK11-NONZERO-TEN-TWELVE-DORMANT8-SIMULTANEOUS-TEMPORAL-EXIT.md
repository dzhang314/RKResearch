# Dormant 8 sharing active 9: simultaneous temporal content loss is impossible

**Scope.** Use the ordered-field, all-live, seventeen-stage ordinary ERK11 equality chart with two half-clock carriers, both new seventh boundaries, ten nonzero-first-pool labels, twelve active noncarrier rows, and both full plateau pairs. Dormant physical 8 shares clock \(s\) with active physical 9; the active physical 10 has clock \(z\ne s\). After the two complete actual [left](../erk11-dormant8-left-endpoint-exit/ERK11-NONZERO-TEN-TWELVE-DORMANT8-LEFT-ENDPOINT-EXIT.md) and [right](../erk11-dormant8-right-endpoint-exit/ERK11-NONZERO-TEN-TWELVE-DORMANT8-RIGHT-ENDPOINT-EXIT.md) endpoint exits, both endpoint readings of the actual \(Q\) are live. This note excludes **simultaneous loss of the left and right temporal contents**, not all primitive-vector basepoints outside that width mask or the remaining live-cofactor width family. No unrestricted stage interval changes.

## 1. Whole simultaneous width ingress and the true two-dimensional shape pencil

Use \(G_L,G_R\) from the [common cofactor atlas](../erk11-dormant8-regular-finite/ERK11-NONZERO-TEN-TWELVE-DORMANT8-REGULAR-FINITE.md). If both vanish, the live-deflated width ports give
\[
 [\ell_a,R_8]=0,\qquad [L_8,r_d]=0 .
\]
The exact \(b\)-resultant of their primitive anchor pair has degree 402 and factors \(a^{12}\) and irreducible degrees \(8,60,186\) with multiplicities \(18,1,1\). The degree-eight factor is excluded by the same exact three-linear \(H\)-saturation and whole residue gcd as in the [right endpoint projection](../erk11-dormant8-right-endpoint-exit/ERK11-NONZERO-TEN-TWELVE-DORMANT8-RIGHT-ENDPOINT-EXIT.md#two-complete-width-ingresses). The degree-60 factor is exactly the already impossible Jacobi field. The computation rechecks both. It remains to exclude the whole degree-186 width field, not merely to find a cofactor there.

On this width mask form two pure polynomial representatives
\[
 Q_L(X)=[\ell_X,R_8]/(X-a),\qquad
 Q_R(X)=[L_8,r_X]/(X-d).
\]
The two quotients are exact polynomial divided differences because the width ports vanish. They are not assumed to be the actual \(Q\); they supply a **basis of shapes**. The corrected moment rows on \(Q_L\) are automatic: their uncorrected integrals reproduce the \(R_8\) evaluations of \(X^{j+1}(1-X)(X-d)\), which vanish at \(d\) and read at \(s\). Since \([\ell_s,R_8]=[L_8,R_8]=D_8\) on this mask, these are exactly \(\rho s^j Q_L(s)\) with the actual \(\rho=b_8\omega(s)\). For \(Q_R\), the uncorrected integrals reproduce the \(L_8\) evaluations of \(X^{j+1}(1-X)(X-a)\), which vanish at \(a\); the same argument applies. This is coefficient algebra in the true mixed Gram, not an assumption that either endpoint-zero shape is an actual tableau.

The full corrected operator has rank three. At the whole degree-186 place used below, \(Q_L(0)=Q_R(1)=0\) while \(Q_L(1),Q_R(0)\) are units, so these are independent exact kernel vectors. Every actual shape therefore has the form \(Q=\alpha Q_L+\beta Q_R\). Since both actual endpoints are live, \(\alpha\beta\ne0\); choose the common-scale normalization \(\alpha=1\), \(t=\beta/\alpha\). No assertion of integrality is made until the full-degree quadratic condition below.

## 2. Both actual calibrated hulls are width-measured, regardless of the unknown shape parameter

In an own coordinate \(Y\), width \(w\), calibrated half \(h=w/2\), and live derivative slopes \(\ell_0,\ell_1\), the two-coefficient sparse inverse has the form
\[
 Q=U_fY^2(w-Y)
 +(Y-h)\bigl[(W_fY+A_f)Y(Y-w)+(T_fY+B_f)(w\ell_0-(\ell_0-\ell_1)Y)\bigr],
 \qquad B_f=t_{\rm own}A_f .
\]
All five coefficients are linear functions of the shape polynomial. On its **own** pure endpoint basis vector, \(Q(0)=0\) gives \(B_f=0\). The same vector has
\[
 w\ell_1 Q'(0)+\ell_0 Q(w)=0
\]
because its two derivatives are the derivatives of the literal representer \((Y-w)Q\) paired with the seventh-boundary slope direction (up to the harmless common sign on the right). This follows from \([L_7,R_8]=0\) for \(Q_L\) and \([L_8,R_{11}]=0\) for \(Q_R\). The left-hand side is \(w^3\ell_1 A_f/2\) when \(B_f=0\), so \(A_f=0\) as well. Hence each true \(t_{\rm own}=B_f/A_f\) on the actual pencil may be measured on the **other** pure endpoint basis vector. This quotient is independent of \(t\), and all denominators are checked units at the whole selected width place. The calibrated monic cubic hull in its own variable is
\[
 Y(Y-w)(Y-h)+t_{\rm own}(Y-h)(w\ell_0-(\ell_0-\ell_1)Y).
\]
It is thus width-measured, and can be normalized to value 1 at its own origin. Call the physical normalized cubics \(h_L(X),h_R(X)\). The forward \(P=w[U_f+(T_f/t_{\rm own}-W_f)(Y-h)]\) is now linear in the common shape \(Q_L+tQ_R\).

## 3. Literal paired responses eliminate the ordinary shape denominators

Keep \(f_L(X)=X^2(a-X)/a\), \(f_R^\circ(X)=(1-X)^2(X-d)/b\), and the literal peeled point rows
\[
 D_L(x)=\ell_x-\mathscr P(x)\ell_a/\mathscr P(a),\qquad
 D_R(x)=r_x-\mathscr Q(x)r_d/\mathscr Q(d).
\]
The already paid calibrated cubic identity gives the forward correction after pairing against an opposing row \(R\) which annihilates \(L_7\):
\[
 S_{L,R}(x)=h_L(x)[D_0,R]/x-[D_L(x),R]/f_L(x).
\]
It is used only at \(x=s,z\), distinct from the endpoints and plateau roots in this whole width field as checked at the place below. There is a matching reverse formula \(h_R(x)[L,E_0]/(1-x)-[L,D_R(x)]/f_R^\circ(x)\) for \(L\) annihilating \(R_{11}\). These identities are the degree-five calibrated interpolation, not an assumption that the inner response itself is calibrated.

At physical 9, \([L_9,R_8]=0\) and \([\ell_a,R_8]=0\), so the actual response is width-only:
\[
 F_9=-D_8\big/S_{L,R_8}(s).
\]
At physical 10 the true mixed square mass and the true mixed primitive mass, each with \(C-s\), give
\[
 p_{10}/V_L(10)=J_0/(I_1-sI_0).
\]
Indeed only physical 10 survives in both mixed sums and its two square-clock reads are live. Write \(g=[D_L(z),R_{11}^\circ]\) and
\[
 K=\frac{J_0}{I_1-sI_0}\frac{a(z-a)[\ell_a,R_{11}^\circ]}{\mathscr P(a)}.
\]
Using \(V_L(10)=a(z-a)(F_{10}-f_L(z))\), the actual \([L_{10},R_{11}]=0\) equation becomes
\[
 g-K f_L(z)+F_{10}(S_{L,R_{11}^\circ}(z)+K)=0.
\]
This measures \(F_{10}\) by a width quotient. The reverse primitive is literally zero at physical 10, so \([L_8,R_{10}]=0\) similarly measures the reverse \(F_{10}^*=-[L_8,D_R(z)]/S_{R,L_8}(z)\). All three response denominators, and \(F_{10},F_{10}^*\), are units at the whole place below, so they are nonzero in the exact width field. In particular \(\kappa=F_{10}^*/F_{10}\) is now width-only. These new response measurements use precisely the indicated mixed grade-five row pairings and the already paid shifted mixed products, with no reverse order-eleven square.

Set \(F_R=f_R^\circ/\kappa\), and retain the actual paired affine residuals \(X_L,X_R\) in \(Q-Pf_L=X_L h_L\), \(Q-PF_R=X_R h_R\). At \(x=s,z\), the actual response is measured, so
\[
 X_L(x)=L_x P(x),\qquad X_R(x)=R_x P(x),
\]
where \(L_x=(F_x-f_L(x))/h_L(x)\), \(R_x=(F_x-F_R(x))/h_R(x)\), with \(F_s=F_9,F_z=F_{10}\). These coefficients depend only on widths. Their product \(A_z=L_zR_z\) is live by the actual nonzero mixed square-clock mass at \(z\). The third-pool affine remainder is consequently the linear interpolation
\[
 U(x)=\frac{A_z P(z)(x-s)-L_sR_sP(s)(x-z)}{z-s}.
\]
It is linear in \(t\), without any shape-dependent inverse. So is \(B_\tau=Q(f_L+F_R)-P f_LF_R+h_Lh_RU\).

Use the true structural identity \(X_LX_R-PU=\lambda_*(X-s)(X-z)\). The polynomial derivative at \(z\), using the displayed point readings, gives
\[
 \frac{\lambda_*}{P(z)}
  =\frac{X_L'R_z+X_R'L_z-A_z P'-U'}{z-s}.
\]
In the ordinary pair law only \(\Gamma\lambda_*\) occurs, where the true single-\(z\) mixed scale is \(\Gamma=(I_1-sI_0)F_{10}/(ab\kappa A_z P(z))\). Thus the last factor of \(P(z)\) cancels exactly, yielding a width constant times the linear expression on the right. This is a polynomial derivative identity and applies also when \(P\) is constant. It uses the true live \(P(z)\), not a formal saturation based on a residue common factor.

Substitute into the two actual ordinary plateau laws. Their first term is the product of the linear \(B_\tau(x)-fQ(x)\) and the linear compensated moment \(W_x=(x-s)M_{\Omega Q}(x)-\rho Q(s)\). Their second term is the product of the two linear factors \(\Gamma\lambda_*\) and \(Q(x)-fP(x)\), up to width constants. Here \(f=-a^2/2\) or \(-b^2/(2\kappa)\) is the actual calibrated pair response. Therefore both laws are **quadratic polynomials in \(t\)**, with no shape-dependent denominators. This is an actual extra ordinary constraint, not another redundant check of first-pool projectivity on the moment pencil.

## 4. Complete whole width and shape exit

Take the full-degree simple width place \((p,a,b)=(29,2,14)\) on the exact irreducible degree-186 factor. The \(a\)-derivative is 13, the original \(G_R\) keeps its full \(b\)-degree ten with \(b\)-derivative 20, and the whole \(G_R,G_L\) residue gcd is \(b-14\). Thus every candidate width over the selected exact \(a\)-field embedding is integral and reduces to that same width. All width flags and all width-only denominators in the preceding construction are units there.

The measured moment basis, responses and calibrated product data are:
\[
 Q_L=(0,10,14,13,11),\quad Q_R=(28,17,3,6,4),\quad
 (F_9,F_{10},F_{10}^*,\kappa)=(1,12,8,20),
 \quad (t_L,t_R,s,z,\rho)=(4,21,6,4,12)\pmod{29}.
\]
The two actual no-shape-denominator ordinary rows reduce to
\[
              19t^2+6t+2,\qquad 17t^2+5t+17 .
\]
Both retain full quadratic degree. Thus a root of the first exact equation would be algebraic and integral at the selected width place. The whole residue gcd is 1: the linear combination is \(7t+1\) modulo 29, with sole root 4, at which the first polynomial is 11. Therefore **no actual shape over the whole exact degree-186 width field** can satisfy both paid ordinary marks. This excludes simultaneous left and right temporal content loss, not the separate common primitive-vector basepoint mask.

Replay with **python3 -B replay_erk11_dormant8_simultaneous_temporal_exit.py** and python-flint 0.9.0. The standalone script checks the exact width projection, all field ingress guards and the complete quadratic incompatibility. The exact run took 5.12 seconds. Adjacent portable Lean, checked on 4.34.1, 4.35.0, 4.36.0 and 4.37.0-rc1, checks the scalar derivative factoring and quadratic elimination, not the full tableau topology or local field transfer.
