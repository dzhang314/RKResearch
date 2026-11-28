# Dormant 8 sharing active 9: finite widths at a left endpoint zero

> **Later result:** The [complete left-endpoint exclusion](../erk11-dormant8-left-endpoint-exit/ERK11-NONZERO-TEN-TWELVE-DORMANT8-LEFT-ENDPOINT-EXIT.md) now rules out this entire mask.

Use the ordered-field, all-live 17-stage ERK11 chart with two half-clock carriers, both seventh boundaries new, both full plateau pairs, and \(q=10,n=12\). Dormant physical 8 shares clock \(s\) with active 9; physical 10 is the distinct singleton at \(z\). Both initial slope pairs are live and the actual weight at 8 has been measured. If the actual second pool satisfies \(Q(0)=0\), the widths lie in a finite set. The argument also earns a simpler nonzero port on either endpoint-zero mask, without excluding the widths or changing the stage bound.

## The endpoint port does not vanish

Use the mixed inverse Gram \([L,R]\) normalized by \([L_i,R_j]=\delta_{ij}/b_i\) on physical rows 7–11. Write \(\ell_x,r_x\) for the anchored point evaluations in physical coordinates and \(d=1-b\). For the normalized matrix \(210N\) and the rational Jacobi polynomials from the [full-rank proof](../erk11-dormant8-full-moment-rank/ERK11-NONZERO-TEN-TWELVE-DORMANT8-FULL-MOMENT-RANK.md), the exact polynomial identities are
\[
 [\ell_x,r_y]=x(1-y)K(x,y),\quad
 K(x,y)=210\sum_{i,j=0}^{4}x^iN_{ij}y^j,\quad
 (x-y)K(x,y)=105\bigl(J_5(x)J_4(y)-J_4(x)J_5(y)\bigr).
\]
The replay verifies the kernel identity and \(\gcd(J_4,J_5)=1\).

Set \(A_0=[\ell_a,r_d]\). On \(Q(0)=0\), the true left endpoint representative gives \([\ell_a,R_8]=0\) with \(R_8=r_s+\eta r_d\). If \(A_0=0\), it follows that \([\ell_a,r_s]=0\). The mixed nonzero flags and distinct \(a,d,s\) give both Jacobi minors through \(a\), hence also the remaining minor since the Jacobi pair at \(a\) is not the zero row. The three minors force the previously excluded irreducible degree-60 width locus. Its whole \(p=31\) place gives incompatible first-pool lines using the actual same-clock rows and corrected moments, independent of a prior exact full-rank hypothesis. Thus \(A_0\ne0\).

On \(Q(1)=0\) the right representative gives \([L_8,r_d]=0\), with \(L_8=\ell_s-\mathscr P(s)\ell_a/\mathscr P(a)\). Then \(A_0=0\) gives \([\ell_s,r_d]=0\), and the same contradiction uses the two minors through \(d\).

## Homogeneous opposite temporal equation on the left mask

On \(Q(0)=0\), \(\eta=-[\ell_a,r_s]/A_0\). Write \(s=S/H\), \(S=C_2\), and use the live representatives
\[
 \widehat R=A_0H^5R_8,\qquad \widehat L=\chi L_8,\qquad
 \chi=\frac{a^5H^3}{s(s-a)}.
\]
For \(\widehat L\), take the exact componentwise polynomial quotient of \(a^5\ell_X-30\mathscr P(X)\ell_a\) by \(X(X-a)\) and homogenize the cubic row at \(S/H\) by \(H^3\). The components of \(H^5r_s\) are \((H-S)S^jH^{4-j}\) for \(0\le j<5\). This avoids expanding large rational quotients.

Take the actual live right pair \(r_0=[\widehat L,E_0]\), \(r_1=[\widehat L,E_d]\) and \(R_{11}^\circ=r_0E_d-r_1E_0\). Take the left pair \(v_0=[D_0,\widehat R]\), \(v_1=[D_a,\widehat R]\). Simplicity of the left zero and the true seventh off-diagonal make these live. The actual left direction is \(L_7^\circ=v_0D_a-v_1D_0\). The first width equation is \([L_7^\circ,R_{11}^\circ]=0\).

Let \(k(X)=[\ell_X,\widehat R]\) and let \(Q_{\mathrm{rep}}=(k(X)-k(a))/(X-a)\) be the exact polynomial divided difference representing \(Q\). At the true active singleton its value \(Q_{\mathrm{rep}}(s)\) is live, and the actual dormant diagonal satisfies
\[
 [\widehat L,\widehat R]=\chi(s-a)Q_{\mathrm{rep}}(s)=\chi A_0 H^5D_8,\qquad
 D_8=[L_8,R_8]=1/b_8.
\]
Use \(A_R=[L_7^\circ,r_d]\), \(u=[L_7^\circ,E_0]\), \(B=[\widehat L,r_d]\).
The two right same-clock comparisons pair actual active \(R_9\) with \(L_7^\circ,\widehat L\), eliminate the actual primitive difference of the two copies, and give
\[
 br_1 f_R(s)Q_{\mathrm{rep}}(s)(A_Rr_0-uB)
 -(1-s)\chi D_8 A_R X_R^\sharp=0,
\]
where \(f_R(s)=(1-s)^2(s-d)/b\) and \(X_R^\sharp=(s-d)r_1Q_{\mathrm{rep}}(1)-(1-s)r_0Q_{\mathrm{rep}}(d)\). Substitute the measured diagonal and cancel only live \(Q_{\mathrm{rep}}(s)\) and the previously earned guard \((1-s)\). After homogenizing, the second width equation is
\[
 S(H-S)(S-dH)r_1A_0(A_Rr_0-uB)
 -a^5 A_R\bigl((S-dH)r_1Q_{\mathrm{rep}}(1)
              -(H-S)r_0Q_{\mathrm{rep}}(d)\bigr)=0 .
\]
No individual fixed moment determinant or affine profile pivot is needed.

## Finite characteristic-zero system

The replay deflates only previously earned mixed width and nonzero slope or port factors, the already excluded \(a=1,d=0,a=b\), and contents of actual nonzero direction vectors. The two resulting polynomials have bidegrees \((21,18),(32,29)\); the first is irreducible and primitive in \(b\), and their exact gcd is 1. An independent earlier choice of width representatives gives the same first polynomial up to a unit with a larger second bidegree \((38,31)\).

The resultant in \(b\) is therefore nonzero and has \(a\)-degree at most \(18\cdot32+29\cdot21=1185\). Every affine width pair, including leading-degree losses, projects to this resultant. The primitive \(b\)-content prevents a vertical fibre, so this is a genuinely finite system. No resultant roots are asserted feasible or excluded.

Replay the adjacent Python script with python-flint 0.9.0. The portable Lean companion checks the exact kernel polynomial and cleared transitivity over arbitrary commutative rings on 4.34.1, 4.35.0, 4.36.0 and 4.37.0-rc1. The actual tableau ingress and algebraic width transfer remain mathematical.
