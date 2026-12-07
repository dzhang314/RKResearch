# Complete nonneutral nonfixed four/four host exclusion by three linear functionals

**Theorem.** There is no real strict nineteen-stage ordinary ERK12 tableau in the aligned full-spread late-surplus single-escape \(r=q=4\) chart with a nonfixed reverse host and ordinary nonneutrality.

The [nonneutral stationary-host structure](../erk12-nineteen-late-surplus-four-four-nonneutral-nonfixed-host-structure/README.md) already provides two exact barycentric linear constraints on a degree-five model-node hull, for every affine ordinary coupling \(T\ne0\). One further scalar moment functional, independent of the unknown amplitude of the early host companion, suffices. All three functionals descend to a three-dimensional quotient by the fixed cubic P; an exact twenty-case determinant proves they are independent there. This proves the complete claimed exclusion, irrespective of which early physical site is the nonmodel host or whether its amplitude is zero. The same short quotient argument also replaces much of the earlier neutral nonfixed chronology elimination once its structure and barycentric identities are established. The unrestricted real ERK12 interval remains 19–20.

## 1. The true scalar functional from two honest receivers

Retain all notation and chronology of the preceding structural theorem. Normalize \(P(X)\) to monic, scaling the pure \(w\) and \(z=P(c)-w\) by the same nonzero scalar. Denote by \(a,b\) the forward numerical labels of the two positive Q-scores in their physical order; here \(b\) is a scalar clock, not the tableau output row. The earlier nonmodel host companion precedes a, and the other two host peers are at physical15,16. The unique silent repeat raw is at physical4 or5, and \(\tau=2c_3\ne0,\kappa\) is its common clock with the repeat model. The actual dirty axis is singleton2, with a zero tap into either honest receiver because \(Ad=w_{\rm original}\) and their honest w-reads are zero. All other strict predecessors of a or b are either the literal origin, model raws, or a itself before b. In particular the four measured reverse labels (including any active P-root) all occur physically at or after13 and are not donors to these scores.

Let \(Z_\kappa\ne0\) be the z-value \(P(\kappa)-W_0\) on the earlier nonmodel host, and let \(Z_\tau\ne0\) be its value on the silent repeat raw. The genuine grade-five accessory pure \(u\) with second coordinate zero has localized components \(u^\kappa,u^\tau\) supported on the two nonmodel host peers and the silent repeat; write
\[
          z=\lambda_\kappa u^\kappa+\lambda_\tau u^\tau
\]
on those raw peers, with both \(\lambda_\kappa,\lambda_\tau\ne0\). Every model has \(u=z=0\), and honest scores have \(u=0\) and \(z=P(c)\).

Use \(Jf(v)=\int_0^v f(X)\,dX\), \(I_j(v)=J[X^jP(X)](v)\), \(j=0,1,2\). Among polynomials \(\ell\) of degree at most two and zero constant term choose a nonzero one satisfying \(\lambda_\kappa\ell(\kappa)=\lambda_\tau\ell(\tau)\) (one homogeneous equation in two coefficients). Correct the actual input \(\ell(C)z\) by \(-\lambda_\tau\ell(\tau)u\) and by the actual d-axis to kill its second read. It is a genuine grade-at-most-five numerical column with unchanged scalar model \(\ell P\). It vanishes on all raw peers before these honest Q-receivers and on the origin. Strictness at the first honest a gives \(J[\ell P](a)=0\), so up to a nonzero scale
\[
                         \ell(X)=X[I_2(a)-I_1(a)X].
\]
The fixed guards \(I_1(a),a,P(a),I_2(a)-aI_1(a)\) are nonzero by the exact determinant packet in §3. At the second b only the true preceding honest a-coordinate can contribute to this input, so its actual tap k into b is exactly
\[
                    k=\frac{I_2(a)I_1(b)-I_1(a)I_2(b)}
                               {aP(a)[I_2(a)-aI_1(a)]}.           \tag{1}
\]
This is the same computation as in the earlier neutral nine-ten proof, but it has not assumed \(Z_\kappa=P(\kappa)\) or introduced any new nonzero host-amplitude condition.

Define
\[
       g_j=I_j(b)-kP(a)a^j,\qquad
       r=g_1/I_1(a),\qquad c_0=(g_0-rI_0(a))/P(0).
\]
Equation (1) gives \(g_2=rI_2(a)\). For each receiver \(v=a,b\), let \(B_0(v),B_\kappa(v),B_\tau(v)\) be its actual taps to origin, earlier nonmodel host and silent repeat raw, respectively. They are the only nonzero z-donors apart from the honest a-tap into b: the dirty tap is zero. The true grade-five profile data \(C^jz\) and grade-six honesty therefore give
\[
\begin{aligned}
 I_j(a)&=P(0)B_0(a)0^j
             +Z_\kappa B_\kappa(a)\kappa^j+Z_\tau B_\tau(a)\tau^j,\\
 g_j&=P(0)B_0(b)0^j
             +Z_\kappa B_\kappa(b)\kappa^j+Z_\tau B_\tau(b)\tau^j,
                         \qquad j=0,1,2 .
\end{aligned}
\]
As \(0,\kappa,\tau\) are distinct and \(P(0),Z_\kappa,Z_\tau\ne0\), comparison of these three-node Vandermonde equations gives
\[
       B_\kappa(b)=rB_\kappa(a),\quad
       B_\tau(b)=rB_\tau(a),\quad
       B_0(b)=rB_0(a)+c_0 .                                   \tag{2}
\]
In particular (2) does not depend on \(W_0\).

Let \(M_5\) be the total monic hull of the five distinct early offhost model labels, as in the structural theorem. This degree-five polynomial vanishes at **every** model preceding either receiver. It also vanishes at the silent repeat raw because the repeat model has that clock and belongs to the five labels. The possible fifth model later than one or both receivers is not a donor, and its zero in the hull causes no additional term. The scalar column \(M_5(c)\) is a genuine grade-five column; grade-six honesty gives the two actual scalar moments
\[
 \begin{aligned}
 JM_5(a)&=B_0(a)M_5(0)+B_\kappa(a)M_5(\kappa),\\
 JM_5(b)&=B_0(b)M_5(0)+B_\kappa(b)M_5(\kappa)+kM_5(a).
 \end{aligned}
\]
There is no term from the dirty axis or a later nonmodel host. Subtract r times the first from the second and use (2), proving
\[
 L(M_5)=0,\qquad
 L(M)=JM(b)-rJM(a)-kM(a)-c_0M(0).                         \tag{3}
\]
This holds for all three physical score index pairs and for arbitrary first-six host status. In fact the derivation does not require the precise pair beyond both scores preceding12.

## 2. Three functionals on one quotient, not the individual unknown clocks

Let \(\rho_0,\rho_1,\rho_2\) be the three distinct reflected P-roots and \(x_j=1-\rho_j\) their forward labels. Let \(p=1-\kappa\) be the nonfixed stationary host and normalize its reflected fixed cubic \(\mathcal P\) to monic. In the notation of the structural theorem,
\[
 D_z=6\mathcal P(p)-p^3,\qquad
 N_z=p[3\mathcal P(p)-p^2(s_1-2p)],
 \qquad
 B_j=\omega_{x_j}P'(x_j)\rho_j^2(\rho_j-p)^2(N_z-\rho_jD_z).
\]
Here \(s_1\) is the root sum of \(\mathcal P\); the use of forward derivative instead of reflected differs by a single common nonzero scalar, invisible to equality of the three values. The exact ordinary Cauchy cancellation of that theorem, including both inactive and active P-root alternatives, gives
\[
 \Psi_j(M_5)=0,\qquad
 \Psi_j(M)=B_0M(x_0)-B_jM(x_j),\quad j=1,2.                 \tag{4}
\]
The \(B_j\) here are fixed scalar coefficients, not tableau taps.

Each of \(L,\Psi_1,\Psi_2\) on \(\mathbb R[X]_{\le5}\) annihilates \(P\mathbb R[X]_{\le2}\). For the two \(\Psi\) this is immediate from the P-roots. For L, take the three basis polynomials \(P(X)X^j,\ j=0,1,2\): their values in (3) are \(g_j-rI_j(a)-c_0P(0)0^j=0\) by (1),(2) and the definition of \(g,r,c_0\). Linearity proves the claim. Thus all three descend to the three-dimensional quotient
\[
                   \mathbb R[X]_{\le5}/P\mathbb R[X]_{\le2}.
\]
Since P is monic cubic, the classes of \(1,X,X^2\) form a basis by the ordinary polynomial division algorithm. Consequently independence of the three linear functionals is exactly nonvanishing of the scalar determinant
\[
 \det\begin{pmatrix}
 L(1)&L(X)&L(X^2)\\
 \Psi_1(1)&\Psi_1(X)&\Psi_1(X^2)\\
 \Psi_2(1)&\Psi_2(X)&\Psi_2(X^2)
 \end{pmatrix}.                                             \tag{5}
\]
The entire determinant depends only on the fixed complementary roots, the stationary host, and the order of the two Q-scores. It does not depend on any unknown model clock or tableau coefficient. In particular no inference that arbitrary tableau coefficients are algebraic is needed.

Section 3 verifies (5) does not vanish in any of these cases. Equations (3),(4) would then force the residue class of \(M_5\) to be zero, i.e. \(P\) divides \(M_5\). This is impossible because each of the five true effective early model labels has nonzero P-value and all P-roots are distinct. This excludes the full named nonneutral nonfixed host chart.

For comparison, the earlier neutral nonfixed-host proof used separate saturated chronology minors. Its fourth degree-three saturated minor for pair (10,11) actually already tests the same determinant (5): the columns there are the classes of \((X-s)(X-2s)X^i\), \(0\le i\le2\). In the root-evaluation basis this changes determinant by \(\prod_j(x_j-s)(x_j-2s)\) and a fixed Vandermonde factor. The compact checker below directly computes (5) on \(1,X,X^2\), so no saturation, unknown s or chronology-specific determinant is necessary.

## 3. Complete exact twenty-case verification of (5)

Use prime 283. The proper reflected five fixed roots reduce to the five simple values
\[
                       69,\ 106,\ 142,\ 178,\ 215.
\]
The leading coefficients 132 of the fixed quintic and 5 of the stationary cubic \(X\mathcal P'(X)+2\mathcal P(X)\) are units. Iterate all ten three-element reflected P-root sets and both physical orders of the other two forward proper Q-roots. In each of the twenty cases the companion checker forms the three rows of (5) by exact integer arithmetic in the full quotient
\[
              \mathbb F_{283}[p]/(p\mathcal P'(p)+2\mathcal P(p)).
\]
Every divided fixed denominator is nonzero; the fixed factors \(a,P(a),P(0),I_1(a),I_2(a)-aI_1(a)\) and cardinal denominators are checked explicitly. All primitive denominators are integers at most 7, hence units. The scalar Lobatto weights are the exact integrals of the seven-node cardinal polynomials. No inverse of an arbitrary host-dependent coefficient is used. For each resulting determinant its multiplication norm in the cubic quotient is nonzero. The exact receipt is:
\[
 \begin{array}{c|c}
 \text{ordered cases}&20\\
 \text{product of 100 fixed guard residues}&238\pmod{283}\\
 \text{product of 20 determinant multiplication norms}&259\pmod{283}.
 \end{array}
\]
Every factor was checked individually nonzero in the replay.

In characteristic zero, take a place above 283 of the fixed-root splitting field and extend it to the actual stationary host. The fixed roots and stationary host are integral at that place by their defining polynomials with unit leading coefficients. The simple splitting reduction and unit cardinal/fixed guards ensure all coefficients of (5) are integral and reduce to the tested expressions. The multiplication norm of its reduction is a unit in the entire cubic quotient, not merely some selected residue embedding, and hence its evaluation at every residue root of that quotient, including in extensions, is nonzero. Thus the original determinant is nonzero. This is a characteristic-zero proof using exact finite arithmetic; no reduction of unknown model clocks or real tableau entries is performed.

The result is a complete exclusion of the nonneutral nonfixed stationary host within the original real width-nineteen late-surplus four/four chart. Nonneutral fixed Q-host configurations remain separate. No unrestricted endpoint increase or native Lean certificate is asserted.
