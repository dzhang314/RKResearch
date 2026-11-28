# A left-hull-free ordinary plateau test on the right shape-live factor

**Scope.** Use the complete [nonshared right rank-four/quartic chart](ERK11-NONZERO-TEN-TWELVE-NEIGHBOR-NONSHARED-RIGHT-QUARTIC.md): ordered-field all-live ordinary ERK11 at seventeen stages, half-clock two carriers, two genuinely new seventh boundaries, \(q=10,n=12\), full plateau pairs, \(s=c_8=c_9\notin\{0,1,a,d\}\), \(d=1-b\), both \(Q\) endpoint reads live, and actual right nonshared fixed factor \(F_R(a,b)=0\). Inherited ordered geometry is needed for its width and determinant gates. The new formula is characteristic-zero field algebra with the named live reads.

This gives a necessary ordinary two-row condition using **only the measured right hull and profile**, the literal left derivative slopes, and a one-site mixed scale. It never reconstructs the left unordered product, left calibrated hull, or a root of \(P\). The condition is algebraically independent of first-pool compatibility: there are simple characteristic-zero coefficient-field lifts with both shape equations and projectivities passing but this ordinary mark nonzero. These are not ordered-field tableaux. No complete finite-width exclusion or unrestricted stage-bound change is claimed.

## 1. Reconstruct the third response without the root of the first pool

Choose a common normalized shape \(P,Q,B_\tau\) for the physical first, second, third pooled interpolants, so their actual common scale is a scalar \(\gamma\ne0\). The first pooled line is \(P_R^\star=P/\kappa\) in physical coordinates on the right, where the actual reversed response is \(F^\star=\kappa F\). Use
\[
 f_L=X^2(a-X)/a,\qquad f_R=(1-X)^2(X-d)/b,\quad
 H_L=B_L(X),\quad H_R=B_R(1-X)
\]
and write the two measured calibrated identities as
\[
 Q-P f_L=\Lambda_L H_L,\qquad Q-(P/\kappa) f_R=\Lambda_R H_R .
\]
Here \(H_L\) is monic cubic and \(H_R\) has leading coefficient \(-1\), while both \(\Lambda\)'s are affine in physical \(X\). These are true calibrated hull relations at three singleton hits on each orientation, not arbitrary extra algebraic constraints. The true degree-eight identity is
\[
 P B_\tau-Q^2=\lambda D_s,\qquad D_s=-H_LH_R(X-s)(X-z),\quad \lambda\ne0.
\]

Expanding \((Q-P f_L)(Q-P f_R/\kappa)\) gives the polynomial identity
\[
 P\bigl[B_\tau-Q(f_L+f_R/\kappa)+P f_L f_R/\kappa\bigr]
   =H_LH_R\bigl[\Lambda_L\Lambda_R-\lambda(X-s)(X-z)\bigr].
\]
The bracket on the right is \(P\) times an affine polynomial \(H\). If \(P\) is nonconstant, its unique root is not an active singleton because the true \(P\) read there is live. Thus \(P\) is coprime to \(H_LH_R\), so it divides the bracket, whose degree is at most two. If \(P\) is constant, it is nonzero and \(\lambda=-q_4^2\) by taking the degree-eight coefficient. The two affine remainder slopes in physical coordinates are \(q_4,-q_4\), so the bracket's quadratic coefficient vanishes in this case too. Thus
\[
 \begin{split}
  P H&=\Lambda_L\Lambda_R-\lambda(X-s)(X-z),\\
  B_\tau&=Q(f_L+f_R/\kappa)-P f_L f_R/\kappa+H_LH_R H .
 \end{split}
\]
This argument proves divisibility; it does not calculate with a root of \(P\), or assume any leading first-pool coefficient is nonzero.

The physical \(s,z\) are distinct active singleton labels and their \(P\) values are live. Hence \(H\) is just the affine interpolation of \(\Lambda_L(x)\Lambda_R(x)/P(x)\) at \(x=s,z\). Comparing quadratic coefficients also gives
\(\lambda=\Lambda_L'\Lambda_R'-P'H'\).
All formulas allow constant \(P\) without a change of chart.

## 2. The actual left ordinary mark needs neither its hull nor its product

Let \(h=a/2\). Right rank four and its own live endpoint read measure \(Q,P_R^\star,B_R\) and \(\Lambda_R\) from the actual right corrected kernel and temporal row, as in the previous packet. Normalize its physical \(P_R^\star\) to the true left shape by
\[
 \kappa=\frac{Q(h)}{f_L(h)P_R^\star(h)},\qquad P=\kappa P_R^\star .
\]
These evaluations are live because \(h\) is an actual calibrated active singleton. This requires no left first-pool reconstruction; the physical compatibility equation remains a separate necessary width condition.

Write \(\ell_0,\ell_1\) for the actual left derivative pairings against \(R_9\) and \(t_L\ne0\) for its true unordered product, which will cancel. Set
\[
 \Xi_L=t_L\Lambda_L=B_f+T_fX,\qquad
 B_f=-\frac{2Q(0)}{a^2\ell_0},\qquad
 T_f=\frac{2\big(\ell_0Q(a)+\ell_1Q(0)\big)}{a^3\ell_0\ell_1}.
\]
These two coordinates follow from evaluating the known sparse basis at the two derivative anchors. No left time or moment solve occurs. Form \(\widehat H=t_L H\) by interpolating \(\Xi_L(x)\Lambda_R(x)/P(x)\) at \(x=s,z\), and \(\widehat\lambda=t_L\lambda=\Xi_L'\Lambda_R'-P'\widehat H'\). The one-site mixed mass equation of the [quartic packet](ERK11-NONZERO-TEN-TWELVE-NEIGHBOR-NONSHARED-RIGHT-QUARTIC.md) gives
\[
 G=\gamma/t_L
   =\frac{(I_1-sI_0)Q(z)}
          {ab\,\kappa\,\Xi_L(z)\Lambda_R(z)}.
\]
The remainders at \(z\) are live because its literal mixed square-clock mass is nonzero and it is a true singleton distinct from all the calibrated hull roots. No ordinary ghost coefficient or leading \(P,Q\) coefficient is inverted.

At the left physical plateau \(a\), \(f_L(a)=0\) and
\[
 H_L(a)=t_L B_{1,L}(a),\qquad B_{1,L}(a)=a^2\ell_1/2.
\]
Let \(f=-a^2/2\) be its **actual first pair response**, distinct from the calibration polynomial \(f_L(a)=0\). Put
\[
 W_a=M_{\Omega Q}(a)-\frac{\rho Q(s)}{a-s}
     =\int_0^1 X(X-1)(X-d) Q(X)\,dX-\frac{\rho Q(s)}{a-s},
 \qquad \Omega=X(X-1)(X-a)(X-d).
\]
The equality uses \((\Omega Q)(a)=0\). Combining the ordinary numerator and real two-row pair mark of [the affine plateau law](ERK11-NONZERO-TEN-TWELVE-NEIGHBOR-AFFINE-PLATEAU-LAW.md) with the third-response decomposition above gives
\[
 \boxed{
  f B_{1,L}(a)\!
     \left[\Xi_L(a)\bigl(f_R(a)/\kappa-f\bigr)
                 +H_R(a)\widehat H(a)\right] W_a
   =G\,\widehat\lambda\, a(a-1)\bigl[Q(a)-fP(a)\bigr].
 }
\]
Indeed the bracket times \(B_{1,L}(a)\) equals \(B_\tau(a)-fQ(a)\), using \(Q(a)=\Lambda_L(a)H_L(a)\) and canceling exactly \(t_L\); also \(\gamma\lambda=G\widehat\lambda\). This is the precise older two-row law after both cancellations, not a second model fit. It never divides by either \(P(a)\) or \(Q(a)\). It has no dependence on left \(B_L\) or \(t_L\), other than the indicated degree-two anchor expression. The actual right product is already a width-only ratio on \(K_3\) by the rank-two fixed block, so this is a right-measured reconstruction.

## 3. Two exact simple coefficient places demonstrate nonredundancy

The replay reconstructs \(F_R\) and the primitive first-pool projectivity polynomial \(F_\Pi(a,b)\) of bidegree \((111,107)\) from the shared monomial cofactor shape. It does **not** compute their large elimination resultant. At each place below both compensated-temporal profile systems have a live full cofactor; the physical second pools agree and both first-pool lines are live and proportional. All actual denominators for the reconstruction above are units. The finite calculation checks the two width polynomials are zero and their Jacobian is invertible:

| \((p,a,b)\) | \(F_R,F_\Pi\) | Jacobian determinant | left/right boxed terms | difference |
|---|---|---:|---|---:|
| \((29,3,21)\) | \(0,0\) | \(28\bmod29\) in the displayed normalization | \(5,14\) | \(20\bmod29\) |
| \((43,34,20)\) | \(0,0\) | \(21\bmod43\) in the displayed normalization | \(23,16\) | \(7\bmod43\) |

The exact right cofactor shape in the first row has \(Q=(16,23,1,6,10)\), \(P=(20,3)\), \(\Xi_L=(3,1)\), \(\Lambda_R=(6,22)\), \(\widehat H=(9,19)\). Its \(G,\widehat\lambda,W_a,\kappa,t_R\) are \(21,23,15,18,7\) respectively. In particular the difference does not come from an endpoint, first-pool slope, temporary shape coefficient or ghost-selected scale loss.

By two-variable Hensel lifting, the simple pair of equations has an exact solution in each indicated characteristic-zero local field with those residues. Full rank, nonzero shape normalizations and all divisions used here remain units there. The primitive right and left monomial cofactor vectors are exactly proportional by the checked cross identities, so the literal projective compatibilities remain true at the lifts. The width mark nevertheless remains nonzero by the unit residue computation. This proves it is not an algebraic consequence of the compensated-temporal fit and the first-pool projectivity, even on the nonshared fixed factor. The lifts are only coefficient-field witnesses, not real tableaux or candidates that satisfy all inherited ordered conditions.

The standalone deterministic replay uses python-flint 0.9.0 and no coefficient checkpoints. The adjacent core Lean verifies the small cleared third-response and pair-product algebra; the actual graded topology and local width interpretation remain mathematical. No finite fibre of the full quartic width atlas is classified by this note alone.
