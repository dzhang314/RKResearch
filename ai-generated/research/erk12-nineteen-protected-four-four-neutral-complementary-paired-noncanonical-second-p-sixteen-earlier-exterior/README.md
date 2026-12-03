# Noncanonical final-Q tail: when the second earlier P-score is 16, the exterior must follow the first score

**Theorem (original real tableau).** Retain the strict width-19 ordinary order-12 protected neutral complementary four/four [nonliteral paired assumptions](../erk12-nineteen-protected-four-four-neutral-complementary-two-accessories-paired-nonliteral/README.md). At the later positive \(Q\)-clock \(q\), none of the four distinct \(w\)-values is the canonical \(P(q)\). Suppose \(hA\ne0\), and honest \(H\) at \(q\) is one of the final two positive interior scores. If \(C_2\), the second of the two earlier \(P\)-scores, is physical 16, then the exterior raw \(I\) cannot precede the first honest score \(a\).

The exterior may have a completely free clock. To get rid of that parameter, use a grade-seven selector which is zero at the exterior. Its genuine advance at the two earlier \(P\)-scores and the second reflected residual give two affine equations for the single internal tap. They are inconsistent for every possible slope at 16.

## 1. The actual column at 16 leaves at most two slopes

Use the established [final-pair census and noncanonical first-score loading](../erk12-nineteen-protected-four-four-neutral-complementary-paired-noncanonical-exterior-seventeen-final-q/README.md). Write \(R\) for the late \(q\)-raw. The two final scores \(H,D\) occupy stages \(S=17,L=18\) in either order; \(D\) is the remaining \(P\)-score. Under the additional ordering \(I<a\), the actual first two stages of this tail are \(I=12,a=13\), since \(R>a\) and \(a\) is the earliest honest score. Original 14,15 are \(C_1,R\) in either order, and \(C_2=16\). The reflected clocks are denoted by \(s_i=1-c_i\), with
\[
 u=s_{C_1},\qquad v=s_{C_2},\qquad d=s_D,\qquad t=s_R=s_H,\qquad
 x=s_L,\quad y=s_S .
\]
The four fixed clocks \(u,v,d,t\) are distinct; \(s_I\) is distinct from all of them. We never divide by a possibly zero \(s_I\). The first-score taps \(K_i=A_{i,a}\) at the four honest successors are known nonzero constants. The ordinary weights \(\beta_i\) at the honest scores are the positive Lobatto weights.

The actual first-score moments annihilate every quadratic: their masses are \(h_{C_1}K_{C_1}\) at \(u\), \(h_{C_2}K_{C_2}\) at \(v\), \(h_DK_D\) at \(d\), and \(M=h_HK_H+h_RA_{R,a}\ne0\) at \(t\). The exterior contributes zero, since \(A_{I,a}=0\) by strictness. Thus if \(L_j\) is the cardinal at \(j\) on \(u,v,t\), projection gives
\[
 h_{C_i}=\rho_i h_D,\qquad
 \rho_i=-K_D L_{s_{C_i}}(d)/K_{C_i},\qquad M=-h_D K_D L_t(d).
\tag{1}
\]
These are ratios, not claims that the \(h_i\) are fixed before the slope is known. With \(\chi=1+2\tau(y-x)/x\), the actual adjacent reads give \(h_L=-\beta_Lx^2,\ \chi h_S=-\beta_S y^2\). In particular \(\chi\ne0\). They also give \(hA=h\tau(Y-x)\), \(bYA=\gamma\), \(bY^2A=bY^3/3+hE(Y)\), where
\[
 \gamma=(bY^2+h)/2,\qquad E(s)=s/3+\tau(2y/(3x)-1)(s-x)
\]
and \(Y\) denotes the matrix of reflected clocks in the cited proofs.

In the \(C_2\)-column the three rows see only \(S,L\). Eliminating those two taps gives the [literal stage-16 column identity](../erk12-nineteen-protected-four-four-neutral-complementary-paired-p-sixteen-complete/README.md#2-earlier-p-at-16-earn-the-first-score-location-and-the-movable-clock)
\[
 \beta_{C_2}v^2[(1-2\tau)v+3\tau y]
 +h_{C_2}\left\{[1-2\tau+2\tau(\tau+1)y/x]v-\tau y(2\tau-1)\right\}=0.
\tag{2}
\]
Only those three rows and their genuine \(S,L\) entries are used in this identity; it needs no canonical peer. Substitute (1) and the displayed expression for \(h_D\) and clear \(\chi\) when \(D=S\). The replay constructs a degree-two polynomial \(P(\tau)\) in each of the 30 fixed-clock/final-pair orientations. It is coprime to \(\tau,\chi,2\tau-1\); no discarded value is used to prove the obstruction.

## 2. One genuine forward condition using only fixed sites

Normalize \(\widehat A_{ij}=h_iA_{ij}/h_j,\ \widehat b_j=b_j/h_j,\ \widehat\gamma_j=(\widehat b_j s_j^2+1)/2\) on the five sites \(C_1,C_2,D,R,H\), all known \(h\)-active. Let \(\mu=h_HK_H/M,\ \lambda=1-\mu\); both are nonzero by the actual \(kA\)-read at \(a\). Take a selector with normalized entries \(\mu,\lambda\) at \(H,R\) respectively, and minus the three Lagrange cardinal values at \(t\) on \(u,v,d\) at the three \(P\)-scores. Its other entries, **including \(I\)**, are zero.

This is a genuine element of \(E_7\), not a vector chosen solely for its limiting model. Indeed take the [actual \(Z_6,Z_7\)](../erk12-nineteen-protected-four-four-neutral-complementary-paired-noncanonical-stationary-final-q/README.md#2-the-single-original-loading-and-the-two-site-decoder) with compensating sites \(I,C_1,C_2,D\) and \(I,C_2,D\). For \(z=s_I\) the ratio of their \(I\)-coordinates is \(\eta=(t-u)/(z-u)\). It is defined and different from 1. The combination \((Z_6-\eta Z_7)/(1-\eta)\) has the claimed values: it vanishes at \(I\), its \(H,R\) entries are unchanged, and its remaining entries reproduce evaluations of degree-at-most-two polynomials at \(t\) with negative sign. The cardinal coefficients at \(u,v,d\) are uniquely determined by this property. Since \(E_6\subset E_7\), the conclusion follows.

For this selector \(Z\) its degree-at-most-six scalar model \(P_Z\) interpolates its **unnormalized** values on the seven honest nodes. Its genuine advance agrees with \(JP_Z+G\) times an affine correction in the precise sense \(AZ-JP_Z\in G P_1\) on those nodes, where \(J\) is integration from zero and \(G=JF\) for the monic product \(F\) of the honest clock factors excluding the terminal 1. This is the [original grade-eight pure-trace result](../erk12-nineteen-protected-four-four-neutral-complementary-paired-stationary-adjacent/README.md#2-two-actual-paid-selectors-and-their-scalar-models). Calibrate the affine correction at \(a,C_1\). The actual \(a\)-advance is zero because all nonzero inputs follow \(a\), regardless of \(A_{a,I}\). Use the **observed**, not assumed zero, advance at \(C_1\). Thus for \(c=c_{C_1},f=c_{C_2}\) one must have
\[
 (AZ)_{C_2}-\frac{G(f)(f-a)}{G(c)(c-a)}(AZ)_{C_1}
 =JP_Z(f)-G(f)\left\{
   \frac{JP_Z(a)(f-c)}{G(a)(a-c)}
  +\frac{JP_Z(c)(f-a)}{G(c)(c-a)}\right\}.
\tag{3}
\]
In this display \(a\) as an argument of a polynomial denotes the clock of the first honest score. All genuine advances in (3) involve only the five fixed sites.

## 3. The two readings of the single internal tap are incompatible

The chronological pair at stages 14,15 has just one free normalized tap \(e=\widehat A_{15,14}\). Once \(e\) and \(\tau\) are fixed, the three real rows in §1 determine the remaining entries among the five fixed sites. At \(S\) use \(\widehat A_{L,S}=-x\widehat\gamma_S\); at 16 use the two ordinary rows to solve the \(S,L\) taps (the third is (2), also rechecked). In either earlier column \(j\), subtract the contributions of \(e\) if present. The last-three coefficients in the three rows at a suffix site \(i=C_2,S,L\) are \((\widehat b_i s_i,\widehat b_i s_i^2,1)^\top\). The computation checks their three-column determinant is a **unit modulo \(P\)** before solving these equations. Thus the rebuilt taps are affine in \(e\); the calculation does not divide by \(e\) or assume it is nonzero.

The second necessary reading comes from \(\gamma YA-\gamma Y^2/4\in K+hP_2\). Its normalized reads on these five columns are
\[
 r_j=\sum_i\widehat\gamma_i s_i\widehat A_{ij}
             -\widehat\gamma_j s_j^2/4 .
\]
The \(K\)-component cancels in \(\lambda r_R+\mu r_H\). Thus the values \(r_{C_1},r_{C_2},r_D,\lambda r_R+\mu r_H\) at \(u,v,d,t\) must fit a quadratic. No exterior column is used. Subtracting the interpolant through \(v,d,t\) at \(u\) gives another affine equation in \(e\).

In the algebra of polynomials in \(\tau\) over the degree-eight Lobatto field modulo \(P\), put (3) and this quadratic condition in the form \(f_0+f_1e=r_0+r_1e=0\). Necessarily \(f_0r_1-f_1r_0=0\); this does not assume either slope is a unit. The exact characteristic-zero calculation gives a degree-one representative for this determinant and its gcd with \(P\) is one in **all 60** cases (15 field symmetries, 2 choices for \(H\), 2 orders of \(C_1,R\)). Thus it cannot vanish at an actual root of \(P\). There is no numerical sampling and no assumption that \(P\) is irreducible.

Run with python-flint 0.9.0 and Python 3:

    sha256sum -c SHA256SUMS
    set -o pipefail
    python -B replay.py | diff -u replay.expected.txt -

The conclusion is an original-placement exclusion, not an unrestricted new stage bound. The orders with the exterior after \(a\) are not asserted to be excluded by this argument.
