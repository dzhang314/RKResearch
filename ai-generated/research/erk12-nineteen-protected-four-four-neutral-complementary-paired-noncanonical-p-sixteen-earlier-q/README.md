# On the earlier-q chart, a P-score cannot occupy stage 16

**Theorem.** Consider an original real strictly explicit 19-stage tableau of ordinary order twelve satisfying the [protected neutral complementary four/four genuinely nonliteral paired hypotheses](../erk12-nineteen-protected-four-four-neutral-complementary-two-accessories-paired-nonliteral/README.md), with the two prescribed early pairs and no canonical peer on the later positive \(Q\)-fibre. Suppose the honest stage at the later \(Q\)-clock precedes the final two positive scores, which occupy stages 17 and 18, and \(hA\ne 0\). A positive \(P\)-score cannot occupy stage 16.

The point of considering the *actual* column 16 is that it leaves only one parameter for all three final weights. The first-score order conditions then determine the clock of the otherwise unrestricted exterior stage. After that, the only continuous parameters needed to test the last six stages are the slope and the relative contribution of two stages at the same clock.

## 1. Three final weights determine the exterior clock

Call the first honest score \(a\), the later honest \(Q\)-stage \(H\), its late raw peer \(R\), and the exterior raw \(I\). Write \(C,D,E\) for the three positive \(P\)-stages in chronological order; in the proposed placement they occupy 16,17,18. Write \(s_j=1-c_j\) and \((s_H,s_R,s_C,s_D,s_E,s_I)=(t,t,u,y,x,z)\). These five clock values are distinct. In particular \(x,y,u,t\ne0\); we do **not** assume \(z\ne0\). Let \(\beta_j\) denote the known ordinary weight of each honest stage, and \(K_j=A_{j,a}\) its nonzero first-score tap.

The [original three column identities at the end](../erk12-nineteen-protected-four-four-neutral-complementary-paired-p-sixteen-complete/README.md) give
\[
 \begin{split}
 \chi&=1+2\tau(y-x)/x,\\
 U&=(1-2\tau)u+3\tau y,\qquad
 V=[1-2\tau+2\tau(\tau+1)y/x]u-\tau y(2\tau-1),\\
 h_C&=-\beta_Cu^2U/V,\qquad
 h_D=-\beta_D y^2/\chi,\qquad h_E=-\beta_E x^2 .
 \end{split} \tag{1}
\]
Here \(\tau\ne0\); \(\chi\ne0\) follows from the actual stage-17 equation. The polynomials \(U,V\) cannot vanish together on these fixed clocks by the cited computation; the actual stage-16 equation \(Vh_C=-\beta_Cu^2 U\) and \(h_C\ne0\) guard both.

The three annihilated [first-score moments](../erk12-nineteen-protected-four-four-neutral-complementary-paired-noncanonical-stationary-final-q/README.md) have masses \(h_jK_j\) at \(s_j\) for \(j=C,D,E\), combined mass \(M=h_HK_H+h_RA_{R,a}\ne0\) at \(t\), and mass \(h_I A_{I,a}\) at \(z\). To eliminate the unknown mass at \(t\), use
\[
 D_0\coloneqq\sum_{j=C,D,E} h_jK_j(s_j-t),\qquad
 N_0\coloneqq\sum_{j=C,D,E} h_jK_j(s_j-t)s_j .\tag{2}
\]
If \(I<a\), the mass at \(I\) is also zero, so both expressions vanish by the first two nonconstant moments. In any chronology, testing against \((s-t)(s-z)\) gives \(N_0=zD_0\).

At every one of the fifteen fixed-clock orientations the numerators of \(D_0,N_0\) are coprime cubics over the exact Lobatto field. This gcd is taken **before** dividing by either numerator or removing any slope factor. They cannot vanish simultaneously. It follows that \(I>a\) and \(D_0\ne0\). Testing now against \(s-z\) determines the combined mass:
\[
 z=N_0/D_0,\qquad M=-\frac{\sum_{j=C,D,E} h_j K_j(s_j-z)}{t-z}.\tag{3}
\]
Hence \(a=12\) and \(H,R,I\) occupy 13–15 in some order.

The value \(\tau=1/2\) is ruled out *before* inverting any suffix matrix. Indeed (1) then gives \(h_j=-x\beta_j s_j\) on \(C,D,E\), and the genuine adjoints imply \(wA=w(I-C_{\rm diag})/2\) for \(w=h+x b^\top(I-C_{\rm diag})\), where \(C_{\rm diag}=\operatorname{diag}(c_i)\). The entry at the terminal unit clock is zero, while \(w_R=h_R\ne0\). Strict triangularity forces the last nonzero coordinate of \(w\) to have a zero reflected clock. It must be at or after \(R\); among these positions only \(I\) can have that clock. This forces \(z=0\) and hence \(N_0=0\). Direct evaluation of its original numerator at \(1/2\) is nonzero at all fifteen orientations, with both denominators of (1) nonzero there.

## 2. Seven equations on the actual six-stage suffix

Use the [two-stage normalization](../erk12-nineteen-protected-four-four-neutral-complementary-paired-noncanonical-exterior-sixteen-earlier-q/README.md): \(\mu=h_H K_H/M,\lambda=1-\mu\), both nonzero; set \(\sigma_H=M/K_H,\sigma_R=h_R/\lambda\), and \(\sigma_j=h_j\) elsewhere on the six sites. The normalized entries of \(A\) are \(\sigma_i A_{ij}/\sigma_j\); normalized row entries are divided by \(\sigma_j\). Write \(b'_j=\beta_j/\sigma_j\) at honest stages, \(b'_I=b'_R=0\) and \(h'_j=h_j/\sigma_j\). The normalized \(h\)-entries on \(H,R\) are \(\mu,\lambda\); the generator of the one-dimensional space \(K\) on the two late sites has entries \(1,-1\). Thus **adding** the normalized \(H,R\) values of a row in \(K+h\mathcal P_d\) gives its polynomial value at \(t\).

For a physical column \(j\), the normalized tap to a later site \(i\) has coefficients \((b'_i s_i,b'_i s_i^2,h'_i)^\top\) in the three actual adjoint equations. With \(\gamma'_j=(b'_j s_j^2+h'_j)/2\) the right hand side is
\[
 \left(\gamma'_j,\quad b'_j s_j^3/3+h'_j\big[s_j/3+\tau(2y/(3x)-1)(s_j-x)\big],
 \quad h'_j\tau(s_j-x)\right)^\top.\tag{4}
\]
At \(D\) this yields the unique final tap \(-x\gamma'_D\). At \(C\) the first two equations give the taps to \(D,E\), and the third holds by (1). On the remaining three columns subtract the contributions from strictly later internal sites among 13–15. The coefficient matrix for \(C,D,E\) is invertible: up to nonzero factors its [original determinant](../erk12-nineteen-protected-four-four-neutral-complementary-paired-p-sixteen-complete/README.md) is \(\tau^2(2\tau-1)\). Consequently every unknown suffix tap is affine in the three strict taps among 13–15. None of those three need be nonzero.

Take the genuine grade-six selector compensated on \(I,C,D,E\), and the [grade-seven selector with zero exterior value](../erk12-nineteen-protected-four-four-neutral-complementary-paired-noncanonical-second-p-sixteen-earlier-exterior/README.md#2-one-genuine-forward-condition-using-only-fixed-sites) compensated on \(C,D,E\). In the chosen coordinates both have value one at \(H,R\); the compensating values are minus the Lagrange cardinals of the indicated clock set evaluated at \(t\). Their scalar models on honest stages use the *unnormalized* inputs. For grade six one interpolates those inputs, takes a primitive, and adjusts by a multiple of the primitive of the fixed honest-node polynomial, using the zero actual advance at \(a\). For grade seven the correction is this same primitive times an affine function; use \(a,H\), with the **actual** grade-seven advance at \(H\) and not an assumed zero there. This gives equations 0,1,2 below.

For the other four equations use the original rows \(r_2=\gamma(I-C_{\rm diag})A-\gamma(I-C_{\rm diag})^2/4\), \(r_3=\gamma(I-C_{\rm diag})^2A-\gamma(I-C_{\rm diag})^3/5\), and \(kA\), which belong to \(K+h\mathcal P_2,K+h\mathcal P_3,K+h\mathcal P_3\), respectively. Subtract the quadratic interpolating each row's normalized readings at \(I,D,E\). At \(H\) use the sum of the \(H,R\) readings. For \(r_2\) the two differences at \(C,H\) vanish; for each cubic row they agree after division by the respective nonzero \((s-z)(s-y)(s-x)\). This gives equations 3–6.

| Row | Actual condition |
|---|---|
| 0,1 | grade-six advances at \(H,C\) |
| 2 | grade-seven advance at \(C\), calibrated at \(a,H\) |
| 3,4 | quadratic agreement for \(r_2\) at \(C,H\) |
| 5,6 | cubic agreement for \(r_3,kA\) |

If \(I\) follows both late \(q\)-sites, the interpeer tap is zero. Indeed \(kA\) vanishes at the four later distinct off-\(K\) clocks \(I,C,D,E\), so its cubic part vanishes. On its last \(K\)-site the reading also vanishes by strictness, so its \(K\)-part vanishes. The reading on the first of those two sites now forces their intervening tap to vanish. Equations 0 and 3 in these orders contain no remaining free tap.

## 3. Six chronological orders

In each row of this table the listed univariate polynomials in \(\tau\) must vanish simultaneously. A digit string of length four denotes the determinant of the four corresponding affine equations, using the three tap coefficients and the constant term as columns. Such a determinant must vanish whenever the system has a solution, even if its coefficient columns are dependent.

| Order at 13–15 | Necessary polynomials |
|---|---|
| \(R,H,I\) or \(H,R,I\) | the constant terms of rows 0 and 3 |
| \(H,I,R\) | row 0 (no tap) and minor 1345 |
| \(I,H,R\) | minors 1234 and 0125 |
| \(R,I,H\) | the \(\mu\)-resultants of minor 0123 with each of 0136, 0126, 1346 |
| \(I,R,H\) | the \(\mu\)-resultants of minor 1234 with each of 0345, 1345, 1245 |

All minors, Sylvester determinants, and removals of guarded factors are computed in characteristic zero before reduction at a good place. The guards consist of fixed nonzero scalars; \(\tau,2\tau-1,\chi,U,V,D_0,M,\mu,\lambda\); differences of distinct clocks; and the invertible final-column matrix in (4). Dividing out factors of those quantities does not remove a solution of the original chart. At a recorded place of the degree-eight fixed-clock field the univariate polynomial degrees all survive and their gcd is one. A common characteristic-zero root is impossible: after making the polynomials monic over the valuation ring at that place, any common monic factor is integral over that ring, hence also specializes to a common monic factor of positive degree. Thus the finite reductions certify characteristic-zero *nonvanishing*, not merely the absence of points over a finite field.

**Replay.** Python 3 and python-flint 0.9.0; the fifteen orientations represent all 120 assignments of the fixed clocks. Each is checked against all six internal stage orders.

    sha256sum -c SHA256SUMS
    sha256sum -c PINNED_SIBLING.sha256
    set -o pipefail
    python -B certificate.py | diff -u certificate.expected.txt -

This is a written argument with exact arithmetic replay, not a new Lean endpoint or an exclusion of an unrestricted 19-stage tableau.
