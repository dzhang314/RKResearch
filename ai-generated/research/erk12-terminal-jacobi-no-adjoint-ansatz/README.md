# The exterior rank-one F5 no-go does not require a canonical adjoint ansatz

This extension removes even the \(D_1=-a\nu\) hypothesis, using an actual original-tree mixed product. It still concerns the same explicit nineteen-stage architecture: the five-row dense-three classical RK4 decoder; a rough row followed by eleven nonendpoint honest rows; a physically late mirror with the same reflected clock \(a\ne0,1\) and opposite score; the retained reflected-zero endpoint; strict causal base matrix \(B\); honest scores nonzero; and correction of the mirror relative to the rough row by the honest-supported covector \(-\nu\). The retained endpoint may transmit their difference. Old head output is only the scalar score at the origin. On forward polynomials retain the literal equations
\[
 BEQ'=-EQ+Q(a)e_r,\qquad
 BEK=EJK+\kappa L-JK(a)e_r,\qquad L=Be_r.
\]
The usual additional forward formula for \(BE(TQ)'\) may be present but is not used below. Here \(K=T(T-1)\), \(Q=K^2\), \(Jg(T)=\int_T^1g\). The first honest value \(L_b\) is nonzero from the first equation and causality: \(L_bQ'(a)=-Q(b)\), with \(b\ne0,1\). The conclusion is still a scoped architectural exclusion, not a nineteen-stage lower bound.

## A literal primitive profile detects the mirror through size seven

For an original normalized tree profile \(\mathbf F_t=(t!/|t|)\boldsymbol\Phi_t(A)\), let
\[
         \epsilon_t\coloneqq A\mathbf F_t-\mathbf c^{\odot |t|}/|t|
\]
be its primitive error vector. The dense-three decoder gives exact scalar stage profiles through size three at every base row and at the mirror. In particular \(\Delta(\mathbf F_t)=0\) through size four, where \(\Delta\) denotes mirror minus rough profile: a root of size at most four has children of sizes at most three, whose primitive values agree at the pair.

Choose the original size-four bush \(\tau\). The compensated source of its profile is \(E[K(1/2-T)]=-EQ'/4\), from the literal quadratic head calculation. Its primitive error is zero on every honest row and on the retained endpoint, by the displayed \(BEQ'\) identity and the already earned \(\Delta(\mathbf F_\tau)=0\). It is zero at the only scored old origin. At the rough row it is \(-Q(a)/4\ne0\), since the actual compensated error there is minus the integral of the source. Exact ordinary order five then forces the same primitive error at the mirror: the scalar ideal moment is already paid and the only signed primitive errors left are the two opposite output scores.

Now take any original \(t\) with \(|t|\le7\). The exact order conditions give
\[
                           \sum_i b_i\epsilon_{\tau,i}\epsilon_{t,i}=0.
\]
Write \(n=|t|\) and \(C=\operatorname{diag}(\mathbf c)\). Its four literal terms are
\[
 \mathbf b^{\mathsf T}\bigl((A\mathbf F_\tau)\odot(A\mathbf F_t)\bigr)
 -\frac1n\mathbf b^{\mathsf T}C^n A\mathbf F_\tau
 -\frac14\mathbf b^{\mathsf T}C^4 A\mathbf F_t
 +\frac1{4n}\mathbf b^{\mathsf T}\mathbf c^{\odot(n+4)} .
\]
They are the original root with children \(\tau,t\), the two corresponding single-child roots with leaf marks, and the scalar power. All four have total order \(4+n+1\le12\); after their displayed scaling each has the same exact scalar magnitude \(1/[4n(n+5)]\), with signs \(+,-,-,+\). In the displayed sum, the only terms are at the rough and mirror rows, where the first primitive errors are equal and nonzero and the scores opposite. Consequently their two \(\epsilon_t\) values agree. Since the scalar primitive values at the same clock agree automatically, literal mirror transport gives
\[
                  \nu z(\mathbf F_t)=0 \quad (|t|\le7).
\]
Thus \(\nu S_7=0\), and **\(\Delta(\mathbf F_t)=0\) through size eight** by assembling equal primitives of all immediate children. This argument uses actual rooted weights, and does not assume or infer positivity of any \(b_i\).

## The first-adjoint defect supplies its own four annihilators

Let
\[
                 M\coloneqq-\frac{2}{a^2}(D_1+a\nu).
\]
The literal first marked adjoint identity gives \(M z(\mathbf F_t)=\Delta(\mathbf F_t)\) through size ten, without a proportionality assumption. In particular \(M S_8=0\). It also kills the short polynomial sources \(E(KP_7)\) through size ten: these are made from trees with immediate children of sizes at most three, whose literal profiles agree between rough and mirror regardless of the total order of the tree. The short basis through size five is the one in the three-row proof, and each next short bush gives its new leading coefficient.

The construction of \(e_r\in S_5\), \(L,EJK\in S_6\), and \(BS_6\subset S_7\) uses the two displayed forward identities and corrections of degree at most three, with both endpoints zero, just as in the original three-row proof. The mirror terms in those extensions still vanish because the just-earned equality covers size eight. Thus \(M_r=0\) by \(e_r\in S_5\), and \(M_w=0\) by the literal terminal entry of \(D_1\) and the support of \(\nu\). Its honest cofactor has numerator degree at most two over \(KP'_{11}\) since it kills \(E(KP_7)\); the \(EJK\) identity removes a factor \(T\), giving numerator degree at most one over \((T-1)P'_{11}\).

For a root with a new reflected leaf mark, its \(\Delta\) is multiplied by \(a\), because that is the actual reflected clock at both paired sites. The decoder correction when commuting the reflected mark through \(z\) belongs to \(E(KP_1)\), already killed by \(M\). Applying the marked identity for \(M\) at the two profile sizes therefore gives
\[
                         (T-a)M\,S_9=0.
\]
Consequently \(M,(T-a)M,T(T-a)M,T^2(T-a)M\) all kill \(S_7\). If \(M\ne0\) these four rows are independent and span the numerator of \(M\) multiplied by \(P_3\), a rank-four constant or common-real-linear Jacobi space. Explicitly a dependence would give the numerator
\[
 q_M(T)\bigl[\alpha_0+(T-a)(\alpha_1+\alpha_2T+\alpha_3T^2)\bigr],
\]
where \(q_M\ne0\) has degree at most one. Its degree is at most four and the honest denominator is nonzero at all eleven distinct honest labels, so eleven zero evaluations make it the zero polynomial. Cancel \(q_M\), evaluate at \(a\) to get \(\alpha_0=0\), then cancel \(T-a\) to get the other coefficients zero. This still holds if the root of \(q_M\) is \(a\), if one or both roots occur as honest clocks, or if they are absent from the physical honest labels. No division by \(q_M(T_i)\) or \(T_i-a\) occurs in this independence argument. No late \(N\)-span calculation is needed in this branch. If \(M=0\), the only-first-adjoint obstruction already applies.

## The remaining hypotheses of the Jacobi contradiction are still actual

In the \(M\ne0\) branch the ordinary pure marked identity
\[
  D_j z(\mathbf F_t)+a^j\nu z(\mathbf F_t)
         +\frac{a^{j+1}}{j+1}\Delta(\mathbf F_t)=0
\]
now gives \(D_j S_6=0\) for every \(1\le j\le5\), because \(\nu S_7=0\) and \(\Delta\) vanishes through eight. Each total order is at most twelve. The same identity for \(e_r\in S_5\) through \(j=6\) gives the marked \(L\) moments; its unmarked version gives the zeroth moment, since both extra terms vanish on the defining size-five combination. The two signed square identities are again original size-five primitive squares with at most one leaf mark: the defining combination for \(e_r\) has primitive error precisely \(L\) on honest and retained stages, it vanishes at the old origin, and its rough and mirror primitive errors agree by \(\nu S_7=0\).

Thus the literal \(S_6\)-to-\(S_7\) transfer, the five independent pure moments, the two signed squares, scalar degree-eleven exactness, and the rank-four cofactor space used by the three-row obstruction have all been earned, with no canonical adjoint assumptions. Use that argument, with its separate resonance analysis when needed. Its confluent-Vandermonde three-row contradiction is unchanged. The only escape from this result is to change a physical or forward hypothesis, not merely to release an imposed adjoint relation.


## Coverage of the literal F5 hypotheses

| Hypothesis or branch | Where it is used and what is covered |
|---|---|
| Five-row classical RK4 derivative head and its actual evaluation row; only the origin has an old head output score | Literal degree-three decoder, exact size-three stage profiles, and endpoint-zero decoder corrections for the pure tree operations. No alternate head is claimed. |
| One early rough row and one physically late mirror, equal reflected clock \(a\ne0,1\), scores \(+1,-1\), mirror correction \(-\nu\) supported on honest coordinates | The honest and retained size-four primitive errors are zero, the nonzero rough error is equal at the paired sites, and the original mixed rooted conditions isolate \(\nu S_7\). No additional signed pair or more general mirror correction is assumed. |
| Eleven pairwise distinct honest clocks, none at \(0\) or \(1\), with nonzero honest scores, followed by a nonzero-score reflected-zero retained endpoint | Honest interpolation and the literal first-three chronology. Distinctness is among honest labels; a coincidence with the rough clock, a Jacobi root, or the cofactor root is addressed by the stated interpolation/resonance arguments. The weights can have either sign. |
| \(BEQ'=-EQ+Q(a)e_r\) and \(BEK=EJK+\kappa L-JK(a)e_r\), including the physical retained row | Supplies primitive size-four honesty, the actual rough source, and the \(L,EJK\) directions. \(BE(TQ)'\) and a canonical last-row fit are not used. |
| \(M=0\) | The separately proved only-first-adjoint dispatcher gives the same rank-four common-linear or degree-drop room. It does not assume \(D_0,D_2\), or a span for \(N\). |
| \(M\ne0\) | The four literal shifts supply that rank-four room even with coincident roots. No canonical pure adjoint hypothesis survives in the full conclusion. |
| Common-root endpoint cases, honest/Jacobi coincidences, or constant cofactor (degree drop) | Endpoint cases and degree drop are handled in the main three-row proof; coincident Jacobi comparisons use the separate exact weight-matching resonance proof. This adds no other physical layout. |

The proof does not constrain arbitrary explicit nineteen-stage tableaux, another forward head, a different signed-pair chronology, or a tableau without the two actual forward identities above.
