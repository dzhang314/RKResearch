# The second adjoint cannot be stationary on the noncanonical paired four/four chart

**Theorem.** Let a real, strictly explicit, width-19 tableau of ordinary order 12 satisfy the [protected neutral complementary four/four genuinely nonliteral paired hypotheses](../erk12-nineteen-protected-four-four-neutral-complementary-two-accessories-paired-nonliteral/README.md), with early raw pairs 4/5 and 6/7, and with no canonical \(w=P(q)\) peer among the four distinct values of the later \(Q\)-fibre. Then the actual second adjoint \(h\) satisfies \(hA\ne0\). This statement has **no restriction on the position of honest \(q\)**.

When honest \(q\) is in the final positive pair the [stationary exclusion](../erk12-nineteen-protected-four-four-neutral-complementary-paired-noncanonical-stationary-final-q/README.md) already applies. For honest \(q\) earlier, both final positive scores are \(P\)-scores. This determines two adjoint coordinates, and the first-score moments determine the remaining \(P\)-coordinate **and the whole \(q\)-loading**. Those constants force a single physical ordering. Two forward advances in that ordering predict the \(q\)-read of the second residual, in contradiction to its required value.

## 1. The first-score moments now determine the loading

Suppose \(hA=0\), with honest \(H\) at \(q\) before the final two positive interior scores. Denote the first honest score by \(a\); the other honest interiors are \(C\) and the final two \(D,E\), all \(P\)-scores. The two late raws are \(R\) at \(q\) and the exterior \(I\). Write \(s_j=1-c_j\), in particular \(u=s_C,\ t=s_H=s_R,\ d=s_D,\ e=s_E\), distinct nonzero fixed clocks apart from the indicated \(H,R\) pair. Write \(\beta_j=b_j\) at the honest scores and \(K_j=A_{j,a}\) for the genuine nonzero first-score taps. These and the noncanonical identities
\[
 M=h_HK_H+h_RA_{R,a},\qquad h_HK_H=\mu M,\qquad h_RA_{R,a}=\lambda M,\qquad \mu+\lambda=1
\tag{1}
\]
are the [first-score relations](../erk12-nineteen-protected-four-four-neutral-complementary-paired-noncanonical-stationary-final-q/README.md#1-actual-score-ordering-and-weighted-unit). In particular \(M,\lambda,\mu\ne0,\ R>a\), and all six late sites have nonzero \(h_j\).

The original stationarity argument fixing the final two stages does not use their \(Q/P\)-types: \(D=17,E=18\), with \(h_D=-\beta_Dd^2,\ h_E=-\beta_Ee^2\). For clarity, if a raw followed the penultimate honest score, the last such \(h\)-active raw would have just one possible later nonzero \(h\)-successor; \(hA=0\) kills its tap, contradicting \(bYA=\gamma\) at that raw. The same argument at 17 kills the inter-final tap, giving \(\gamma_D=\gamma_E=0\), where \(\gamma=(bY^2+h)/2=bYA\). Thus \(E_{\rm aff}(s)=s/3\) in \(bY^2A=bY^3/3+hE_{\rm aff}(Y)\), because these two affine values hold at 17 and 18. It follows that
\[
                      \gamma A=\gamma Y/3 .
\tag{2}
\]
Strictness forces the last nonzero \(\gamma\)-coordinate to have reflected clock zero. Both \(a\) and \(R\) have nonzero \(\gamma\)-coordinates at nonzero clocks. Only \(I\) can be the subsequent zero-clock site before 17. Hence \(s_I=0,\ I>R>a\); in particular \(a=12\).

The [three genuine moments at \(a\)](../erk12-nineteen-protected-four-four-neutral-complementary-paired-noncanonical-stationary-final-q/README.md#2-the-single-original-loading-and-the-two-site-decoder) say that the masses \(h_I A_{I,a},h_CK_C,M,h_DK_D,h_EK_E\) at \(0,u,t,d,e\) annihilate \(1,s,s^2\). Let \(L_j\) be the Lagrange cardinal at \(j\) on \(0,u,t\). Then
\[
 M=-\sum_{j=D,E}h_jK_jL_t(s_j),\qquad
 h_C=-\sum_{j=D,E}h_jK_jL_u(s_j)/K_C .
\tag{3}
\]
Both are fixed field constants. The replay checks \(\gamma_C=(\beta_Cu^2+h_C)/2\ne0\) in every fixed-clock orientation. Thus \(C<I\).

## 2. Why only \(R,C,H,I\) can occur at 13–16

Use the normalized coordinates \(\sigma_j=h_j\) except at \(H\), where set \(\sigma_H=M/K_H\). Write \(\widetilde A_{ij}=\sigma_i A_{ij}/\sigma_j,\ \widetilde b_j=b_j/\sigma_j,\ \widetilde\gamma_j=\gamma_j/\sigma_j\). This makes the honest \(q\)-model fixed: \(\widetilde h_H=\mu,\ \widetilde b_H=\beta_H/\sigma_H,\ \widetilde\gamma_H=(\widetilde b_Ht^2+\mu)/2\). At \(R,I\), \(\widetilde\gamma=1/2\).

Use the genuine \(Z_6\in E_6,\ Z_7\in E_7\) from the [ordinary selector/model argument](../erk12-nineteen-protected-four-four-neutral-complementary-paired-stationary-adjacent/README.md#2-two-actual-paid-selectors-and-their-scalar-models). In our normalization their \(R,H\) values are respectively \(\lambda,1\); their compensating values are minus the cardinals for evaluation at \(t\) on \(0,u,d,e\) for \(Z_6\), and \(0,d,e\) for \(Z_7\) (so \(Z_7\) is zero at \(C\)). All other values vanish. These are the usual noncanonical selectors: changing the scale at \(H\) from \(h_H\) to \(M/K_H=h_H/\mu\) changes its normalized entry from \(\mu\) to 1, not its original value. Their scalar models \(P_6,P_7\) interpolate the unnormalized values at the seven honest nodes. All those values are fixed; the moving \(\lambda\) is a raw value.

Let \(J\) denote integration from zero and \(G=JF\), where \(F\) is the monic product of the six honest clock factors other than the terminal 1. The genuine \(Z_6\)-advance on an honest \(\xi\) is therefore the field constant
\[
       f_\xi=JP_6(\xi)-G(\xi)JP_6(a)/G(a).
\tag{4}
\]
Here the pure correction is a multiple of \(G\) and the advance at \(a\) is zero by original chronology. The fixed-field replay gives \(f_c\ne0,\ f_q\ne0\) for \(c=c_C,\ q=c_H\). Since \(I\) follows \(R,C\), the first of \(R,C,H,I\) must be \(R\): if it were \(C\) or \(H\), its advance would vanish by strictness. Thus \(R=13\).

The actual normalized readings of \(r_2=\gamma YA-\gamma Y^2/4\in K+hP_2\) vanish at \(I,D,E\): \(I\) is the last nonzero \(\gamma\)-coordinate with \(s_I=0\); both later coordinates \(D,E\) have zero \(\gamma\). The three distinct clocks \(0,d,e\) are outside the support of \(K\) and \(h\)-active, so the quadratic is identically zero. Hence \(r_{2,C}=0\). But \(\widetilde\gamma_Cu^2/4\ne0\). After \(C\), the only possible nonzero contribution to \((\gamma YA)_C\) is from \(H\): \(R\) already came first, \(I\) has clock zero, and \(\gamma_D,\gamma_E\) vanish. Consequently \(C<H\), \(\gamma_H\ne0\), and \(H<I\) because \(I\) is the last \(\gamma\)-support. The only remaining original order is
\[
                         R=13,\quad C=14,\quad H=15,\quad I=16 .
\tag{5}
\]

## 3. Two forward advances fix the two \(q\)-readings

Use \(Z_{6,C}\) for its nonzero normalized cardinal value at \(C\). The input at the only relevant predecessor of \(C\) is \(\lambda\) at \(R\), for either selector. Thus \(\lambda\widetilde A_{C,R}=h_C f_c\), and the **observed unnormalized advance** at \(C\) for \(Z_7\) is also \(f_c\). The genuine grade-seven-selector advance differs from \(JP_7\) by \(G\) times an affine polynomial. Calibrate at \(a,C\), using the actual value \(f_c\); this gives at \(H\) the fixed unnormalized value
\[
 g_q=JP_7(q)-G(q)\left[
 \frac{JP_7(a)}{G(a)}\frac{q-c}{a-c}
 +\frac{JP_7(c)-f_c}{G(c)}\frac{q-a}{c-a}\right].
\tag{6}
\]
Since \(Z_7\) is zero at \(C\), while the \(Z_6\) input there is nonzero, the two genuine advances at \(H\) now give
\[
 \lambda\widetilde A_{H,R}=\sigma_H g_q,\qquad
 \widetilde A_{H,C}=\frac{\sigma_H(f_q-g_q)}{Z_{6,C}} .
\tag{7}
\]
These and \(\lambda\widetilde A_{C,R}\) are fixed, without dividing by a raw tap. The earned \(r_{2,C}=0\) is exactly
\[
            \widetilde\gamma_H\,t\,\widetilde A_{H,C}
                      =\widetilde\gamma_Cu^2/4 .
\tag{8}
\]
Its right side is nonzero, so (8) fixes \(\widetilde\gamma_H\), thence \(\mu=2\widetilde\gamma_H-\widetilde b_Ht^2,\ \lambda=1-\mu\).

As \(r_2\in K\), its other two normalized readings must satisfy \(\widetilde r_{2,H}+\lambda\widetilde r_{2,R}=0\). Indeed the normalized \(K\)-entry ratio in the original \(h\)-gauge is \(k_R/h_R:k_H/h_H=-\mu/\lambda:1\), and the change to \(\sigma_H\) multiplies the latter entry by \(\mu\). With the original taps (5)–(7), this required zero is the explicit field constant
\[
 -\widetilde\gamma_H t^2/4
 +\widetilde\gamma_C u\,(\lambda\widetilde A_{C,R})
 +\widetilde\gamma_H t\,(\lambda\widetilde A_{H,R})
 -\lambda t^2/8.
\tag{9}
\]
It is **nonzero in all fifteen orientations** in the degree-eight Lobatto splitting field. The replay uses exact integrations of the fixed cardinal polynomials, (3), (4), (6)–(9), and checks every nonzero divisor. No resultant, finite-field specialization, inequality at an approximate root, or comparison-tableau identity is used.

Run Python 3 with python-flint 0.9.0:

    sha256sum -c SHA256SUMS
    set -o pipefail
    python -B replay.py | diff -u replay.expected.txt -

This completes the stationary branch only on the stated genuine paired noncanonical chart, not all width-19 ERK12 tableaux.
