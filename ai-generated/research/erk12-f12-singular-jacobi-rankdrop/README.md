# A fully live cubic-adjoint nineteen-stage ERK of exact order ten

This is a **strictly explicit, real algebraic, 19-stage method of exact ordinary order ten**, with 19 distinct physical rows, thirteen distinct evaluated scalar labels carrying individually nonzero output weights, and a first adjoint live at all six off-old nonterminal raw sites. The old decoder has two independent actual lower primitive contrasts. An actual fourth high moment is nonzero while the two fourth lower moments and fourth bush moment vanish. This is not an improved unrestricted ERK10 or ERK12 bound. Three other exact old banks are checked, not claimed to be full tableaux.

## 1. Exact old rank release and literal chronology

Let \(T=1-X\), \(I(P)=\int_0^1P(X)\,dX\), \(JP(c)=\int_0^cP(X)\,dX\), and let \(J_5\) be the monic orthogonal polynomial of degree five for the positive weight \(XT\). Let \(h\) be one of its four noncentral simple real roots, put \(y=1-h\), \(P_2=(X-h)(X-y)\), \(Q_3=J_5/P_2\). The old chronology is
\[
 0,\rho,u,x,y,h
\]
on physical zero-based rows \(0,7,8,9,10,11\). Set \(K_5=XR_4=X(X-\rho)(X-u)(X-x)(X-y)\), \(K_6=(X-h)K_5\). For the two scalar bush moments and the high primitive to lie in the first three marked kernels, choose the affine quartic specified by [symbolic.py](symbolic.py). This is the singular \(P_2(h)=0\) branch of the separate [regular-\(h\) calculation](../erk12-f12-cubic-adjoint-regular-h-cap/). The exact equations are
\[
 I(TQ_3 X^jK_6)=0\ (j=0,1),\qquad
 P_2\mid JK_5-K_6/6.
\]
All eligible primitive corrections are in the three-space \(XP_2\mathbb R[X]_{\le2}\), by \(XT\) Jacobi orthogonality.

On the normalized scale \(Y=X/\rho\), write \(s=u/\rho\). For \(L\) in this three-space there is a unique degree-at-most-five derivative source \(P(Y)\) vanishing at \(0,1,s\), specified by
\(\rho JP(c/\rho)=L(c)\) at the three actual early clocks \(c=\rho,u,x\). Injectivity follows because a difference of primitives would have multiplicity seven for degree at most six. In this branch \(h,y\) are not any of the three early clocks, so evaluation of the three-dimensional \(L\)-space on them is invertible. Thus the source map is an isomorphism onto \(Y(Y-1)(Y-s)\mathbb R[Y]_{\le2}\). The actual lower source plane is the kernel of the nonzero original opening functional
\[
 \Lambda_\theta(P)=P(f)-\omega P(b),\qquad
 f=\frac{12\theta^2-45\theta+40}{15(\theta-2)^2},\quad b=2/\theta,\quad
 \omega=(\theta f)^3(3(\theta f)^2-15\theta f+20)/16 .
\]

The literal shared \(y\) row requires \(\rho JP(y/\rho)=L(y)+\kappa P(x/\rho)=\kappa P(x/\rho)\) on that plane, since \(L(y)=0\). Write \(H_y,F_x,F_y\) for the primitive functional on the left and the two evaluations on the whole three-dimensional source space. The high condition already gives \(JK_5(y)=0\). Thus \(H_y\) kills the common kernel of \(F_x,F_y\), which is the physical rescaling of the line spanned by \(K_5\). Hence \(H_y\in\operatorname{span}(F_x,F_y)\). On a genuine rank-two donor plane the restrictions of \(F_x,F_y\) are independent, so the shared row forces \(H_y\) to be proportional to \(F_x\) on the **whole** source space, not merely a vanishing shared three-row determinant. Equivalently \(I_{[0,y]}(X R_4/(X-y))=0\), in addition to \(JK_5(y)=0\): together the two tests kill the full kernel of \(F_x\). In the original affine parameterization \(R_4=R_0+tR_1\), the additional equation has a slope coprime to the minimal quartic of \(h\) and forces
\[
 t=-\frac{2772h^3-4356h^2-4189h+9149}{3963}.
\]
The exact symbolic replay checks both integrals and the resulting monic cubic \(S_3=R_4/(X-y)\). This reduction applies to the literal \(y\)-last chronology and does not cover placing \(1-h\) earlier or a double pull in a different chart.

Choose a value of \(\theta\) such that the actual lower plane includes
\[
 L_*=K_6-XJ_5=XP_2(S_3-Q_3).
\]
Its three actual primitive targets in the source map are \(-cJ_5(c)\), and the scalar equation is precisely \(\Lambda_\theta(P_*)=0\) for those targets. For each of the four choices of \(h\), [bound.py](bound.py) brackets the three distinct real roots of \(S_3\) on disjoint rational intervals, assigns their actual chronology, and isolates a root of the original rational function of \(\theta\) by opposite endpoint signs. All denominator and derivative guards in those boxes use outward arithmetic. Because the coefficients are already real algebraic, each isolated \(\theta\) is real algebraic. The main witness uses \(h\simeq.734424397\), \(y\simeq.265575603\), \((\rho,u,x)\simeq(.220838540,.089229554,.640869492)\), and \(\theta\simeq.794650137\). No floating center substitutes for any equality.

For [front.py](front.py), the initial 8-row and degree-four decoder rational functions are tied to the hash of [opening.json](../erk11-fourteen-joint-positive-shifts/opening.json), with the [symbolic opening proof](../erk11-fourteen-joint-positive-shifts/head.py) valid at the separately guarded \(\theta\). Rescale to \(\rho\). At a size-six original input, the decoder error vanishes at the origin and old horizon and satisfies \(\Lambda_\theta\). The actual ninth row integrates at \(s\). Its normalized degree-five cardinal is the derivative of \(Y^2(Y-1)^2(Y-s)(Y-a_0)\), where \(a_0\) is chosen by the original blind equation and the value at \(s\) is normalized to one. The two guarded pivots are checked. Adding that cardinal times the actual ninth evaluation residual takes the remaining true size-six decoder error into the derivative source space above. The next two stages are the \(x\) integration and then the \(y\) integration plus a single actual \(x\)-contrast tap, determined by \(H_y=\kappa F_x\). Scale back to \(X\). The inverse of the live \(x,y\) donor matrix gives two actual unit cardinals \(P_x,P_y\) and their two literal lower primitive corrections \(L_x,L_y\). Through size five the corrections vanish, so the new evaluated rows themselves are nominal through size six, and these two exact cardinals decode all size-six data. The twelfth row integrates that decoder at \(h\); its new cardinal is \(K_5/K_5(h)\) and its primitive correction is
\[
 L_h=(JK_5-K_6/6)/K_5(h).
\]
Here \(L_x(h)=L_y(h)=0\). The independent high guard is that the original \(\Lambda_\theta\) of the source assigned the first three primitive values of \(L_h\) is nonzero. Thus \(L_x,L_y,L_h\) form a basis of the three-space. The physical audit checks the actual unit evaluation rows and primitive correction identity row-by-row; both independent original recursions check all 37 through-six inputs at all four old fibres and give a strictly nonzero size-six source minor at each.

## 2. Six off-old raw clocks, active adjoint and exact lower payments

Put \(E=TQ_3\), \(\epsilon=I(E X^2K_6)=I(XTJ_5^2)>0\), where the last identity follows as \(X^2S_3\) is monic of degree five. The thirteen scalar weights, at the six old and seven raw clocks, are the true cardinal weights for
\[
 {\cal Q}(P)=I(P)+\epsilon[X^{12}]P\qquad(\deg P\le12).
\]
The six other old coordinates carry zero ordinary output weight. On the chosen old bank, take \(D_2\) monic of degree two such that \(I(TD_2 L_x)=I(TD_2 L_y)=0\), with the original two-by-two solve checked nonzero. Then \(I(TD_2K_6)=0\) from \(L_*\) and Jacobi orthogonality, while \(I(TD_2L_h)\ne0\) is independently enclosed. Let \(C_3\) be monic with roots \(0.14,0.57,1.25\), and define
\[
 R_6=Q_3 C_3+10^{-5}D_2.
\]
The actual raw roots are six simple real roots of \(R_6\), successively near \(.0849,.14,.5,.57,.9151,1.25\), followed by the literal seventh raw clock \(1\). The intervals are disjoint from the old labels. All thirteen assigned cardinal masses, all six \(E(c_i)\), and all actual chronological solve divisors are separated from zero.

For the seven raw cardinals \(\kappa_i(X)\) and raw *ordinary* weights \(\lambda_i\), the true actuator is \(V_i(L)=I(\kappa_i L)/\lambda_i\). With \(T_i=1-c_i\), the last off-unit raw index \(d=5\), and \(\chi=-T_d^2/(2E(c_d))\), require the actual first paid row \(\eta_i=\chi\lambda_i E(c_i)\) on the raw bank. It has precisely six live entries and vanishes at the terminal. The first three marked reads \(\eta C^jV(L)\), \(0\le j\le2\), are zero for \(L=L_x,L_y,L_h\) by the full Jacobi three-space and raw cardinal interpolation. Similarly \(\eta C^j K_6=0\) for \(j=0,1,2\) by the ordinary degree-eleven rule and the chosen \(\epsilon\).

For the fourth raw mark, reducing \(X^3E\) against the seven raw nodes gives \(T(X^3 Q_3-R_6)\). Since \(X^3-C_3\) has degree at most two, this shows
\(\eta C^3V(L)=-10^{-5}\chi I(TD_2 L)\).
It vanishes on the two actual low columns, but not on the high one. Likewise reduce the degree-thirteen bush expression \(EX^3K_6\) against the thirteen nodes; its remainder is \(TK_6(X^3Q_3-R_6)\). The \(D_2\) term vanishes by \(I(TD_2K_6)=0\); the other terms use exactly the already paid \(j=0,1,2\) scalar reads. Thus the fourth original bush mark also vanishes. The nonzero high mark is approximately \(7.9931605172\cdot10^{-10}\). It is not itself an order-twelve failure: the high actuator first appears on size-eight raw profiles.

To make \(\eta\) actual, use the strict raw block \(N\) and the original covariance rows
\[
 d_j=\lambda T^jN-\lambda T^{j+1}/(j+1).
\]
Here powers mean diagonal actions. Normalize \(M_{ki}=\lambda_k N_{ki}/\lambda_i\), and \(e_i=\eta_i/\lambda_i\). The last raw row completes \(d_0=0\) by column sums. Choose \(d_1=\eta\) by the \(T\)-row solve, including its mandatory value at \(d\), and \(d_2=\eta R_1(C)\) with the affine \(R_1\) fixed by the last two off-unit columns. Those columns have respectively zero and one off-unit receiver; the earlier columns solve the original \(T,T^2\) equations as implemented. In the first two off-unit columns, add the genuine third receiver to fix the action of \(\eta N\) on the two independent profiles \(K_6|_{\rm raw}\), \(V(L_x)\). Both exact column and action pivots are nonzero. The raw row on the twelve old columns is then the old integrated decoder minus the earlier raw baseline reads plus \(\sum_\ell (V_i(L_\ell)-L_\ell(c_i))q_\ell\), where \(q_\ell\) are the actual old contrasts. This is the literal tableau verified by [raw.py](raw.py), not a projected moment formulation.

## 3. Exact all-tree equality through ten and strict failure at eleven

Write \(p_t\) for the degree-at-most-five polynomial produced by the full old decoder on the true stage vector of \(t\), and \(f_t\) for the true raw vector minus \(p_t(c)\). The old decoder evaluates every original old paid coordinate at every grade by construction. Through size six all these and raw profiles are nominal: for a child of size at most five, exact old decoding and zero contrasts make the strict raw row integrate its nominal polynomial. In size seven, every safe root (all children at most five) has its discrepancy in the line \(K_6|_{\rm raw}\). The other possibility is unary on a size-six input. Reducing its degree-six primitive by \(K_6\) gives its true discrepancy in the span of \(K_6|_{\rm raw}, V(L_x), V(L_y)\); the \(h\)-contrast is zero on size six. On the six nonterminal raw entries this span has dimension two: the four nonzero weighted Vandermonde marks annihilate it, and the verified \(K_6,V(L_x)\) minor is live. Consequently \(d_2 f_t=0\) and \(\eta N f_t=0\) for all size-seven inputs, and their first three additional \(\eta C^j\) marks vanish.

For size eight, a safe root has discrepancy in \(K_6\mathbb R[X]_{\le1}\). A size-six child accompanied by one leaf gives \(C\) times a size-seven discrepancy plus such a bush term. A unary on size seven gives
\[
 f_{[t]}=Nf_t+V\!\left(\sum_\ell q_\ell(\Phi_t)L_\ell\right)
             +(\text{a scalar})K_6|_{\rm raw}.
\]
This follows by the original old and raw row identities and reduction of the old primitive on the six old clocks. Thus \(\eta f_t=0\) on every size-eight tree.

For completeness the covariance telescope pays **all** rooted shapes. For any true child vector \(v\), with old model \(P\) and raw discrepancy \(f\), write the original two terms \(b^T T^j A v\) and \(b^T T^{j+1}v/(j+1)\) using the literal old/late formulas. The scalar parts cancel by Fubini
\(I(T^j JP)=I(T^{j+1}P)/(j+1)\); the continuous primitive corrections cancel by the full raw cardinal integration of \(T^j\). This leaves exactly \(d_j f\), provided the scalar degrees are paid. For a root through total size ten, including arbitrary extra root leaves, there is at most one child of size at least six. All other child contributions are nominal clock powers. If the large child has size \(n\), expand the clock powers in \(T\), with \(j\le9-n\). The continuous degrees are at most \(j+6\le9\); nothing uses a degree-twelve ordinary moment. The needed rows are \(d_0=0\), \(d_1 f=0\) through eight, \(d_2 f=0\) through seven, and \(d_3 f=0\) through six. These were established above. This transfers the true rooted test to the smaller base tree with extra leaf marks, and induction on the base tree size (allowing every mark with total size at most ten) proves the exact full order. The no-large-child branch is directly nominal and uses the scalar quadrature.

Independently [trees.py](trees.py) checks **1,205** literal conditions through ten by leaf grafting with a scalar stage recursion and by multiset partitions with a vector recursion. It visits all **1,842** size-eleven trees, finding 758 separated nonzero residuals, first the 11-chain \(\texttt{[[[[[[[[[[[]]]]]]]]]]]}\) with true elementary-weight defect \(+2.305023328859136242811\cdot10^{-5}\). Interval comparisons are independent audits and give the strict failure, not a substitute for the exact equality argument.

## Replay

From this folder with Python 3, SymPy and python-flint. For an out-of-tree copy point RK_RESEARCH_DIR to the canonical repository's ai-generated/research. No optimizer, floating-point center, Lean native build, or unsealed source is needed.

    set -o pipefail
    sha256sum -c MANIFEST.sha256
    python3 -B symbolic.py | cmp - symbolic.log
    python3 -B front_check.py | cmp - front.log
    python3 -B raw.py | cmp - raw.log
    python3 -B trees.py | cmp - trees.log
