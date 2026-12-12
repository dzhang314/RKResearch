# The honest shared affine root forces an exceptional first reverse read

**Scope.** Retain the real strict nineteen-stage aligned full-spread two-escape chart with \(bA=b(I-C)\), \((f_5,f_6)=(5,7)\), \(F_6=F_5+CF_5\), \(\dim(W+WC)=7\) for \(W=L_5=\operatorname{Ann}E_6\), and multiclock second adjoint \(h\). In the [fixed-cubic case](../erk12-nineteen-aligned-five-seven-two-escape-core-fixed-cubic/README.md) take \(\lambda=\mu=0,\ Bv=hP_1(c)\ne0\), and assume the actual affine multiplier \(P_1\) is genuinely affine with its root \(a_0\) shared by the fixed cubic \(G_3\). Require that every \(h\)-active physical position at \(a_0\), if any, is honest: its \(d,v,w\) reads are all zero. This hypothesis is automatic if either \(N_1(a_0)\ne0\) or \(Q_1(a_0)\ne0\), by the true terminal marker and square and the fact that \(a_0\ne1\). This does not treat a nonhonest exceptional read when both of these multipliers vanish at \(a_0\), an unshared affine multiplier, a constant multiplier, or the nonzero complementary coefficients.

**Origin exclusion.** Under these hypotheses \(a_0=0\) is impossible. More generally there must be a unique exceptional honest active site, it must occur in one of the first two retained reverse positions, and \(a_0\) is interior.

**Interior reduction.** There are exactly eleven active positions, all with distinct numerical clocks, four honest silent fixed positions, and four nonorigin quiet raw positions. All three roots of \(G_3\) are interior. Write the first four retained reverse clocks as \(t,u,p,\text{quiet }p\). The two genuine orientations \(t=1-a_0\) and \(u=1-a_0\) now give finite exact inlet data. A second quiet match cannot occur immediately after the first new active position. Instead the first six retained positions are
\[
                  t,u,p,\text{quiet }p,a,b ,
\]
where \(a,b\) are distinct regular active clocks and exhaust an explicit residual quadratic. The next retained row's predecessor taps are uniquely determined from its clock and status by the true weighted lower relations. This is a reduction, not an exclusion of the interior chart. The unrestricted real ERK12 interval remains **19–20**. Original-coordinate exact proof, not native Lean.

## 1. Honest exception, and the first matched reverse inlet

Use reflected numerical clocks \(Y=1-c\) and \(\beta=bY=bA\). In the original clock variable put \(\widetilde G=G_3/P_1\), the actual quadratic; in reflected variable write \(\widetilde G(1-X)=P(X)/L\) with \(P(X)=X^2-SX+R\) monic and \(L\ne0\). Its two roots are distinct members of \(Z(D_5)\cup\{1\}\), nonzero, and different from the reflected shared clock \(e=1-a_0\). The fixed-cubic theorem says \(a_0\ne1\), so \(e\ne0\). On each regular active stage (\(Y_i\ne e\)) the true ratio is
\[
                              \beta_i/h_i=L Y_i/P(Y_i).
\]
On such a stage \(P(Y_i)\ne0\) by the true equation \(b_iG_3(c_i)=h_iP_1(c_i)\). Also \(b_i\ne0\), \(d_i=0\), \(v_i=G_3(c_i)\), \(w_i=G_3(c_i)S_3(c_i)/P_1(c_i)\). Two active peers there would have identical \(1,d,v,w\) reads. The actual local \(E_6\) rank is full because the multiclock invariant row space is zero. Thus regular active clocks are singleton. At the exceptional clock an honest active has the same features as any honest quiet peer, so it is also singleton among all honest reads at that clock. In particular, if \(a_0=0\), the only candidate exceptional active is literal physical1, already honest.

Quiet scored rows are honest fixed living rows distinct on each clock. Here “retained” means original physical positions where \(\beta_i\) or \(h_i\) is nonzero, in reverse order. Since all active clocks are distinct, we use only principal restriction of the true lower comparison; no copy fold or newly manufactured position is needed. The [paid matched-inlet calculation](../erk12-nineteen-aligned-five-seven-two-escape-living-quadratic-rank-four-complete/README.md) gives actual first four retained locations \(t,u,p,\text{quiet }p\), with \(t,p,p-2u\ne0\), and three pairwise distinct active clocks \(t,u,p\). The ratios there, without any model assumption about the exceptional read, are
\[
 R_t=-1/t,\qquad R_u=(2t-p)/[t(p-2u)],\qquad
 R_p=[3p^2-4p(u+t)+6ut]/[tp(p-2u)] .
\]
The actual quiet \(p\) is a fixed interior root of \(D_5\) in reflected units. It is nonzero since \(\beta=0\) at reflected zero; it cannot be reflected 1 because the honest physical origin is the last reverse position and there are at least eleven distinct active labels (the genuine ten scalar zero moments of \(h\)). The active \(p\) cannot be exceptional: it would then be honest on the same fibre as the quiet honest \(p\), contradicting full local rank. Therefore \(p\) is regular and \(P(p)\ne0\).

## 2. The first three matched ratios already require the exception

If \(t,u\) are both regular then \(L=-P(t)/t^2\). Use the two other paid ratios at \(u,p\) and clear only actual denominators. The resulting polynomial equations, after dividing by \(t-u\) and \(p-t\), are the two affine-in-\(u\) equations
\[
\begin{split}
 F_0&=pR-2Rt+u(-pt-2R+2St)=0,\\
 F_1&=2u(2p^2t+pR-3pSt+3Rt)-p(3p^2t+pR-4pSt+4Rt)=0.
\end{split}
\]
Their exact resultant in \(u\) is
\[
                   t(3p^2-4pS+6R)\big[(p^2-2pS+2R)t+pR\big].
\]
The middle factor is nonzero on the entire fixed-label fixture: the two denominator roots are distinct from \(p\) and in \(Z(D_5)\cup\{1\}\). A simple split place modulo 787 gives product 42 over all 50 fixtures. The actual nonzero \(t,p,R\) therefore force \(D=p^2-2pS+2R\ne0\) and \(t=-pR/D\). But direct substitution into \(F_1\) now gives
\[
                         D F_1=2pR(p-u)P(p)\ne0.
\]
This contradiction uses only the first matched inlet, unlike the older second-match proof. It applies even if \(u=0\). An actual exceptional stage is therefore necessary at \(t\) or \(u\). This is impossible when \(e=1\): its only honest site is literal1, which is last in the retained reverse order. This proves the origin exclusion independently of the interior reconstruction.

At an interior exceptional active, honesty and \(Bw=hS_3(c)\) force \(S_3(a_0)=0\). Hence \(S_3=P_1 T_2\) for a polynomial \(T_2\) of degree at most two. The true ordinary image of \(F_6\) is now \(BF_6=hP_1P_3^{\rm space}\), rank four (there are at least ten distinct regular active clocks). Its kernel dimension is three. For the original nonorigin ordinary-zero plane, the restriction rank of \(W=hP_3^{\rm space}+\mathbb R\sigma\) is exactly \(1+\epsilon\), where \(\epsilon\) counts whether the unique exceptional active is ordinary-zero. Here \(\sigma\) has a nonzero quiet raw read: otherwise the known literal2 and one nonhonest quiet member of the literal 4/5 repeat would be invariant pure axes, contradicting \(U=\mathbb R d\). The \(hP_3^{\rm space}\) part on that raw plane is zero except at the optional exceptional site. The anchored raw Gram argument from the fixed-cubic proof identifies its \(E_6\) intersection with pure \(F_6\). If there are \(r_q\) quiet raw nonorigin positions, then
\[
                     3=r_q+\epsilon-(1+\epsilon)=r_q-1 .
\]
Thus \(r_q=4\). Four fixed nonroot honest silent rows are required by the fixed-cubic residue comparison, and hence the physical budget gives \(H+4+4\le19\); this forces exactly \(H=11\) active positions and no residual slots. Literal1 cannot be active: at its clock \(v_1=0\) and \(P_1(0)\ne0\) since \(a_0\) is interior. It is not in the nonorigin raw count, so saturation forces it to be the required honest silent nonroot at zero, with its fixed weight. Hence \(G_3(0)\ne0\); together with the earlier exclusion of a root at 1 this makes all three roots interior. The fixed arithmetic below still tests the larger allowed set with a possible reflected denominator root 1. A useful exact paid row in this case is \(\beta P(Y)-Lh Y\); it is supported on the quiet fixed scores and on the exceptional site. At the latter its read is \(eP(e)\omega_{a_0}\), since the exact fixed-rule Cauchy identity \(\widetilde G\,\mathcal B=\mathcal H\) gives \(b_i-\omega_{a_0}=Lh_i/P(e)\). Here \(\omega_{a_0}\) is the fixed Lobatto weight and \(\mathcal B,\mathcal H\) are as in the fixed-cubic proof.

## 3. Reconstruct the interior inlet and rule out a second early quiet row

If \(t=e\), eliminate \(L\) between the two regular ratios at \(u,p\). The exact resultant-free factorization is
\[
 (u-p)\big([P(p)(-4p+6t)-p^2(2t-p)]\,u+pR(2t-p)\big)=0 .
\]
As \(u\ne p\), this fixes \(u\) by an affine equation with nonzero constant; \(2t-p\ne0\) on the complete fixture below. Then \(L=P(p)[3p^2-4p(u+t)+6ut]/[tp^2(p-2u)]\). If \(u=e\), \(t\) is regular and \(F_1=0\) fixes \(t\) by an affine equation with constant \((2u-p)pR\ne0\). This gives \(L=-P(t)/t^2\). The two solved linear coefficients cannot vanish on a surviving actual inlet; the arithmetic also explicitly verifies their nonzero values on the fixture.

Use the same genuine grade-three weighted comparison row
\[
 V=(Y-p)[\beta(Y-p/2)+h(1-p/(2t))],\qquad
 VA=(Y-p)[\beta Y(Y-p)/4+hQ(Y)] ,
\]
where \(4t(p-2u)Q(X)=tpu+[(t-p)(p-2u)-pu]X\). Both vanish on the first four retained positions. The next retained position cannot be quiet away from \(p\), because its zero advance would contradict the displayed formula; there is no duplicate quiet \(p\). Thus it is a new active clock \(a\), necessarily regular since the exception is already used. Its \(VA\) read must vanish. At a regular active away from \(p\) this is equivalent to
\[
                    \mathcal R_3(X)=L X^2(X-p)+4P(X)Q(X)=0.
\]
The polynomial is nonzero, since otherwise the two distinct nonzero denominator roots, both different from \(p\), would divide \(LX^2(X-p)\). At the new root \(a\ne0\): \(Q(0)=0\) would force \(u=0\), impossible for a new clock. The exact \(V/h\) value is \(p^2(a-t)(a-u)/[2at(p-2u)]\ne0\).

Write \(\mathcal D=AY-YA-A^2\) in the retained actual comparison. At the matched quiet coordinate \(j\) with clock \(p\), the paid calculation gives \(\mathcal D e_j=0\). The true fourth primitive defect has a nonzero read at \(j\), since its advance term is zero by strictness with only three successors and its nonzero model term is \(\beta_jp^4/120\). Thus \(\sigma_j\ne0\). The genuine \(V\mathcal D\in W\) has no \(\sigma\) term by its zero read at \(j\), and its \(hP_3\) term vanishes at \(t,u,p,a\) by strictness. Consequently \(V\mathcal D=0\). At the sixth retained location, strictness now gives \((Y_i-a)(VA)_i=0\), since the only earlier nonzero \(V\) read is at \(a\) and earlier \(VA\) reads are zero. If it is quiet, its clock must be \(a\); this clock would be a different fixed interior root of \(D_5\), different from \(e\) and the denominator roots.

The replay checks exactly this impossibility: at the simple split place 787 the five roots are \(21,253,394,535,767\). There are 180 fixtures of two unordered denominator roots from \(Z(D_5)\cup\{1\}\) and ordered distinct other interior roots \(e,p,a\). Both reconstructed inlet orientations are tested. Products of the indicated nonzero denominator and distinctness guards are \(414,148\bmod787\); the products of \(\mathcal R_3(a)\) are \(349,783\bmod787\). Inversions use only explicit unit residues. Because the fixed polynomial has five distinct simple roots and leading coefficient a unit at that place, every possible characteristic-zero labelled assignment reduces to one of the tested assignments after extending the splitting-field place, and hence no such quiet score can occur. Here the characteristic-zero \(t,u,L\) are already reconstructed rational functions of the fixed tuple; arbitrary tableau clocks were not reduced.

Thus the sixth site is another regular active \(b\ne a,t,u,p\), with \(VA\) zero there too. The polynomial \(\mathcal R_3\) has the one regular initial root among \(t,u\), plus \(a,b\). This proves it is exactly cubic on a surviving chart and its remaining quadratic gives both \(a,b\), in either order.

## 4. Recover all six taps to the next retained position

This last structural reduction uses the same actual commutator but does not assume the seventh retained position is active. For any true row \(r\) in \(\beta P_2^{\rm space}+hP_1^{\rm space}\), the pure \(r\mathcal D\) belongs to \(W\) and has zero read at \(j\), as \(\mathcal D e_j=0\). Therefore it equals \(h\) times a cubic and can be calibrated on the four distinct active reads at \(t,u,p,a\). All operations here restrict exactly: genuine intermediates through grade four are supported on retained positions; the next original advance of an already supported intermediate also restricts correctly. This makes no full-order claim about a shortened tableau.

The five original lower rows \(\beta,\beta Y,\beta Y^2,h,hY\) determine five linear equations for taps at a new retained clock, with right sides given by their genuine model primitives and the lower \(h\)-polynomials. These polynomials through grade four can be calibrated at the first three active reads. Indeed the true \(h\)-advance is \(h\,m(Y-t)\), \(m=p/[2(p-2u)]\); the original normalized first three taps are determined by that row and the \(\beta\)-advance. At the first three active labels, calibrate affine or quadratic errors by distinctness, then use the same exact lower equations on subsequent normalized rows. The quiet \(p\) row has a unique three-tap recovery from \(\beta,h,hY\): its two latter moments vanish, but its \(\beta\)-moment is nonzero, forcing the required independent three-node rows. The next row \(a\) has a unique four-tap recovery from \(\beta,\beta Y,h,hY\). To see their independence on the first four: \((Y-p)\beta\) cancels at the quiet \(p\); a linear \(h\)-multiplier agreeing with it at active p would have to have equal slopes at t,u, namely their two distinct \(\beta/h\) ratios. Adding \(\beta Y^2\) gives independence on the first five since \(V\) vanishes on the first four and is nonzero at \(a\). So the known first six comparison rows themselves can be recovered exactly from the inlet data.

A sixth equation for the next retained position comes from the row \(\widehat r=rY+rA\) for \(r=\beta Y^2\):
\[
                            \widehat r A=(rA)Y-r\mathcal D .
\]
Its right side is known once the next clock and its quiet/regular status are supplied. The true normalized coefficient of \(hY^2\) in \(rA-\beta Y^3/4\) is
\[
        A_2=-\frac{3p^2-5pt-5pu+10tu}{4t(p-2u)}.
\]
This follows by exact quadratic interpolation from its reads at \(t,u,p\); the replay verifies it directly from the true first-three taps. Modulo the five lower rows the two grade-four rows \(VA,\widehat r\) have coordinates \((1/4,Q_{\rm lead})\) and \((5/4,A_2)\) in \((\beta Y^3,hY^2)\), and
\[
                       Q_{\rm lead}-A_2/5=-p^2/[10t(p-2u)]\ne0 .
\]
On the first six sites the grade-four evaluation has rank six: the five lower rows are independent, and \(YV\) adds an independent read because \(V\) is nonzero at both distinct \(a,b\) and vanishes on the first four. Its unique dependency is \(VA=0\) on these six. The nonzero coefficient just shown guarantees \(\widehat r\) is not in that dependency modulo the lower rows. Thus the six tap equations are independent, with no need to invent a new comparison position or impose a bound on the next clock.

## Replay

Exact rational identities of the original matched comparison, fully split finite fixtures for the exceptional chronology, and a symbolic reconstruction determinant. Cold replay 0.553 s.

    sha256sum -c SHA256SUMS
    set -o pipefail
    python -B replay.py | diff -u replay.expected.txt -
