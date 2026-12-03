# Complementary fixed cubics and a later-root obstruction at four primal heads

**Result.** Retain the real strict nineteen-stage ordinary rooted order-twelve ERK tableau with original aligned and protected flags
\[
 bA=bY,\quad (bA)_{18}\ne0,\quad (f_5,f_6)=(5,7),\quad
 F_6=F_5+CF_5,\quad(\dim L_4,\dim L_5)=(4,5),\quad r=4,
\]
where \(C=\operatorname{diag}(c), c=A\mathbf1,Y=I-C\) and grade is rooted size minus one. Assume \(q\in\{4,5\}\), \(BF_6\not\subset K\), \(B=\operatorname{diag}(b)\), and \(w=Ad\notin U\) for \(d=Ac-c^2/2\). Here \(U,K\) are the maximal invariant parts of \(F_6,W=L_5\) and \(r=\dim(F_6/U),q=\dim(W/K)\). Then \(w\) itself is the primal head and the genuine marker \(Q\) is a complementary fixed cubic **containing the actual origin**, with \(F=QP\), \(F(X)=X(132X^5-330X^4+300X^3-120X^2+20X-1)\). Thus there is no such nonneutral escaping tableau with \(Q(0)\ne0\). Write \(b_*\) for the later of the two positive \(Q\)-root failures. If \(q=5\) then necessarily \(T(b_*)=0\) for the genuine \(Bw=sT(C)\pmod K\), and the original \(h=2bYA-bY^2\) satisfies
\[
 h=sH(C),\quad H\text{ is a nonzero multiple of }X-b_*,
 \quad Bw=hL(C),\quad L\in P_1,\quad h\odot(P(c)-w)=0.
\]
At \(q=4\) the whole \(K\) is supported at \(b_*\) if either \(T(b_*)\ne0\) or \(h\notin K\). The remaining origin-cubic cases, other ranks, and arbitrary width nineteen are not excluded.

## 1. Exact cubic factors without assuming constant coupling

Use the [old escaping cubic/square inlet](../erk12-nineteen-nonneutral-four-three-escaping-square/README.md#1-earn-the-genuine-cubic-head-and-square) and the [original Cauchy classification](../erk12-nineteen-nonneutral-cauchy-fixed-roots/README.md). The inlet's grade-two and grade-three degree-overflow arguments use only at least six effective primal head labels, already supplied by the protected four-head spread. Thus \(d\in U\), the genuine grade-three \(w=Ad\) is the head, and its actual square has
\[
 \begin{gathered}
 F_6=U+wP_3(C),\quad W=K+sP_{q-1}(C),\qquad
 w^2=U_1+wP(c),\quad U_1\in U,\quad \deg P\le3,\\
 F(c)=e_{19}+U_0+wQ(c),\quad\deg Q\le3,\qquad
 Bw=sT(C)\pmod K,\quad BU\subset K,\quad
             0\ne T,\quad\deg T\le q-3 .
 \end{gathered}
\]
Indeed the square has true grade six. Define the exact localized original poles \(S_a=s\mathbf1^a\), \(M_a=sw^a\) and corresponding Cauchy rows \(S,M\), using the whole original fibre at each numerical \(a\). Then
\[
 FS=QM,\qquad B_{\rm ord}-B_{\rm Lob}=TQ^2 M/F^2,\qquad
                              bw^a=T(a) S_a .
\]
If \(Q=0\), then \(S=0\), and the square gives \(b(w^a)^2=P(a)bw^a=0\) since \(bU_1^a=0\). But \(b(w^a)^2=T(a)M_a\), by applying the actual row \(Bw=sT\bmod K\) to \(w^a\in K^\perp\). Thus \(M_a\) could be supported only at the at most \(q-3\) zeros of \(T\). The true \(sP_{q-1}\) on \(wP_3(C)\subset E_6\) pays all pooled moments through \(q+2\), forcing \(M=0\) by Vandermonde. Then \(s\) locally kills \(1,U,w\), putting \(s\) in \(K\), impossible.

For \(Q\ne0\), let \(g\) be the number of distinct roots of \(F\) shared with \(TQ\), and \(g_T,g_Q\) those shared with \(T,Q\) individually. The exact original counts give \(g\ge1\), \(0\in Z(F)\cap Z(TQ)\), and \(N=10+q-g\) effective forward labels, from \(14+q=3+N+(g+1)\). The true \(M\) has support on at most \(N\) labels; its numerator after the simple poles has degree at most \(\#\operatorname{supp}M-4-q\). The \(6-g\) nonshared fixed roots must be numerator zeros by the double denominator \(F^2\); hence \(\#\operatorname{supp}M=N\) and each effective residue is nonzero. This uses no assumption of a single physical peer.

At an effective nonunit nonfixed clock \(a\) with \(Q(a)T(a)\ne0\), the marker has \(w^a=F(a)\mathbf1^a/Q(a)\pmod{U^a}\) and \(bw^a=T(a)Q(a)M_a/F(a)\ne0\). The bilinear form \(B\) pairs \(U^a\) to zero against \(\mathcal H^a=(K^\perp)^a\), hence in this original fibre
\[
 b(w^a)^2=\frac{F(a)}{Q(a)}bw^a=P(a)bw^a.
\]
This forces \(F(a)=Q(a)P(a)\). The effective fixed \(F\)-roots must be \(Q\)-roots (otherwise the marker puts \(w^a\) in \(U^a\)); there are at most \(g_Q\). Exclude also unit and at most \((\deg Q-g_Q)+(\deg T-g_T)\) outside fixed roots of \(Q\) or \(T\). Thus at least \(N-(q+1-g_T)=9-g+g_T\) original effective labels gave this equality; in addition every one of the \(g_Q\) shared fixed \(Q\)-roots gives a root of \(F-QP\) without a division. Since \(g\le g_T+g_Q\), the total is at least nine in degree at most six. Hence \(F=QP\), both factors are degree-three and simple fixed, and \(S=M/P\). No assumption that the origin lies in \(Q\) was made here.

## 2. Any positive later fixed \(Q\)-root needs a local mismatch

Put \(G=JF\), where \(J\) integrates the forward variable from zero, and \(z=P(c)-w\), a true grade-three input with scalar model \(P\). Its exact relation is \(Q(c)z=e_{19}+U_0\). Let \(b_*\) be **any** positive \(Q\)-root whose actual fixed constant failure occurs strictly after some different positive fixed constant failure \(a\); \(a\) need not be a root of \(Q\). Each Q-root is a genuine independent-constant fibre by the Cauchy result. Use \(f(X)=Q(X)/(X-b_*)\) of degree two. On all other Q fibres \(z f(c)\) is zero. On off-Q fibres it is in the local \(U\), apart from the literal terminal contribution, which has no predecessor tap into either earlier fixed failure.

Suppose \(z^{b_*}\) in the strict prefix of this failure could be matched by \(U^{b_*}\). By original clock-invariance one could subtract a single \(u\in U\) so that the true grade-six input \(z f(c)-u\), still with model \(Pf=F/(X-b_*)\), vanishes on all strict predecessors of the later failure. Its actual advance is zero through that failure. The true grade-seven discrepancy lies in
\(F_7=U+wP_4(C)+\mathbb R G(c)\), by the [terminal and spread ledger](../erk12-nineteen-aligned-five-seven-terminal-alias-ranks/README.md#3-full-sixth-spread-with-genuine-fourth-rank-four).
The two actual detector rows at \(a,b_*\) kill \(U,w\) and read constants as one. They give the same new scalar coefficient \(\lambda\) in
\[
       J[F/(X-b_*)](a)+\lambda G(a)=0,\qquad
       J[F/(X-b_*)](b_*)+\lambda G(b_*)=0 .
\]
The determinant is nonzero by the [existing twenty ordered positive fixed primitive tests](../erk12-nineteen-nonneutral-four-three-fixed-cubic-firstness/README.md#3-exact-fixed-primitive-receipt). Those old polynomials \(P X(X-a)\) in the \(Q\)-origin specialization are exactly the same \(F/(X-b_*)\) up to one nonzero leading scalar, so the receipt does not depend on where 0 lies in \(P,Q\). No determinant is evaluated at a free clock. Thus \(z^{b_*}\) has a genuine mismatch on the strict prefix. Its head is effective; otherwise \(w\) belongs to \(U^{b_*}\), and the constant before failure is matched by \(U^{b_*}\), including \(z\). Also \(U^{b_*}\) contains more than the possible actual localized \(d\)-line: on a fibre with no accessory, the true square gives \(w\in\{0,P(b_*)\}\) off that \(d\)-line, so failure is the first off-line \(w=0\); the on-line reads match \(U\) by the true \(dw\) grade-five test, as in the cited firstness proof. These statements involve the original prefix, not one with an omitted row.

If \(T(b_*)\ne0\) but \(K^{b_*}=0\), the actual local room is the entire coordinate fibre. The diagonal \(B\) form on its quotient by \(U^{b_*}\) has determinant \(\omega_{b_*}T(b_*)M_{b_*}\ne0\) in the two classes \(1,w\):
\[
 b_{b_*}=\omega_{b_*}+\frac{T(b_*)M_{b_*}}{P(b_*)^2},\quad
 bw^{b_*}=\frac{T(b_*)M_{b_*}}{P(b_*)},\quad
 b(w^{b_*})^2=T(b_*)M_{b_*}.
\]
These are the exact residues and true bilinear read above. Thus \(U^{b_*}\) is exactly the coordinate radical of the diagonal \(B\). On any live row before failure the square now gives \(w=0\) or \(P(b_*)\), with zero forbidden by earlier constant failure (all pure features would vanish there). Hence \(z=0\) on those live reads, and the actual coordinate radical matches all remaining prior raw values. This contradicts the required mismatch. We have proved
\[
 T(b_*)\ne0\text{ and an earlier positive fixed failure}
                           \ \Longrightarrow\ K^{b_*}\ne0.     \tag{1}
\]

If \(Q(0)\ne0\), then \(T(0)=0\) since \(0\) is shared with \(TQ\). All three Q-roots would be positive. At \(q=4\) the nonzero affine \(T\) is a multiple of \(X\), so the second and third distinct positive Q failures both require separate nonzero local rows of \(K\) by (1), whereas \(\dim K=1\). At \(q=5\) the nonzero quadratic-or-smaller \(T\) has at most one distinct positive root after its zero at 0; at least one of those two later failures would violate (1) because \(K=0\). Hence \(Q(0)=0\) at both lengths.

## 3. An original multiplicative restriction on the second adjoint

The genuine second adjoint \(h=2bYA-bY^2\) satisfies \(h,hC,hC^2\in L_4=K+sP_{q-2}(C)\); by polynomial comparison modulo \(K\), \(h=sH(C)\pmod K\) with \(\deg H\le q-4\), allowing \(H=0\). Here a degree up to \(q\) polynomial agrees modulo \(K\) with another only if it has the same evaluations at all effective head labels (the actual \(M_a\ne0\)); \(N\ge10\) gives the degree comparison and avoids a leading-drop assumption. Moreover \(h\,\operatorname{diag}(w)\in W\) because \(w\) has true grade three, so \(w\odot E_6\subset E_9\), which the literal \(h\) annihilates. Write \(h\,\operatorname{diag}(w)=sR(C)\pmod K\), \(\deg R\le q-1\).

On the effective outside sites used in §1, remove the at most one clock of \(K\) (none if \(q=5\)). At least \(9-g+g_T-1\ge5\) sites remain, since \(g\le3+g_T\). At such a site choose an actual \(s_i\ne0\), possible since \(M_a\ne0\). Because \(T(a)\ne0\) and \(K^a=0\), the pointwise \(b_i w_i=T(a)s_i\) forces a nonzero ordinary coefficient. Consequently \(U\) has zero read there (\(BU\subset K\)), and the marker forces \(w_i=P(a)\). In \(R\) this gives \(R(a)=H(a)P(a)\) at at least five sites, so \(R=HP\) in degree at most four. Thus
\[
                          h\odot(P(c)-w)\in K .               \tag{2}
\]

Consider now the later positive \(Q\)-root \(b_*\) in the proven origin-cubic case. Suppose \(T(b_*)=0\) and \(K^{b_*}=0\). The same genuine diagonal form on the full local coordinate fibre has rank one: its two-class Gram matrix on \(1,w\) is \(\operatorname{diag}(\omega_{b_*},0)\). Its radical is \(U^{b_*}+\mathbb Rw^{b_*}\), exactly the coordinate space of the non-scored rows of this fibre. There is one actual ordinary coefficient \(\omega_{b_*}\), on an honest row where every pure feature vanishes. It is exactly the failure index, because all raw coordinates independently fit the constant. On that actual score \(s\ne0\): if it were zero, the local \(s\) on the raw coordinate room would kill \(U\) and \(z\), since \(s z^{b_*}=P(b_*)S_{b_*}-M_{b_*}=0\). The required strict-prefix mismatch in §2 implies \(z\) on the whole raw room is not in \(U\); together they span that room of dimension \(\dim U^{b_*}+1\). This would force \(s=0\) locally, contradicting \(M_{b_*}\ne0\). Thus at the actual score \(s_i\ne0\) and \(z_i=P(b_*)\ne0\), so (2) forces \(H(b_*)=0\).

At \(q=4\) with \(h\notin K\), \(H\) is nonzero constant, hence \(K^{b_*}\ne0\) regardless of \(T(b_*)\), using (1) when it is nonzero. At \(q=5\) we have \(K=0\), so (1) forces \(T(b_*)=0\). The last paragraph gives \(H(b_*)=0\), and \(H\not\equiv0\) because \(h_{18}=-b_{18}Y_{18}^2\ne0\). Therefore \(H\) is affine with exactly that root and \(T/H\) is a genuine affine polynomial \(L\). This yields the stated pointwise \(Bw=hL(C)\) and (2) with no invariant remainder.

The only needed arithmetic replay is the independent twenty-gate script in the linked fixed-cubic firstness result (479/1373). The nonorigin exclusions and the remaining pointwise restrictions use the original cohort, with no low-q reversal or simplification of a signed ordinary pool. They make no claim that the origin-cubic cases exist.
