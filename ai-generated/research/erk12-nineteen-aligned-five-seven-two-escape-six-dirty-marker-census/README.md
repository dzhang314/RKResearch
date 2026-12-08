# The six-dirty noncore case of the aligned multiclock two-escape ERK12 chart

**Theorem.** Retain the actual real strict nineteen-stage ordinary order-twelve aligned full-spread \((f_5,f_6)=(5,7)\) tableau and the fifth-adjoint two-escape flag, with multiclock \(h=2bYA-bY^2\), \(Y=I-C\). Suppose its quadratic \(d=Ac-c^{\odot2}/2\) is outside the maximal \(C\)-invariant pure subspace \(U\) of \(F_6\). Then the exact \(Bd=h\odot d=0\) already proved yields six distinct literal raw quiet dirty positions, and the following further necessary chart restrictions hold.

* \(F_5=dP_3(C)+\mathbb Rw,\ F_6=dP_4(C)+wP_1(C)\), and \(Bw\in hP_3(C)\). If \(Bw\ne0\), there are at most three *additional nonorigin* raw coordinates, all individually \(h\)-active and at distinct clocks. If \(Bw=0\), every pure in \(F_6\) is raw and the seven living physical coordinates are exactly the seven fixed Lobatto labels, one at each.
* For the genuine terminal marker \(F(c)-e_{19}=dR(c)+wQ(c)\), \(F(X)=XD_5(X)\), \(\deg R\le4,\ \deg Q\le1\), either \(Q=0\) or \(Q\) is a nonconstant affine polynomial sharing an **interior** fixed \(D_5\)-root with \(F\).
* At \(Q=0\), all thirteen clean positions consist of the literal terminal and six pairs at the six distinct \(F\)-roots. Both members of every pair have nonzero \(h\), with opposite entries and different \(w\)-reads. The forward quadratic fit must actually be quadratic, with its monic coefficients given by the first two nonzero clean clocks, themselves distinct fixed roots.
* If \(Q\ne0\), the two clean peers at its root are physically 15 and 16; all of physical 13–19 are clean. The literal first twelve positions contain all six dirty sites and six distinct clean labels. There are exactly eleven distinct \(h\)-active numerical labels, all with nonzero pools. An exact degree-two scalar remainder condition determined by the early six clean clocks and the fixed host is given in §6.
* In either marker alternative the first eight physical rows have the original three-layer form \((0,t,u,p,p,a,a,s)\), with distinct dirty positions \(2,3,4,6,8\). The sixth dirty is still a genuine additional site, **not** covered by the previous five-invariant-dirty theorem.

These are new necessary conditions, not a full noncore or width-nineteen exclusion. In particular the unrestricted real ERK12 interval remains **19–20**. The proof is in original physical coordinates except for explicitly paid comparisons.

Use rooted grade equal to size minus one, \(P_j=\mathbb R[X]_{\le j}\), \(B=\operatorname{diag}(b)\), and
\[
 F(X)=XD_5(X),\qquad D_5=132X^5-330X^4+300X^3-120X^2+20X-1 .
\]

## 1. The two exact projected clean rooms and the raw census

The [quadratic products theorem](../erk12-nineteen-aligned-five-seven-two-escape-quadratic-products-complete/README.md) and [two-escape structure](../erk12-nineteen-aligned-five-seven-two-escape-structure/README.md) give the genuine flags
\[
 \begin{gathered}
 F_3=dP_1(C),\quad F_4=dP_2(C),\quad
 F_5=dP_3(C)\oplus\mathbb Rw,\quad F_6=dP_4(C)\oplus wP_1(C),\\
 E_6=P_6(c)+F_6,\quad
 E_7=E_6+CE_6=P_7(c)+dP_5(C)+wP_2(C),\\
 W=hP_3(C)\oplus\mathbb R\sigma,\quad K=0,\quad E_7=\operatorname{Ann}(hP_2(C)),\\
 Bd=h\odot d=0,\quad d_i\ne0\Longrightarrow d_i=P(c_i),\qquad
                  1\le\deg P\le2,\quad P(0)\ne0.
 \end{gathered}
\]
Here \(K\) is the maximal invariant row subspace of \(W\). Let \(D\) denote the set of six dirty positions, precisely all nonorigin sites with \(b_i=h_i=0\). Their clocks are distinct, and all six \(\sigma_i d_i\ne0\). The remaining thirteen physical positions are clean (\(d=0\)), denoted by \(S\) here. The literal stage 19 is clean at 1, with \(b_{19}=1/42\) and zero \(F_6\)-pure reads.

The projection of \(E_6\) to the clean positions has annihilator **exactly** \(hP_3\) restricted to them. Indeed a row annihilating that projection extends by zero on \(D\) to a row of \(W\); its \(\sigma\)-coefficient must be zero because \(\sigma\) has nonzero dirty reads. The converse follows by the true annihilator. Thus
\[
            E_6|_S=(P_6(c)+wP_1(C))|_S,\qquad
                            \dim E_6|_S=13-4=9,
\]
and \(E_7|_S\) similarly has rank ten by its exact annihilator \(hP_2\). On a given numerical clean fibre the local \(E_6\)-feature space is exactly the span of \(1,w\); it has full local physical rank because extending any local annihilator by zero would put it in \(K=0\). Hence there are at most two actual clean peers at one numerical clock; any pair must have different \(w\)-reads.

The true row \(Bw\in W\) vanishes on all \(D\); since \(h=0\) there and \(\sigma_i\ne0\), it has zero \(\sigma\)-coefficient. Thus \(Bw=hT(c)\) for some genuine \(T\in P_3\). If nonzero, it cannot be localized in a single clock (\(K=0\)), so \(BF_6=\langle Bw,BCw\rangle\) has rank two and \(F_6\cap\ker B=dP_4\).

Let \(r\) count the additional nonorigin raw stages outside \(D\); all have \(h_i\ne0\) by the exact dirty-plane theorem. Let \(k\) count their distinct clocks. The annihilator of \(E_6\) restricted to the full nonorigin raw plane has rank \(1+\min(4,k)\): its \(hP_3\) restriction is supported on these additional raw sites with the indicated Vandermonde rank, and \(\sigma\) has independent nonzero dirty reads. Every vector of \(E_6\) supported in this nonorigin raw plane is genuinely pure by the anchored zero ordinary moment Gram test of the structure proof. Therefore its intersection dimension equals five if \(Bw\ne0\); counting physical coordinates gives
\[
                       6+r-[1+\min(4,k)]=5 .
\]
Consequently \(r=k\le4\). At each such physical raw active \(h\)-site \(Bw=0\) forces \(T(c)=0\). A nonzero cubic-or-lower \(T\) has at most three distinct roots, so \(r\le3\). This count does not include a possible raw origin.

If \(Bw=0\), all \(F_6\) is raw. The terminal marker \(F(c)-e_{19}\in F_6\) puts every living nonterminal at a fixed root of \(F\). The true fixed Lobatto scalar rule gives positive pools at every one of its seven labels; any two living peers at that clock would have equal \(E_6\)-reads, which \(K=0\) forbids. There is exactly one living site at each label. Physical origin must be the living zero, or its zero pure reads would duplicate that peer. This proves the stated living census in that case.

## 2. The only marker alternatives, with exact clean multiplicities

Write the genuine terminal marker
\[
                         F(c)=e_{19}+dR(c)+wQ(c).
\]
At a nonterminal clean site this says \(F(c)=wQ(c)\). If \(Q\ne0\) and \(Q(c)\ne0\), two such clean peers at that numerical clock would have equal \(w=F/Q\), forbidden by the local rank. Thus any repeated clean nonunit numerical clock occurs solely at an occupied root of a nonconstant \(Q\); that clock is a zero of \(F\). A numerical copy of unit 1 sharing the literal terminal is allowed in principle, but the terminal itself has \(h=\beta=0\) for \(\beta=bY\). At unit all weighted scores vanish.

All dirty sites have \(h=\beta=0\). The original reverse weighted comparison of the [matched-inlet theorem](../erk12-nineteen-aligned-fifth-fibre-safe/README.md) therefore keeps only clean positions with nonzero \(\beta\) or \(h\). Its necessity gives a genuine nonunit same-clock match, either a quiet score with an active successor, or a contrast of two originally \(h\)-active peers with unequal \(\beta/h\). With \(Q\ne0\) this requires two original clean peers at its sole root \(\eta\in Z(F)\), \(\eta\ne1\). In particular \(Q\) is genuinely affine nonconstant, and exactly two clean peers occur at the host. One or both are \(h\)-active as just earned.

There are at least five distinct active \(h\)-labels. Off the host, each active label is singleton (if it is numerical unit the literal terminal has \(h=0\)). Hence some nonzero individual \(h\)-pools exist. The ten scalar zero moments through degree nine imply at least eleven nonzero pools. There are only twelve nonterminal clean physical sites. If both host peers are active, they repeat one label and there must be exactly eleven distinct active labels and twelve physical active sites, with the host pool necessarily nonzero. If just one host peer is active, there can be at most eleven physical active sites; exactly eleven distinct nonzero pools are again necessary. The other host peer is the genuine matched quiet score (nonzero \(\beta\)). Thus every nonterminal clean position except that possible one quiet score is active, and all twelve nonterminal clean positions are retained in the reverse comparison. No equal-ratio active fold is possible: the only repeated nonunit pair is the host, and folding an equal-ratio pair there would leave no possible match.

The host cannot be the zero forward clock: physical origin is one of any two clean zero-clock peers, but both matched peers occur among the first four retained reverse positions with many further active labels later in reverse physical order. Physical origin is the final forward-first position in that reverse order, so cannot be one of them. Thus \(\eta\in Z(D_5)\subset(0,1)\). The two host peers are nonendpoint.

If instead \(Q=0\), the clean nonterminal sites all lie at the six roots of \(F\). All active \(h\)-pools are zero because their number is at most six and their scalar zero moments extend through nine. Every active label thus has exactly two \(h\)-active clean peers (local rank bound two); the two \(w\)-reads differ and \(h\) entries are opposite. If the number of such labels is \(k\ge5\), the \(E_7\)-projection onto their \(2k\) active peers has rank \(k+3\): the means span rank \(k\) by scalar interpolation, and the \(wP_2\) marks span three independent pair contrasts. The true annihilator \(hP_2\) makes that rank \(2k-3\). Hence \(k=6\). These twelve actual peers exhaust the clean nonterminal sites. The only further clean is literal terminal. The seven fixed ordinary pools are positive, and at a nonunit active pair the \(\beta\)-pool is nonzero while the \(h\)-pool is zero. The two actual ratios cannot be equal. This also forbids an equal-ratio fold in the genuine reverse comparison.

## 3. A forward paired prefix with possible quiet repetitions

Use the original forward column comparison from the [quadratic products proof, forward section](../erk12-nineteen-aligned-five-seven-two-escape-quadratic-products-complete/README.md#7-the-forward-paid-comparison-also-transfers-despite-raw-output-weights): take \(c\) and \(2d\) as transposed rows on the strict transpose operator, with scalar moment vector \(b^\top\), and view \(X=C\). True lower word errors are \(dP_{j-1}\) for costs \(j\le3\); the fifth accessory is \(w\). The paid scalar nonvanishing sums are \(bc^2,bc^3\), and \(bCd=0\). As proved there, zero moment amplitudes on all six active dirty rows are permitted. All dirty labels are singleton and their active ratio is \(c/(2P(c))\).

Consequently the first matched clean nonzero clock \(p\) follows three distinct dirty labels, the third also \(p\), with actual \(P(p)\ne0\). There are further active dirty labels. We verify that a quiet repetition at the old matched clock cannot enter before the second matched score, even at a shared marker. In the comparison define \(V,T,V_A,T_A\) as the genuine calibrated paired rows of the [initial matched proof](../erk12-nineteen-aligned-five-seven-two-escape-living-quadratic-rank-four-complete/README.md) and the [two-sided accessory equation](../erk12-nineteen-aligned-five-seven-two-escape-living-quadratic-rank-five-paired/README.md#4-a-two-sided-matched-prefix-and-the-additional-marker-relation). At the first matched score \(\beta=p,h_*=0\), the four paid initial rows have \(T_A=0\) by strictness. The true grade-five accessory contribution is \(k w\), hence
\[
                             k w_p=p^3/6\ne0 .
\]
A subsequent quiet same-\(p\) peer before the first new active label has \(V,T,V_A,T_A=0\) by the same strictness and the common pole factor. Its equation \(k w_i=p^3/6\) would give the same \(w\)-read, forbidden by full local clean rank. Other quiet nonzero labels cannot occur then because their true \(V_A\) rate is nonzero whereas all earlier \(V=0\).

Thus the next retained position is the first new active label \(a\), with \(V_A=0,\ V_a\ne0\) as in the earlier proof. The true \(V{\cal D}=0\) in this comparison follows from the matched coordinate with nonzero accessory and the four active polynomial roots \(t,u,p,a\). Since the active ratio is \(L X/P(X)\) with \(P(0)P(p)\ne0\), the same cubic \(LX^2(X-p)+4P(X)Q_{\rm cal}(X)\) is nonzero and already has roots \(t,u,a\), where \(Q_{\rm cal}\) is the calibrated affine primitive (not the tableau's marker \(Q\)). A fourth active root at the next retained position is impossible. If that next row were an old quiet \(p\) peer, then \(V_A=0\) by the pole and \(T_A=(4p-2p)V_A/p^2=0\) because all earlier \(V_A\) vanish. The accessory formula would again force its \(w\)-read identical to the first quiet peer. Thus the next retained row is necessarily a quiet score at \(a\), by the exact relation \((X-a)V_A=0\) there. This proves the first two matched pairs despite possible later quiet-clock repetition.

The forward first-quiet primitive \(J(XP)(p)=0\) follows by strictness and \(F_4=dP_2\) using \(C(P(c)-d)\). The real prefix formulas of the [linear-fit exclusion packet](../erk12-nineteen-aligned-five-seven-two-escape-living-quadratic-linear-fit-exclusion/README.md) were purely scalar consequences of these paid initial ratios and primitive; they apply without any nonzero ordinary \(Bd\). Thus if the dirty fit is linear, \(a=2p\); if it is quadratic, its monic coefficients satisfy
\[
          P_*(X)=X^2-SX+R,\quad
          S=\frac{3p^2}{2(2p-a)},\quad R=\frac{ap^2}{2(2p-a)} .
\]
The latter discriminant is strictly positive. At \(Q=0\), both \(p,a\) are nonzero fixed \(D_5\)-roots: each is a nonterminal quiet score since there remain two active dirty sites after these pairs. The linear case is impossible because
\(\gcd(D_5(X),D_5(2X))=1\), with exact resultant \(9470110712832\). Hence the fit is quadratic in this marker-zero subchart, with coefficients drawn from the finitely many ordered distinct fixed pairs. This is not yet an exclusion of those quadratic fits.

## 4. The fifth dirty occurs before the third distinct nonzero clean

Here is the needed cut without assuming the five-dimensional space \(dP_4\) is invariant. Let \(p,a,s\) be the first three distinct nonzero clean clocks, with actual onset positions. They exist because if at most two nonzero clean scored labels occurred, the ordinary moment of \(X\) times the square of their hull would have zero numerical value and positive integral. All ordinary weights on dirty positions vanish. Suppose there are at most four dirty positions strictly before the third such clean. They have distinct clocks and nonzero \(d\)-values.

Set \(H(X)=X(X-p)(X-a)\). For each \(q\in P_2\) choose a polynomial \(R_q\in P_3\) interpolating the values \(H(c_j)q(c_j)/d_j\) at all those at most four dirty positions. Then the genuinely grade-at-most-five input
\[
                            H(c)q(c)-dR_q(c)
\]
is zero on every strict predecessor of the third clean: at earlier dirty sites by interpolation, and at earlier clean clocks \(0,p,a\) by the factor \(H\). Its actual strict advance thus vanishes at all three first clean receivers. Its true scalar model after the advance is \(J(Hq)\), and the pure discrepancy lies in \(F_6\) whose clean projection is just \(\langle w,Cw\rangle\) of rank at most two.

But the linear map \(q\mapsto(J(Hq)(p),J(Hq)(a),J(Hq)(s))\) on \(P_2\) is injective. A kernel vector would give a polynomial \(J(Hq)\) of degree at most six with roots \(0,p,a,s\) and derivative zeros at \(0,p,a\), seven roots with multiplicity; hence it is zero and \(q=0\). Its rank three contradicts the two-dimensional pure projection. Therefore the fifth distinct dirty must occur before the third distinct nonzero clean.

The [first-clean theorem](../erk12-three-layer-first-nonzero-clean-is-fifth/README.md) applies directly to our true \(F_3,F_4,d^2=dP(c),P(0)\ne0\), the many clean clocks and no removable duplicate (real width-eighteen lower bound). It gives physical first clean 5. The [uniform first-eight proof](../erk12-three-layer-uniform-first-eight/README.md) through its first seven stages uses only these low flags, \(F_5=dP_3+\mathbb Rw\), and the same literal no-duplicate condition. Those inputs all hold here. Its last step forcing the fifth new dirty at physical 8 uses the just-proved third-clean cut, which replaces its earlier invariant-core cut. Thus — without importing invariant \(dP_4\) — its actual first eight labels and pure profile formulas hold, with one additional dirty site still outstanding. For clarity the final old sentence forbidding any new dirty at physical 9 does **not** transfer, because it depended on the old inventory of only five dirty labels.

## 5. In the shared-marker case the final seven physical slots are clean

Retain \(Q\ne0\) from §2, and use reflected coordinates in the actual reverse comparison. Its sole host clock is \(p_r=1-\eta\in Z(D_5)\). There are exactly twelve retained nonterminal clean positions; both host peers are retained and all other labels singleton. The matched necessity gives first four retained positions \(t_r,u_r,p_r,\mathrm{quiet}\ p_r\), with the last interpreted as a same-clock contrast if both host peers were active. A genuine final fourth primitive residual is nonzero on this contrast and hence has nonzero fifth-accessory coefficient. On each original dirty slot, \(\beta=h=0\) and \(\sigma_i\ne0\), so its actual fourth read \((\beta A^4)_i\ne0\). Every lower \(\beta A^3\) state is supported on retained clean positions; a dirty position physically after the matched fourth retained position would have at most three later retained clean positions, so all its possible \(\beta A^3\) donors are zero by strictness. Thus all six dirty positions precede the matched host. There were eight retained clean positions earlier physically, so the host pair is physically 15,16.

The calibrated exact \(V_A\) and \(V{\cal D}=0\) argument uses only the lower states and its single nonzero accessory read on the matched quiet contrast; it does not assume the accessory localized. After the match, every further retained row is a new active label (there are no other quiet or repeated peers). At the first such label \(a_1\), \(V_A=T_A=0,\ V_{a_1}\ne0\) by the calibrated genuine equations. At the second \(a_2\), because preceding reverse \(V\) is supported only at \(a_1\), the true \(V{\cal D}=0\) reads \((X-a_1)V_A=0\) there. Distinctness makes \(V_A=0\) and the exact calibrated \(T_A\) identity makes \(T_A=0\) there too. These are precisely the two steps before any third new label can cause a different tap. The zero-label guard is identical to the previous weighted proof; both \(a_1,a_2\) are nonunit.

There is a nonzero true fifth-accessory coefficient in the original final \(T_A\) row: evaluate its formula at the matched quiet contrast with \(h=0,\beta\ne0,\ T_A=0\) and scalar \(J_T(p_r)=-p_r^2/6\ne0\). Hence every original dirty slot has \(T_A\ne0\), since there \(h=\beta=0,\sigma_i\ne0\). Its true \(V_A\)-read is zero since this is only the lower cost-three state. The original exact \(V{\cal D}=0\) also holds on the dirty slots: the genuine cost-four row has zero accessory coefficient on the contrast and four distinct active roots of its \(hP_3\) multiplier, so it vanishes globally, not just on the restricted array. Consequently the original \(T_A\) identity says \(V_A A\) has nonzero read on every dirty slot. No dirty can occur after the physical position of \(a_2\), since all later retained \(V_A\)-reads (the just-proved latest six reverse positions) and every dirty \(V_A\)-read are zero. Therefore every dirty lies physically before \(a_2\). There are exactly six early retained clean positions before those six late reverse positions. This proves the exact last seven physical slots:
\[
\begin{array}{c|rrrrrrr}
 \text{physical index}&13&14&15&16&17&18&19\\\hline
 \text{reflected clock}&a_2&a_1&p_r&p_r&u_r&t_r&0
\end{array}
\]
and all twelve earlier physical positions consist of the six dirties and six distinct clean labels (origin included). This debit is entirely based on the original nonzero accessory reads on the six dirty sites, not on a restricted tableau order.

## 6. Exact early-hull remainder condition for the shared marker

This gives a compact scalar target for the remaining shared-marker cases. Work in reflected variable \(X\), put \(\mathcal F(X)=F(1-X)\), \(\mathcal Q(X)=Q(1-X)=\lambda(X-p_r)\) with \(\lambda\ne0\), and \(\mathcal F_0=\mathcal F/(X-p_r)\) (degree five). The genuine \(Bw=hT(c)\) becomes \(Bw=h\mathcal T(Y)\), \(\deg\mathcal T\le3\). The actual \(h\)-pools over the eleven distinct nonterminal clean labels are all nonzero, with zero moments through nine. Let \(\mathcal H(X)\) be the monic hull of these eleven labels. Their true \(h\)-Cauchy row is exactly \(\nu/\mathcal H\) with \(\nu\ne0\). By §5,
\[
 \mathcal H(X)=(X-p_r)\mathcal E_6(X)g_4(X),\qquad
 g_4=(X-t_r)(X-u_r)(X-a_1)(X-a_2),
\]
where \(\mathcal E_6\) is the monic hull of the first twelve physical rows' six clean reflected labels, all different from the late host and four measured labels.

Let \(L(X)\) be the fixed terminal-removed Lobatto row times \(\mathcal F\). This polynomial can be computed rationally directly from the exact scalar rule:
\[
 L(X)=\int_0^1\frac{\mathcal F(X)-\mathcal F(z)}{X-z}\,dz
                   -\frac{\mathcal F(X)-1}{42X}.
\]
The quotients are polynomials; the scalar integrand in \(z\) has degree at most five and the exact fixed Lobatto rule applies. Write \(\mathcal R_{\rm ord}(X)\) for \(\mathcal H\) times the actual ordinary Cauchy row with literal terminal removed. It is polynomial because every ordinary dirty weight is zero and every nonterminal clean clock is among these eleven labels. In particular an additional numerical unit at a nonterminal is included separately from the literal terminal.

The actual marker pairing gives \(B(F(c)-e_{19})=hT(c)Q(c)\) since \(Bd=0\). Pooling it over original clocks and subtracting the fixed rule gives the exact Cauchy identity
\[
     \mathcal F(X)\bigl(\mathcal B_{\rm ord}-\mathcal B_{\rm Lob}\bigr)
                           =\nu \mathcal T(X)\mathcal Q(X)/\mathcal H(X).
\]
Equality follows by matching residues at every numerical label; the remaining polynomial part is zero by decay, since both ordinary rules have the same moments through eleven and \(\deg(\mathcal T\mathcal Q)\le4\). Hence
\[
               L\mathcal H+\nu\mathcal T\mathcal Q
                                  =\mathcal F\mathcal R_{\rm ord}.
\]
Dividing the common polynomial factor \(X-p_r\) gives
\[
                L\mathcal E_6 g_4+\nu\lambda\mathcal T
                                  =\mathcal F_0\mathcal R_{\rm ord}.   \tag{8}
\]

The four original distinct nonhost weighted measurements \(t_r,u_r,a_1,a_2\) all have \(V_A=0\). Their exact ratios are \(\beta_i/h_i=-4q_0(X_i)/[X_i(X_i-p_r)]\) at nonzero clocks, for the calibrated affine \(q_0\). On those nonhost clean sites \(w_i=\mathcal F_0(Y_i)/\lambda\), including fixed roots. Combining the genuine \(Bw=h\mathcal T(Y)\) with the ratio gives the polynomial
\[
           G_6(X)=4\nu q_0(X)\mathcal F_0(X)
                       +\nu X^2(X-p_r)\lambda\mathcal T(X)
\]
vanishing at the four measured labels. If \(u_r=0\), its genuine calibration gives \(q_0(0)=0\) and the same conclusion without division at zero. Thus \(g_4\mid G_6\), and \(V_2=G_6/g_4\) has degree at most two (also if \(G_6=0\)).

We establish a polynomial divisibility, avoiding a division by any shared fixed root. Substitute (8):
\[
 G_6=\mathcal F_0 M-X^2(X-p_r)L\mathcal E_6 g_4,\qquad
               M=4\nu q_0+X^2(X-p_r)\mathcal R_{\rm ord}.
\]
It follows that \(g_4\mid\mathcal F_0 M\). At a root of \(g_4\) not a root of \(\mathcal F_0\), this gives \(M=0\). At a shared root \(\rho\), we likewise have \(M(\rho)=0\) directly: it is an original singleton measured nonhost clock, \(\rho\ne0,p_r\) (all roots of \(\mathcal F_0\) are nonzero), and
\[
       \mathcal R_{\rm ord}(\rho)=b_i\mathcal H'(\rho),
            \qquad h_i=\nu/\mathcal H'(\rho).
\]
Therefore its same actual ratio equation gives
\(\rho^2(\rho-p_r)b_i\mathcal H'(\rho)=-4\nu q_0(\rho)\), precisely \(M(\rho)=0\). Since all four measured roots are distinct, \(g_4\mid M\) even when \(\mathcal F_0\) shares measured roots. Dividing the polynomial identity yields
\[
               V_2\equiv-X^2(X-p_r)L(X)\mathcal E_6(X)
                                      \pmod{\mathcal F_0(X)}.        \tag{9}
\]
Consequently the coefficients of degrees three and four in the unique remainder of \(X^2(X-p_r)L\mathcal E_6\) modulo \(\mathcal F_0\) must vanish. This exact target has removed the unknown individual scores, the common \(h\)-normalization, the affine marker scale and the four measured new clock values. It is valid also when \(Bw=0\). No prior assumption of an unshared marker is used; the shared host is genuine here. Further restrictions or exact evaluation on the early six-clock forward hull are still needed to complete the case.

The attached exact scalar checker reproduces the fixed ratio-two resultant excluding the marker-zero linear fit, the relevant Hermite and tail rank/count budgets, and the little polynomial division identity establishing the scalar remainder structure. Other initial forward scalar calculations are reused by exact source pins. No native Lean theorem or unrestricted endpoint is claimed.

    sha256sum -c SHA256SUMS
    sha256sum -c PINNED.sha256
    set -o pipefail
    python -B replay.py | diff -u replay.expected.txt -
