# A repeated terminal cannot return before the third proper weighted clock

**Scope.** Consider an actual real ordinary width-20 order-14 lower-triangular tableau in the cleared non-\(C(2)\) three-mask \(f_4=4\) branch, ranks \((e_6,e_7,e_{11})=(13,14,20)\), nonzero ordinary moving coupling, invariant adjoint rank two, and a repeated exterior terminal. Let \(p\) be the other exterior row of the terminal clock \(c=1\), and \(B_t=b_s+b_p\) the actual terminal weight pool. Then:

* In reflected physical chronology, \(p\) always occurs **after** the first weighted row of the third distinct proper reflected clock, whether \(B_t\) is zero or not.
* If \(B_t=0\), \(p\) cannot precede the fifth distinct weighted proper event when the actual \((N\beta)_p=0\), where \(\beta=Ybw,\ Y=I-C,\ N\) is the reflected transpose. In this early geometry that last equality is automatic whenever the earlier weighted rows of each proper clock all have the same head; in particular it is automatic in the whole no-live-pole case.
* If \(B_t\ne0\) and \(p\) precedes the fourth event, the first proper clock must already have had a noncanceling physical mate or a weighted alternate-head singleton before \(p\). This is a literal necessary chronology, not a restriction on the numerical ordering of clocks.

No smaller tableau is built. Later repeated terminals, rank-three repeated terminals, and other width-20 families remain open here.

## 1. Both true repeats agree through grade nine

By the [terminal-repeat chronology](../dirk14-width-twenty-unmarked-three-masks-rank-two-two-reflected-repeats/README.md), the actual terminal repeat and the actual first proper repeat use all of the invariant adjoint core \(U_r\). Denote their later-minus-earlier original row differences by \(\eta_t,\eta_u\); the actual reflected \(D_3\) is a nonzero multiple of \(\eta_u\), since it is zero at the true terminal \(s\) and belongs to \(U_r\). Write \(\alpha=bw\) in reflected column notation. The [actual moving \(M_4\) line](../dirk14-width-twenty-unmarked-three-masks-live-pole-uniform-ranks/README.md) gives \(\eta_u A\in U_r+\mathbb R\alpha\). Its moving coefficient \(\lambda\) is nonzero: otherwise \(ND_3\in U_r\), and the actual second weighted proper coordinate would have a nonzero \(D_3\) or \(ND_3\), whereas \(U_r\) is supported only on the terminal and first proper classes. Its true \(s\) entry is zero. Thus
\[
 \widehat\alpha=\alpha-\alpha_s\eta_t,\qquad
 \eta_u A=L\eta_u+\lambda\widehat\alpha,\qquad
 \widehat\alpha_p=B_t w_s .
\]
Both \(\eta_u\) and \(\alpha\) are in \(M_4=\operatorname{Ann}E_9\). The outgoing relation and \(\lambda\alpha_s\ne0\) imply \(\eta_t\in M_4\) as well. Consequently the exact moving-plane bounds give \(M_4=U_r+\mathbb R\alpha\), \(M_5=U_r+\operatorname{span}(\alpha,\beta)\), \(\beta=Y\alpha\), and
\begin{equation}
                      D_4=L'\eta_u+\gamma\widehat\alpha . \tag{1}
\end{equation}
All these covectors retain the true ordinary signs. At both terminal-clock rows \(D_2=D_3=0\).

Write \(u,v,x\) for the first, second and third distinct proper weighted reflected clocks. Let \(q_u\) be the actual first weighted row at \(u\); its earlier physical mate is the other \(\eta_u\) row. Put \(a=b_{q_u}\lambda\ne0\). At the second clock's first weighted pivot the actual weighted tap from \(u\) is \(b_{q_u}\eta_u A\): if its mate has already occurred, the pair necessarily cancels (sum \(D_3\) before second); otherwise its mate cannot tap this row. A weighted alternate-head singleton at \(u\) before the second weighted proper event is impossible, since there \(D_3=b_i u^3/6\ne0\) would be outside \(\eta_u\). Thus at the true second pivot the \(u\) tap is \(a b_i w_i\), and the \(D_3,D_4\) two-clock equations yield
\begin{equation}
       a w_i=-v^3/[6u(u-v)],\qquad
       \gamma w_i=v^3(v-2u)/12,\qquad
       \gamma/a=u(u-v)(u-v/2). \tag{2}
\end{equation}

## 2. Nonzero terminal pool

Suppose \(B_t\ne0\) and \(p\) is before the third proper event. With at most two earlier weighted proper numerical labels, the original \(D_2,D_3=0\) at \(p\) force each earlier proper weighted tap to vanish (use powers one and two). Thus \(D_{4,p}=0\), forcing \(\gamma=0\) by (1); (2) gives \(v=2u\). For any earlier completed noncanceling first proper pair, summing the exact two-clock \(D_4\) identity on it now gives
\[
                     0=(\text{ordinary pair pool})\,u^3(u-2v)/12,
\]
impossible. For a weighted alternate-head singleton before the third the same equation is individual and again impossible. It follows that the original proper \(u\) tap at \(p\) is exactly \(b_{q_u}(\eta_u A)_p=aB_tw_s\), including when the pair happens to cancel. This contradicts the already established zero tap.

If instead \(p\) is after third and before fourth and the stated first-clock disturbance has not occurred, the genuine \(u\) tap has that same form at \(p\), and is \(a b_iw_i\) at the original third pivot \(x\). The probe \(X(X-v)(X-x)\) at \(p\), where \(D_4=\gamma B_tw_s\) with lower defects zero and exact primitive at 0 zero, gives \(a u(u-v)(u-x)=\gamma\). The same probe at the actual third weighted row would then have zero coefficient on \(w_i\), but its primitive there is \(x^3(2v-x)/12\). Equation (2) gives \(x=v/2\), so that primitive is nonzero. This proves the conditional fourth restriction.

## 3. Zero terminal pool: actual causal projected bands

Suppose \(B_t=0\). At every off-pole clock the ordinary weighted head pool is the nonzero effective head pool times the true moving numerator \(T\). The actual terminal is off-pole because \(L_7(1)=1\). Its zero ordinary pool forces the reflected numerator to be \(T(Y)=tY\) with \(t\ne0\), since its degree is at most one. The true effective adjoint head \(\zeta\) has nonzero pooled value on the terminal group. The actual spaces are therefore
\[
 M_4=U_r+\mathbb R\alpha,\quad M_5=U_r+\alpha\mathcal P_1(Y),\quad
 M_6=U_r+\zeta\mathcal P_3(Y),\qquad \alpha\equiv tY\zeta\pmod{U_r}.
\]
Both \(M_4,M_5\) vanish upon summing the terminal pair. Since the true \(D_2,D_3,D_4,D_5\) are zero at \(s\), they also vanish at \(p\). If \(p\) is before the fifth proper event, the weighted taps at its at most four earlier nonzero numerical clocks vanish separately by the Vandermonde equations in powers one to four. In particular every scalar reflected primitive residual \(R(P)=N(bP)-bJP\) with \(P(0)=0\) vanishes at both terminal coordinates. This claim for positive-degree polynomials uses zero weighted taps, not that the entire raw incoming columns vanish.

Project \(U_r\) causally as in the [actual reflected projection](../dirk14-width-twenty-unmarked-three-masks-singleton-rank-three-refunded/README.md): delete the earliest reflected coordinate of each repeat, adding it to its equal-clock later partner. Write \(\pi,E,Q=I-E\pi,X,B=\pi NE\) for the actual maps and \(v=\pi b,\ h=\pi\alpha\). The retained terminal partner has \(v=h=0\) there. Projected \(M_4,M_5\) are \(h\mathcal P_0,h\mathcal P_1\), respectively. The projected terminal-coordinate-zero part of \(M_6\) is \(h\mathcal P_2\), because \(\pi\zeta\) is nonzero at that coordinate and imposing zero forces the constant term of its degree-three multiplier to vanish. Summation in the quotient still measures the exact ordinary reflected scalar moments because \(U_r\) kills the sum. Every projected nonzero weighted same-head class has the original head as \(h_i/v_i\).

For \(\deg P\le m,\ P(0)=0,\ m=3,4,5\), the original scalar \(R(P)\) projects into \(h\mathcal P_{m-3}\), using the terminal-zero guarantee just paid. For \(m=3\) the projection correction \(-\pi NQ(bP)\) also lies in \(h\mathcal P_0\): \(Q(bP)\) uses only \(\eta_u\), and \(N\eta_u\in M_4\) by the true \(D_3\) line. For \(m=4,5\) the correction lies in \(h\mathcal P_1\). Marked inputs use only \(h\) for \(m=4\), and for \(m=5\) use \(h,Xh\). The first uses \(N\alpha\in M_5\). The second uses \(N\beta\in M_6\) and projects into \(h\mathcal P_2\) if \((N\beta)_p=0\). This latter equality is automatic when each preceding proper clock has one head among its earlier weighted rows: the weighted tap per clock is zero and so is its head-weighted tap.

For the scalar commutator on \(bP(Y)\), use the exact \(Y R(P)-R(XP)-R(JP)-NR(P)\) formula. For \(\deg P\le3\) its projected output lies in \(h\mathcal P_1\) with no hypothesis on \(N\beta\). For \(\deg P\le4\) it projects into \(h\mathcal P_2\) if \((N\beta)_p=0\): \(N M_5\) then has zero pooled terminal coordinate, since \(N U_r,N\alpha\subset M_5\) and \(N\beta\) is terminal-zero. The causal projection commutator corrections cost at most \(h\mathcal P_1\) on the scalar \(bP\) with \(P(0)=0\), because every \(Q\) applied to \(bP,YbP,NbP,NQbP\) uses only \(\eta_u\). In the latter two cases the first reflected row of \(N\) is zero, so the eliminated terminal pivot has zero coefficient; the earlier two have zero by anchoring. Thus all corrections lie in projections of \(N\eta_u,YN\eta_u,N^2\eta_u\), inside \(M_5\). This pays the anchored versions of the [weighted fourth-debut tests](../../lower-bounds/proof-dependencies/dirk_multigrade_confluent_cut_rank_and_weighted_reflection_20261123.md), explicitly justified below. The full tests have been paid whenever \((N\beta)_p=0\).

Suppose now \(p\) is before third but \((N\beta)_p\ne0\). Some preceding proper label must have two distinct heads with nonzero weighted taps, because both aggregate scalar taps vanish. At the second label both head classes are singleton, hence such a split survives projection before the projected third proper weighted witness. At \(u\), if its retained mate is after \(p\) in reverse, the exact \((\eta_u A)_p=0\) (zero terminal pool) and triangularity give \(A_{q_u,p}=0\). The proper pair then has no contribution and neither does the alternate singleton, since their aggregate tap is zero. Thus a nonzero contribution to \((N\beta)_p\) at \(u\) requires the mate and the distinct weighted alternate both to be before \(p\). At this proper regular pole the literal pair and alternate head pools are both nonzero. After projection both heads are therefore genuinely visible as weighted before the projected third proper weighted clock. That clock cannot occur earlier than the original third because the projection only moves a weighted contribution to an existing same-clock row later in reflected order. The visible split contradicts the first half of the next anchored argument, which needs only the already paid \(m=3,4\) and scalar \(m=5\) tests, not the exceptional marked \(m=5\) or commutator \(m=4\) tests. This excludes the remaining opposite-pool before-third case.

## 4. Anchored weighted fourth-debut argument

For completeness, the tests of the previous section only need \(P(0)=0\) in the weighted fourth-debut proof. Let \(z_1,\ldots,z_4\) be the first four distinct nonzero scalar-live projected witnesses, defined by \(v_i\ne0\). Their existence follows from positive definiteness of the exact ordinary \(x\)-weighted moments. Define \(V_t(X)=\prod_{j\le t}(X-z_j)\). At the first three witnesses the commutator on \(v X V_{t-1}\) has value \(-B_{ii}^2 v_i z_i V_{t-1}(z_i)\), since all earlier scalar samples vanish. If \(h_i=0\) it would give zero diagonal; the anchored pure scalar probe \(X V_{t-1}^2\) of degree at most five would then have zero output yet nonzero exact primitive at \(z_i\) (its real rescaled integral is strictly positive). Therefore the first three witness heads are nonzero. For the third pivot the \(m=3\) commutator on \(v X V_2\) has affine multiplier, zero at the first two witnesses, so the third pivot is explicit. If a visible head split occurs before that pivot, use the two-dimensional input space \(P\in X V_2\mathcal P_1\) with zero mark. Its \(B\)-images through the third pivot vanish, forcing \(v JP=hR\) with \(R\) affine and with \(R\) zero at the split label. Thus the map to the three values of \(JP\) has rank at most one. A nonzero kernel has \(JP=\sigma X^2 V_3\), but then \(P\) does not vanish at \(z_1,z_2\). This proves the promised contradiction from a split under the weaker paid tests.

With the full tests, the same commutator argument for \(v X V_3\) gives zero fourth diagonal. At a pivot \(t=3,4\) use anchored inputs \(vP-hq\) with \(\deg P\le t+1,\ \deg q\le t-3\), zero on the actual strict prefix; the diagonal is already zero. Charge a label in \(D\) if earlier rows exhibit a split of head-to-base ratios, a nonzero head on a zero-base row, or a nonzero head at zero clock. Require \(q\) vanish at \(D\) and pay the \(t-1\) scalar-site equations \(P(z_i)=(h_i/v_i)q(z_i)\). The space has dimension at least \(2+\max(0,t-2-|D|)\). Projection to \(P\) is injective since all relevant earlier witness heads are nonzero and \(q\) has degree at most one. Output has \(vJP=hR\) through the pivot, where \(R\) of degree at most \(t-2\) also vanishes on \(D\); the scalar output rank is at most \(\max(0,t-1-|D|)\). A nonzero kernel again has \(JP=\sigma X^2V_t\). With \(t=3\) this gives the first two head amplitudes proportional to \(z_i^2V_3'(z_i)\); with \(t=4\) interpolation of the affine \(q\) on those two rows forces its form proportional to \(X-z_4\), hence the same common amplitude formula at the third witness.

The anchored probe \(X V_2\) at the explicit third pivot has constant error multiplier. Thus \(X^{-2}J(XV_2)\) is a multiple of \(V_3'\) by interpolation at the first three distinct witnesses, and scaling \(z_3=1\) gives \(V_2=X^2-X+1/5\). The final anchored probes \(X V_3,X^2V_3\) at the explicit fourth pivot use the exact decompositions \(X^{-2}JP_i=A_iV_3'+B_iV_3\), where
\[
   A_1=(X-1)/10,\quad B_1=-1/10,\quad
   A_2=(X-1)(5X-1)/30,\quad B_2=-(5X-3)/15 .
\]
The known first three normalized amplitudes identify the appropriate affine and quadratic multipliers uniquely. At the fourth pivot the two equations then require
\[
                    V_3(B_1 A_2-B_2 A_1)(z_4)
                    = (z_4-1)^3(5z_4^2-5z_4+1)/300=0,
\]
which is impossible at a fourth distinct clock. This proves the full anchored version and shows why no nonanchored test is used.

## Replay

Both exact modes check the two-clock and three-clock terminal identities, the one-head anchored determinant and the charged-prefix dimension differences. Genuine authority is from the actual rooted rank/coupling and causal weighted premises, rather than an abstract folded method or unrestricted width exclusion.
