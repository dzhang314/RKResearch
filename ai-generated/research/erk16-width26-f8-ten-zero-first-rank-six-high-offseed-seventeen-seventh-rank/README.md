# The seventeenth-site seventh rank needs a visible nonunit extra

Use the original real strictly explicit width-26 order-sixteen chart with \(f_8=10\), zero first reverse seed, actual \(\dim L_6=6\), at least fifteen numerical quadratic-seed labels on exactly seventeen physical seed sites, and an offseed extra in \(P=E_8^\perp\). In the \(f_7=7\) chart the following are necessary:

* \(f_5=5,f_6=6\), both actual single clock steps, and a rank-three fifth uniform seed trace \(J\mathbb R[X]_{\le2}\) with \(J\) monic and \(\deg J\le3\).
* The ordinary extra is visible and seed-independent, at a nonunit clock \(\xi\). The same \(J\) has \(J(1)\ne0\).
* Either \(f_4=3,f_3=2\), with original \(F_2\) the line of a single-clock quadratic defect on a silent offseed block; or \(f_4=4\) and \(F_3\) is exactly the invariant rank-two seed-zero kernel.

The proof does not exclude either listed third/fourth grade case, seventh rank eight, or an unrestricted width-26 tableau.

## 1. Actual consecutive trace and reverse budgets

Use the [seventeenth-site cap and ninth-rank join](../erk16-width26-f8-ten-zero-first-rank-six-high-offseed-seventeen-ninth-rank/README.md). At \(f_7=7\) strict growth gives \(f_5=5,f_6=6\). Neither \(F_5\) nor \(F_6\) can be invariant, by the paid outgoing gain of three. Thus \(F_6=F_5+CF_5,\ F_7=F_6+CF_6\). The fifth uniform seed trace \(\mathcal Q\) is nonzero. Its polynomial representatives and their two true marks are separated on the \(n\ge15\) seed labels. Polynomial degree grows on each mark, whereas the full ranks grow only by one. Consequently the kernel \(K\) of seed restriction is unchanged through \(F_5,F_6,F_7\), invariant, and the polynomial ranks grow by exactly one. The one-drop polynomial argument gives
\[
                 \mathcal Q=J\mathbb R[X]_{\le q-1},
                    \quad \deg J\le6-q,\qquad\dim K=5-q .
\]
An invariant part of \(F_5\) has zero seed trace: in a nonzero polynomial trace of degree at most five, marking a maximal-degree member cannot stay in that space on at least fifteen distinct labels. Hence \(K\) is the maximal invariant part. Its grade-five gain gives \(\dim K\le3\), and the [original universal grade-four one-head theorem](../erk16-universal-grade-four-one-head/README.md#application-to-original-order-sixteen-rank-flags) excludes rank three with exactly these two actual steps. This gives \(q\ge3\).

We will use this precise right-port test. Put \(Y=I-C\) and \(y_i=1-c_i\). Suppose a nonzero scalar polynomial \(Q\), \(\deg Q\le3\), has a seed fit \(b_i y_iQ(y_i)=d_i S(y_i)\), with \(\deg S\le2\). Its actual contrast
\[
                     V_i=b_i y_iQ(y_i)-d_iS(y_i)
\]
is supported offseed. For every multiplier \(R\) of degree at most two, the scalar reflected input \(XQ(X)R(X)\) has degree at most six, and the seed partner has degree at most four. The [exact original reverse flags](../erk16-width26-f8-ten-zero-first-rank-six-clean/README.md#1-exact-minimal-reverse-flags-and-the-original-terminal) give \(L_6=D_6\), \(ND_5\subset D_6\). Thus both discrepancy and seed advance vanish offseed and
\[
    (N(R(Y)\mathbf V))_i
           =b_i\int_0^{y_i}XQ(X)R(X)\,dX \qquad (d_i=0).
\]
The contrast has at least two distinct nonzero clocks: if its numerical hull \(B\) had degree at most one, the true scalar and signed moments tested with \(QB^2\) would give zero for the strictly positive integral of \(XQ(X)^2B(X)^2\). Here ordinary degree is at most nine and signed degree at most seven. At the last physical contrast row all later contributions vanish, giving three integrals with \(R=1,X,X^2\). At the next distinct contrast clock, use \(R=X-a,X(X-a)\) where \(a\) is the last clock; these kill all intervening repeats of \(a\). We have divided only by the actual nonzero output weights and the nonzero distinct abscissa scale. These are precisely the [paid cubic veto](../erk16-paid-physical-weak-ingress/README.md#4-the-cubic-gate-and-the-remaining-forward-replacements), so such a pair \(Q,S\) is impossible.

## 2. Apply the right-port test to the ordinary fit

In the invisible or purely offseed extra cases, the ordinary seed fit of \(J\) is \(b_iJ(c_i)=d_iP_J(c_i)\), and comparing the \(q+1\) true marks through \(F_7\) gives \(\deg P_J\le4-q\). In the invisible case these marks remain invisible because they are actual marks of a realizing \(F_5\) vector and their ordinary fit is zero offseed. In the purely offseed case the extra has no seed part. Since \(q\ge3\), use \(Q(Y)=J(1-Y)\) and \(S(Y)=Y P_J(1-Y)\) in the right test.

In the remaining visible seed-independent case the actual extra \(\mathbf h\) is supported offseed only at \(\xi\), and \((C-\xi I)\mathbf h=\mathbf d B(\mathbf c)\) with \(\deg B\le6\). This follows by comparing the actual fits of one visible sixth vector and its mark through the ordinary \(P\)-fit. The ordinary coefficient of that extra scales by \(\xi\) on any true mark. For the realization of \(J\), multiply its fit by \(X-\xi\). Comparing its top \(JX^{q+1}\) true mark gives
\[
        b_i(c_i-\xi)J(c_i)=d_i S_0(c_i)\quad\text{onseed},
                            \qquad \deg S_0\le5-q .
\]
In detail, if the unmarked fit is \(\mathbf d P_0+\alpha\mathbf h\), its masked partner is \(S_0=(X-\xi)P_0+\alpha B\). The marked partner is precisely \(X^jS_0\) by equality on the actual seed labels through degrees at most twelve, and each marked partner has degree at most six. This is the claimed bound at \(j=q+1\).

For \(q\ge4\) take \(Q(Y)=(1-Y-\xi)J(1-Y)\), \(S(Y)=Y S_0(1-Y)\); their degree bounds meet the right test. Therefore \(q=3\) and \(\deg S_0\le2\). If \(\xi=1\), the masked input already equals \(-YJ(1-Y)\); use \(Q(Y)=J(1-Y), S(Y)=-S_0(1-Y)\) with no additional mark. If \(J(1)=0\), the same masked input is divisible by \(Y\) even at \(\xi\ne1\), so again it directly gives a degree-at-most-three \(Q\) and degree-at-most-two partner \(S\). Both are impossible. Thus \(\xi\ne1,J(1)\ne0\). The literal terminal is now a true nonzero-weight numerical unit on which the unmarked \((X-\xi)J\) is nonzero; it must not be removed from future unweighted contrast chronologies.

## 3. The third grade cannot lift the generator when the fourth is full

Assume \(f_4=4\) and \(F_3\) has nonzero seed trace. The true lower marks into \(F_5\) show that the \(F_4\) seed trace is within \(J\mathbb R[X]_{\le1}\) and the \(F_3\) trace within \(\mathbb R J\). Thus all of \(K\) is in \(F_4\), and there is an actual \(\mathbf w\in F_3\) realizing \(J\). The genuine flag from \(F_5\) through \(F_7\) is
\[
                 F_j=K+\mathbf w\mathbb R[X]_{\le j-3}(\mathbf c).
\]
Indeed the true first marks have the required seed values, and when one lies in the seed trace already available at a grade, its difference from a true realization is in the unchanged kernel \(K\).

The actual products \(\mathbf w\odot K\subseteq F_7\) have zero seed trace, so they lie in \(K\). Furthermore \(\mathbf w^{\odot2}\in F_6\). Its seed trace \(J^2\) matches \(J\) times the multiplier \(J\) of degree at most three, so
\(\mathbf w^{\odot2}-J(C)\mathbf w\in K\).
The space \(K\) is invariant under both diagonal operators \(C\) and \(\operatorname{diag}(\mathbf w)\). Decompose it by joint clock and \(\mathbf w\)-value using the actual spectral projectors (finite polynomial interpolation), and take causal quotient reads \(\Phi\) within these joint blocks using distinct rightmost physical pivots. Use the right-inverse section \(S\) supported on those pivots, so \(\Phi A S\) is strictly lower triangular. For a block with common values \(x,w_0\), the read of \(\mathbf w\) equals \(w_0\) times the read of \(\mathbf1\). If \(w_0(w_0-J(x))\ne0\), restriction of the displayed residual to this joint block puts its constant indicator in \(K\). Hence both reads vanish. Consequently, writing \(\lambda=\Phi\mathbf1\), \(g=\Phi\mathbf w\), every reduced row satisfies \(g_i=0\) or \(g_i=\lambda_i J(x_i)\). This does not assume that \(K\) itself is an indicator-block algebra.

There are at least five distinct living offseed clocks. The [corrected Gram identity](../erk16-width26-f8-ten-zero-first-rank-six-high-offseed/README.md#2-two-gram-bounds-at-the-actual-physical-width) on the genuine five-dimensional \(J\mathbb R[X]_{\le4}\) makes evaluation injective away from \(\xi\) on the kernel of the evaluation at \(\xi\). This costs at most one input dimension and \(\xi\) itself is an actual live offseed clock. As \(K\) vanishes pointwise on all live offseed rows in this seed-independent chart, keep their individual reads in the quotient. Outside \(\xi\) all of those reads have \(g_i=0,\lambda_i=1\), because their ordinary weighted fit is supported there only at \(\xi\). Thus at least two distinct nonzero clean clocks are earned.

At any reduced row with \(g_i=0\), the actual forward discrepancies through degree six vanish after projection, as does the section correction (its source is \(K\subset F_4\), so its advance is in \(F_5\)). The four actual advances of \(C^s\mathbf w\), \(0\le s\le3\), also vanish there, by their grades through seven. Subtract those advances from the true scalar primitive for \(J(X)X^s\). At every earlier reduced row with \(g_j\ne0\), its scalar input cancels because \(g_j=\lambda_jJ(x_j)\). This is the [clean-row identity](../erk16-low-label-forward-grade3-two-invariant-exclusion/README.md#2-an-exact-scalar-identity-on-the-clean-rows) with \(P=J\). At the first clean \(a\ne0\) with \(\lambda_a\ne0\), the multipliers \(X,X^2,X^3\) give three vanishing forward primitives. At the next such \(b\notin\{0,a\}\), \(X(X-a),X^2(X-a)\) give two. The same cubic calculation as in Section 1 is a contradiction.

Thus if \(f_4=4\), the entire \(F_3\) is seed-zero, and \(f_3\ge2=\dim K\) gives \(F_3=K\). If \(f_4=3\), then \(f_3=2\) and \(F_3\) has a nonzero seed trace; otherwise \(F_3=K\) would have the invariant grade-three gain two into \(F_4\). The three actual marks from \(F_2\) into \(F_5\) make \(F_2\) seed-zero. Therefore \(F_2=F_3\cap K\) has rank one and is invariant, as its first mark lies in that line. Its genuine nonzero quadratic defect appears at the first physical nonzero scalar clock, so the line is supported on that one nonzero clock, only on silent offseed sites of \(K\). This last case has an actual \(F_3\) lift of \(J\), but the argument above cannot assume all of \(K\) already belongs to \(F_4\).
