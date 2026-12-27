# Nine clocks: an actual cubic-square pool leak pins both endpoints

**Scope/result.** Consider a real ordinary order-fourteen DIRK tableau of width twenty with exactly nine numerical abscissae. Suppose the original actual cubic \(d=AC^2\mathbf1-C^3\mathbf1/3\) has a genuinely nonzero **quadratic output pool** \(\sum_{i:c_i=t}b_i d_i^2\) at some clock. Then every output weight is nonzero. Each numerical clock has precisely two nonliteral physical rows, both having nonzero unequal cubic reads; the only other two rows are the literal \(0,1\) endpoints, whose cubic reads vanish. The individual literal weights are both \(1/56\); the other seven numerical labels avoid the six proper Lobatto roots. There are exactly one or two negative *sums of the two active weights at a clock*, and exactly five, six or seven individually negative weights. The actual forward and reflected fifths are cyclic of rank three. This is a necessary mask only, not an exclusion of this mask, a general \(F_6\) visibility assumption, or a nine-abscissa closure. No new arithmetic.

Write \(\Lambda\) for the nine numerical clocks, \(P_\Lambda=\prod_{t\in\Lambda}(X-t)\), and \(\mu_j(t)=\sum_{c_i=t}b_i d_i^j\). Here \(0,1\in\Lambda\) by the tight word borders. The literal origin is pure-zero and the literal terminal cube vanishes by its actual grade-seven axis and the true rooted cubic pairing. No assertion about a repeated numerical endpoint is made at this step. The first moment \(\mu_1\) vanishes individually by the grade-three rooted column and nine scalar moments. The grade-six column \(d^{\odot2}\) pays eight moments, hence
\[
                 \mu_2(t)=\frac{\rho}{P_\Lambda'(t)},\qquad \rho\ne0 .
\]
Thus each clock has at least two true live nonzero \(d\)-reads (an isolated nonzero read violates \(\mu_1(t)=0\)). Both literal endpoint rows are additional to these eighteen physical rows. Width twenty gives exactly the stated pair inventory. Denote the two nonzero cube levels of the pair by \(u_t,w_t\) and the sum of its two actual nonzero individual weights by \(\beta_t\). Equal levels would give zero square pool, so \(u_t\ne w_t\). Put \(\Sigma_t=u_t+w_t,\ \Pi_t=u_tw_t\). The quadratic relation on these two actual levels gives
\[
       -\beta_t\Pi_t=\mu_2(t),\qquad
       \mu_3(t)=\Sigma_t\mu_2(t),\qquad
       \mu_4(t)=(\Sigma_t^2-\Pi_t)\mu_2(t).
\]
In particular \(\beta_t,\Pi_t\) are nonzero on every label, even when the full scalar pool at an endpoint happens to cancel.

The true grade-nine \(d^{\odot3}\) has five paid scalar moments, so the actual \(\Sigma_t\) interpolate in degree at most three. The true grade-twelve \(d^{\odot4}\) has two paid moments, so the actual \(\Sigma_t^2-\Pi_t\) interpolate in degree at most six. These are genuine original rooted powers. Both conclusions use the ordinary Lagrange cofactor kernel on nine distinct points: if the moments of \(R(t)/P_\Lambda'(t)\) vanish from powers zero through \(s\), its interpolant has degree at most \(7-s\), by inclusion and equal dimensions. Thus the actual products \(\Pi_t\) have an interpolant \(\Pi\) of degree at most six.

For any \(\deg q\le7\), quadrature exactness for \(\Pi q\) and the root-plane identity \(\beta_t\Pi(t)=-\rho/P_\Lambda'(t)\) give
\[
 \int_0^1 \Pi(x)q(x)\,dx =
          b_1\Pi(0)q(0)+b_{20}\Pi(1)q(1).
\]
Indeed the nine active-pair contributions sum to zero by the scalar cofactor for degrees at most seven; the only other physical contributors are the two literal rows. Inserting \(q=X(1-X)Q\), \(\deg Q\le5\), identifies \(\Pi=\eta D_6\) with \(\eta\ne0\), where \(D_6\) is the degree-six shifted Jacobi polynomial for \(X(1-X)\), normalized to one at both endpoints. Uniqueness uses the definite real Gram on \((0,1)\); it does not assume that physical nodes already lie in that interval. With shifted Legendre \(L_7(1)=1\), \(D_6=L_7'/56\). Thus the choices \(1,X\) give \(b_1=b_{20}=1/56\) using \(\int D_6=1/28,\ \int X D_6=1/56\). Both endpoint weights are genuinely nonzero, so all twenty weights are live. No actual abscissa can be a proper root of \(D_6\), since all \(\Pi_t\ne0\).

**Exact sign counts.** Let \(S\) be the six proper Lobatto roots and \(\omega_s^{\rm Lob}>0\) their standard eight-point Lobatto weights. Subtract this degree-thirteen Lobatto quadrature from the actual one. Since the literal endpoint weights agree and \(S\cap\Lambda=\varnothing\), the result is an order-thirteen signed annihilator on the **fifteen distinct real points** \(\Lambda\cup S\), with weights \(\beta_t\) on \(\Lambda\) and \(-\omega_s^{\rm Lob}\) on \(S\). All entries are nonzero; the fourteen moments give a one-dimensional space, with the alternating Lagrange cofactor signs in sorted numerical order. Of its seven or eight negative entries precisely six are on \(S\), so the number \(n^-_\beta\) of negative active-pair sums is one or two. More precisely this number is \(1+\mathbf1_{\{\rho/\eta>0\}}\): for the monic fifteen-node hull the cofactor's scalar factor is \(-\rho/(\eta\,\mathrm{lc}(D_6))\), seen by evaluating its derivatives at the \(\Lambda\)-nodes. A negative such factor gives eight instead of seven negative entries. The nine nonzero \(\mu_2\) values alternate, with \(n^-_{\mu_2}=4+\mathbf1_{\{\rho<0\}}\). For each pair, \(\Pi_t>0\) means opposite individual weight signs by its zero first moment; \(\Pi_t<0\) means equal signs, equal to that of \(\beta_t\), and then \(\mu_2(t)\) has that sign as well. Checking these two cases, the number of negative individual weights in the pair is exactly \(\mathbf1_{\{\mu_2(t)<0\}}+\mathbf1_{\{\beta_t<0\}}\). Both literal weights are positive, so the full negative count is
\[
           n^-=5+\mathbf1_{\{\rho<0\}}+\mathbf1_{\{\rho/\eta>0\}}\in\{5,6,7\}.
\]

**Abscissae between the Lobatto roots.** Each of the five gaps between
consecutive proper Lobatto roots contains an odd number of actual
abscissae: the two Lobatto weights have the same negative sign in the
alternating difference. Thus either each gap contains one actual
abscissa and the other two nonendpoint abscissae lie outside these
gaps, or one gap contains three and each of the other four gaps
contains one. In the latter case the middle abscissa of the triple
is the only negative active pair sum.

**Low flags in both directions.** The true \(d\mathcal P_3(C)\) has rank four, and its image has zero local pools, so the leaking \(d^{\odot2}\) adds an independent sixth. Thus \(F_6^+=d\mathcal P_3+\mathbb R d^{\odot2}\). In the true fifth advance, a component of \(d^2\) must vanish: separate \(d,d^2\) on the two physical nonzero unequal cube values at each of the nine clocks, and a scalar coefficient cannot equal its clock multiple at all of them. The remaining degree-three multiplier is at most quadratic by that same true advance. Hence the actual fifth/fourth are \(d\mathcal P_2,d\mathcal P_1\). Since \(B\) is invertible, the \(6+7\) rooted pairing and tight ranks give \(BF_6^+=F_6^-\), and the genuine \(3+10\) pairing gives \(Bd\in\mathbb R v\setminus\{0\}\). The same clock comparison makes the reflected fifth and fourth cyclic of ranks three and two, with both true cubics supported at all nine labels.

Separate simple observation, valid without this leak: at nine labels every genuine \(F_5^+\) has zero local weighted pools. If \(f_5^+=4\), the true \(F_6^+=F_5^++CF_5^+\) by the degree-five invariant guard, so every sixth pool vanishes. The same conclusion holds if either endpoint has no live site other than possible literal one: its true sixth read is zero at the literal endpoint, and a single zero pool kills the one-dimensional nine-clock cofactor. These are pool statements only, not pointwise sixth silence or an exclusion of the nonleaking branch.


## Nine clocks with zero cubic-square pools: a physical census and a common seventh seam

**Scope.** Real ordinary order fourteen, lower triangular, twenty actual stages and exactly nine numerical abscissae \(\Lambda\). Use the genuine forward cubic \(d=\Delta X^2\), the original \(B=\operatorname{diag}(b)\), \(\mu_w(x)=\sum_{c_i=x}b_iw_i\) and \(\beta_x=\mu_{\mathbf1}(x)\). The two literal endpoints \(1,20\) have abscissae \(0,1\); their actual forward sixth reads vanish. Write \(m\) for the number of labels with an **individually weighted**, nonzero actual cubic read, and \(k\) for the number of labels with any such cubic read, including dead sites. Assume \(\mu_{d^{\odot2}}=0\) for the physical census. This is a necessary reduction, not an exclusion of nine clocks. The all-live seventh seam below does not require this zero-square assumption.

### The exact six-block extreme

Let \(q=\#\{x:\beta_x\ne0\}\). Squaring a hull of at most six nonzero pools proves \(q\ge7\) by quadrature through degree 13. If \(q=7\), its monic hull is orthogonal to \(\mathcal P_6\), hence shifted Legendre with seven proper nodes. Thus both endpoint pools then vanish. If \(q=8\) and the unique zero pool is a proper \(\tau\), both endpoints have nonzero pool. The six other proper nodes \(S\) are the roots of \(D=L_7'/56\) by orthogonality against \(X(1-X)\mathcal P_5\); the eight nonzero pools are the usual Lobatto weights, in particular \(1/56\) at each endpoint.

Every true fifth has separately zero weighted pools, from the nine actual scalar moments with grades \(5+j\le13\). In particular \(\mu_d=0\). A live-active fibre with only two actual nonzero weighted cubes has equal cubes and opposite nonzero weights by its first and second cube moments. If the fibre has a nonzero pool it therefore needs at least three physical rows. An active endpoint fibre also has at least three, because its literal stage is cube-zero. Relative to the nine compulsory rows, live-active labels cost two extra each, except a zero-pool proper label can cost only one. For \(q=7,9\) there is no such exception; for \(q=8\) there is at most one. With eleven extras, \(m\le5\) except exactly \(m=6,q=8\) with one live-active proper zero pool \(\tau\). Equality means the two physical \(\tau\) copies are the equal cancelling pair, the other five active Lobatto fibres are triples, and the remaining three Lobatto fibres are inactive singletons. Every physical weight is nonzero: in a nonzero-pool active triple two active live sites leave a necessary live cube-zero site, or all three sites are active live.

The original \(d^{\odot3}\) pays five pool moments (\(9+j\le13\), \(j\le4\)). Its \(\tau\)-pool is already zero, so each of the other five active pools is zero as well. In an active triple, three distinct nonzero cubes would give an invertible \((d_i^j)_{j=1,2,3}\); with only one or two distinct nonzero values, their separate net weights are zero by the same moments. A nonzero scalar pool thus requires a cube-zero site. Each triple has exactly one such original site of weight \(\beta_x>0\) and two equal nonzero cube reads with opposite nonzero weights. The exact sign census is fourteen positive and six negative physical weights.

Let \(D_a\) be the six active labels and \(V=\bigoplus_{x\in D_a}\mathbb R d_x=d\mathcal P_5\). Uniformity puts the genuine rooted \(d^{\odot2}\) in \(V\). If \(F_6^+\subset V\), its first genuine clock enlargement would be invariant (unchanged or filling invariant \(V\)) inside \(F_7^+\), contrary to the actual \(j=6,r=3\) guard. Consequently \(F_6^+\cap V=d\mathcal P_3\), so \(d^{\odot2}=h(C)d\) for \(h\in\mathcal P_3\), nonzero at all six active labels.

Some genuine sixth \(f\) must leak. Otherwise the mixed pools \(\lambda_x=\sum_{c_i=x} b_i d_i f_i\) for any \(f\in F_6^+\) have five zero moments at the six active labels (\(6+3+j\le13\)); \(\lambda_\tau=h(\tau)\mu_f(\tau)=0\) because there is no clean \(\tau\)-mate. They are thus all zero. This would make \(f\) equal on every cancelling pair, and zero at every clean weighted mate by the assumed zero scalar means. It gives \(F_6^+\subset V\), already forbidden.

Choose such an \(f\); \(\mu_f(x)=\theta/P_\Lambda'(x)\) on all nine labels by its eight actual scalar moments; \(\theta\ne0\). Both endpoint triples must be active (the literal alone cannot leak). Thus the inactive singleton set \(I=\Lambda\setminus D_a\) consists of three proper Lobatto roots. The mixed pools are \(\lambda_x=\nu/P_{D_a}'(x)\), where \(\nu\ne0\) from the \(\tau\) read. At each of \(0,1,\tau\) one has \(\lambda_x=h(x)\mu_f(x)\): the clean literal endpoint has zero true sixth read, and \(\tau\) has no clean mate. Thus, for \(\kappa=\nu/\theta\ne0\),
\[
                 h(X)=\kappa P_I(X)+\gamma X(X-1)(X-\tau).
\]
Here each \(P_J=\prod_{x\in J}(X-x)\) is monic. Both literal individual weights are \(1/56\), because they are the sole clean mate of their Lobatto pool.

### Actual independent sixth leakage at smaller live support

In either orientation a true fifth has zero scalar pools at all nine labels. If its rank were four, its first clock enlargement is the entire sixth: a rank-four invariant fifth would violate the \(j=5,r=2\) invariant-enlargement guard. Hence any genuine sixth pool leak forces fifth rank three. When \(k\ge4\), the forward fifth and fourth are \(d\mathcal P_2,d\mathcal P_1\); the sixth zero-pool kernel is the four-dimensional \(d\mathcal P_3\). The assumption \(\mu_{d^{\odot2}}=0\) gives \(d^{\odot2}=h(C)d\) and equal nonzero original cubes at each fibre, without using any reflected square.

If \(m\le5\), the same five mixed moments separate all weighted-active labels, giving \(\lambda_x=0\) for every \(x\). On an active fibre all its nonzero cubes have common value \(h(x)\ne0\); its contribution to the \(f\)-pool must therefore be zero. The nonzero cofactor \(\mu_f(x)\) at **each of nine** clocks must be supplied by a true cube-zero, individually weighted \(f\)-read there. Both literal endpoint stages have \(f=0\); they are two additional physical sites. Each of the \(m\) weighted-active labels needs two other active live sites and each of \(k-m\) additional active labels one active dead site. Thus \(11+k+m\le20\), in particular \(m=5\) is impossible. More precisely, add one for each zero-pool proper label and each zero-pool endpoint whose literal stage is dead: its cube-zero pool itself is zero (the uniform active group has zero net weight), so two live cube-zero rows are needed there. This gives \(k+m+r\le9\) for this exactly stated \(r\). The \(k\le3\) and fully sixth-pool-zero branches are not claimed by this debit.

### A common seventh seam whenever the all-live first clock enlargement has rank seven

Now just assume all twenty weights nonzero, not zero square pools. Normalize the genuine reflected word spaces by \(B^{-1}\) in original physical coordinates. At the actual rooted tight seam \(BF_6^+=F_6^-\); affine reversal of clock yields the same normalized \(E_6^-=E_6^+=U\). Put \(K=U^{\perp_B}\), rank eight. Both actual sevenths lie in \(K\) by the word pairings. They are exactly the two hyperplanes given by their respective literal-origin reads (physical row 1 or 20). Each endpoint functional on \(K\) is nonzero: otherwise its lone axis lies in \(U\); pair the actual degree-at-most-six scalar model of that axis against \(L_7\) to contradict the nonzero endpoint weight. In each such model computation the original sixth pures annihilate all seven powers by \(6+7\), and scalar quadrature is exact through degree thirteen.

The common subspace \(F_6^++CF_6^+\) lies in these two hyperplanes. If it has rank seven, the hyperplanes coincide. Thus a nonzero \(\alpha e_1+\beta e_{20}\in U\) exists (absorbing the nonzero individual endpoint weights in the two coefficients). Testing its model against \(L_7\) gives \(\alpha b_1=\beta b_{20}=t\). Testing all degrees through six and integrating \(L_7'/56\) by parts gives its unique model \(56tD\). Actual sixth pures vanish at both literal endpoints, and \(D(0)=D(1)=1\). Hence \(\alpha=\beta=56t\), \(b_1=b_{20}=1/56\), and
\[
                   e_1+e_{20}-D(C)\mathbf1\in F_6^+.
\]
Both literal endpoints are now silent through the seventh in the actual normalized word flags. In the original forward flag this is also true of the rooted seventh by the tight borderline equality. Whenever \(k\ge5\) and a genuine sixth pool leaks at nine labels, rank seven follows immediately: \(d\mathcal P_4\) has rank five and zero pools; \(f,Cf\) have independent cofactor and linear-cofactor pool profiles. This applies, in particular, to the six-block extreme above and to the separately established actual cubic-square leak.

### The extreme's genuine exterior copies straddle the head cuts

In the six-block extreme both fifths have rank three by their scalar pools and the exact \(B\)-seam. Normalize the reflected seed by \(B^{-1}\); thus every original stage is seeded, and the constant seed is exactly one. Its normalized true cubic \(d^-\) and each of its first three clock shifts lie in the common sixth zero-pool kernel \(d\mathcal P_3(C)\). Write \(d^-=d\,q_3(C)\). If \(q_3\) has positive degree \(a\le3\), multiplying by \(C^{4-a}\) (a genuine linear combination of at most three reflected advances) gives exact degree four on the six distinct active labels, which cannot agree with a cubic there. Therefore \(d^-\) is a nonzero constant multiple of \(d\). Both directions have the same fixed-clock uniform per-fibre cubic law after scaling and replacing \(X\) by \(1-X\) in reflection; this is just a numerical relation of original rows, not a reflected rooted product.

If \(\tau\) were absent from the first six physical rows in either orientation, every local clock used there would be in the pinned \(0,S,1\) set. The existing unit-aware first-five ingress (DIRK14-ONE-EXTERIOR.md, “Actual seeded unit in the forward first-five argument,” up to its first-five conclusion) applies to this actual cut: it uses the literal seeded zero, actual first two nonzero distinct seeds, true cyclic fourth/fifth and uniform nonzero reads with a cubic profile. It allows a genuinely seeded unit and numerical-zero copies; the after-two active-zero check uses its actual next row within this six-row cut. No later weighted read, dense fifth, monomial veto or reflected root is consumed. This would give five distinct nonzero active labels before any \(\tau\), but only four such labels exist off \(\tau\) (the nonzero endpoint and three proper actives in either direction). Thus one actual \(\tau\) lies at physical 2–6, the other at physical 15–19. This is a necessary chronology only.

## Nine clocks: five cubic blocks cannot have all sixth pools zero

**Result.** No real ordinary order-fourteen, twenty-stage DIRK tableau has all twenty individual weights nonzero, exactly nine numerical abscissae, exactly five nonzero clock blocks of its original true cubic \(d=\Delta X^2\), and zero weighted pool for every genuine sixth at every clock. No sign pattern, uniform cube relation, or pinned head is assumed. This does not remove fewer cubic blocks or an independent sixth-pool leak.

Use the tight ordinary width-twenty word bands, \(\dim F_6^+=5,\dim F_7^+=7\), and the [grade-six invariant-enlargement veto](DIRK14-DEAD-WEIGHT-CLOCK-COUNTS.md) (§3): with this gain of two, **no** clock-invariant \(K\) can satisfy \(F_6^+\subseteq K\subseteq F_7^+\), including equality at either end. Write \(B=\operatorname{diag}(b)\), \(\Lambda\) for the nine labels, and \(W\) for the vectors whose nine weighted clock totals are zero. \(W\) is \(C\)-invariant of dimension \(20-9=11\), since every fibre is live and the nine nonzero total functionals have disjoint physical supports. The hypothesis puts \(F_6^+\subset W\).

For each of the five active labels \(x\), let \(d_x\) be the actual restriction of \(d\) to that fibre, extended by zero. The five paid mixed moments \(6+3+j\le13\), \(0\le j\le4\), separate \(\langle u,d_x\rangle_B=0\) for every \(u\in F_6^+\). On \(W\) the \(x\)-test is nonzero unless \(d_x\) is constant on its own fibre: the local mean-zero hyperplane has exactly the one-dimensional annihilator of the clock constant for the nondegenerate local \(B\)-pairing. A constant active fibre has nonzero cubic value, and therefore zero scalar weight pool by the separately paid cubic mean. It cannot contain either literal endpoint (their genuine cubic reads are zero).

There is at most one zero-pool **proper** label. Indeed at least seven scalar weight pools are nonzero, by testing the square of a hull of any at most six nonzero pools against real quadrature. If there are exactly seven, their monic degree-seven hull is orthogonal to \(\mathcal P_6\), hence the shifted Legendre hull, with only proper roots; the two zero pools are then exactly the endpoint labels. With eight nonzero pools at most one is zero, and with nine none. Thus at least four of the above local \(d_x\) functionals act nontrivially on \(W\), independently because they act on different clock blocks. Their invariant common kernel \(H\subset W\) has dimension at most seven and contains the true \(F_6^+\).

Finally \(U=F_6^+ + C F_6^+\subseteq F_7^+\) contains the genuine five-dimensional invariant space \(D_0=d\mathcal P_4(C)=\bigoplus_x\mathbb R d_x\). The sixth cannot equal \(D_0\) by the actual veto. Pick \(f\in F_6^+\setminus D_0\); if \(\dim U=6\), then \(U=D_0+\mathbb R f\) is itself invariant, since \(CD_0\subset D_0\) and \(Cf\in U\). This too violates the veto, so \(\dim U=7\). But \(U\subseteq H\) because \(H\) is invariant and contains the sixth. It follows that \(H=U\) is precisely a forbidden invariant enlargement. All pairings are original; neither a reflected rooted product nor a new exact computation is used.

## Two nine-clock carriers have one full numerical flag

**Result.** In the real ordinary order-fourteen, twenty-stage DIRK case, assume exactly nine numerical abscissae, all twenty individual weights nonzero, a genuine sixth with a nonzero weighted clock pool, and at least five actual cubic support labels. The forward rooted and both oriented word flags, normalized on the reflected side, have identical numerical stage spaces through grade thirteen. This is a necessary structural consequence, not a width exclusion. Once the numerical equalities are proved, the [separate numerical-flag transfer](RK-ROOTED-REFLECTION-FROM-NUMERICAL-FILTRATIONS.md) earns normalized reflected ordinary order fourteen, including the bounded-grade two-primitive variant. There is no new modular check and no premise of reflected ordinary order.

**Providers.** The cubic-square leak census and the zero-square-pool census above give the following precise alternatives. Write \(d=\Delta X^2\), \(B=\operatorname{diag}(b)\), and let \(f\) be the indicated genuine sixth. The actual original \(C\) is used in both descriptions.

* If the square itself has a nonzero pool, take \(f=d^{\odot2}\). All nine fibres have two unequal nonzero original cubic reads; the two literal endpoints have an additional actual zero cube read. With \(\Sigma\in\mathcal P_3\) the active cube sum and \(\Pi=\eta D\), \(\eta\ne0\), the active cube product,
  \[
      f=\Sigma(C)d-\Pi(C)\mathbf1+\eta(e_1+e_{20}).
  \]
  Here \(D=L_7'/56\), with \(D(0)=D(1)=1\). The formula includes the literal endpoints by direct evaluation.
* Otherwise the live-active and global-active counts coincide. The measured-support debit excludes five; the exact higher census gives six. Take any genuinely pool-leaking \(f\in F_6^+\). On each of the six active fibres the two original nonzero cubes are equal and their two weights are opposite. The proper zero-pool exterior \(\tau\) has just these two copies. Every other active fibre also has an actual cube-zero mate. The mixed pool \(\sum_{c_i=x}b_i d_i f_i\) is nonzero at each of the six active clocks by the six-site cofactor. Therefore the two actual \(f\)-reads on each equal-cube pair are distinct. The remaining three fibres are inactive singletons.

No source for an ordinary *reflected* product is used in either alternative. The exact original rooted pairing gives \(BF_6^+=F_6^-\). View reflection in original physical coordinates, normalize by \(B^{-1}\), and use \(Y=I-C\) for the reflected numerical clock. The genuine eighth scalar moment cuts out the same rank-four zero-pool kernel in either sixth, namely \(d\mathcal P_3(C)\). Both fifths have rank three: if one had rank four, its whole first clock advance would fill its sixth by the \(j=5,r=2\) guard, allowing no sixth pool leak. The actual normalized reflected cubic and its three clock advances lie in the common zero-pool kernel. If the cubic equals \(d\,q(C)\), \(\deg q=a>0\), then multiplying by \(C^{4-a}\) gives a degree-four polynomial agreeing with a cubic at at least five actual distinct active clocks, a contradiction. Thus the two true cubics are nonzero proportional columns. Both fourths/fifths are, respectively, \(d\mathcal P_1,d\mathcal P_2\); the first enlargement of the common sixth is \(d\mathcal P_4+f\mathcal P_1\) of rank seven by the pooled and null ranks. It is the common actual seventh pure space by the tight rank. Literal endpoint silence through seventh here is also consistent with the separate common-seam argument.

### Exact high numerical ranks, including the original rooted flag

Let \(\mathcal W_j\) be the actual subspace
\[
      \mathcal P_j(C)\mathbf1+d\mathcal P_{j-3}(C)+f\mathcal P_{j-6}(C)
\]
with negative subscripts omitted. Both true word flags contain \(\mathcal W_j\) by their **actual** cubic, sixth and clock advances. Up through seven the exact ranks and already proved bands give equality, normalized in reflection. All original rooted spaces agree there: grades six and seven by the tight-cuts theorem, grades at most five by expanding products into scalar profiles and pure terms, since two genuine pure inputs would cost at least \(3+3\).

For \(8\le j\le11\), the scalar span is the entire nine-dimensional clock-constant space, with no assertion that a high-degree scalar *model* is unique.

* For the leaking-square bank, \(d\mathcal P_{j-3}\) adds \(j-2\) independent actual directions modulo that scalar span: on every fibre the two active cube values differ, and \(j-3\le8\). The \(f\)-bank adds exactly two more directions. If \(q\in\mathcal P_{j-6}\) vanishes at \(0,1\), the displayed square identity puts \(fq(C)\) into the scalar-plus-cubic bank because \(\deg(\Sigma q)\le j-3\). Conversely, on each literal endpoint's fibre the three cube values are distinct, so \(q(x)d_i^2\) is affine in those three values only if \(q(x)=0\). Both endpoint values of \(q\) can be prescribed independently. The rank is \(9+(j-2)+2=j+9\).
* For the zero-square-pool bank, \(d\mathcal P_{j-3}\) is the full span of the six local active axes. Its intersection with the scalar space is exactly the \(\tau\)-indicator (only that active fibre has no cube-zero mate). The scalar-plus-cubic bank has rank fourteen. A nonzero \(fq(C)\) cannot lie there: it would have equal values on both members of every equal-cube pair, forcing \(q\) zero at all six active labels; its degree \(j-6\le5\). The new rank is \(14+(j-5)=j+9\).

The paid opposite pure spaces at grades \(13-j=5,4,3,2\) have ranks \(3,2,1,0\) in both word orientations, so the corresponding actual numerical upper bounds are \(17,18,19,20\). These upper bounds apply also to the **original rooted** flag, since the ordinary forward profiles pair with the genuine opposite word pures. Thus every indicated numerical space equals \(\mathcal W_j\); from grade eleven onward all are full. This proves numerical equality of the original rooted and normalized reflected word flags through grade thirteen without identifying high formal model kernels.


## A nine-clock cubic-square leak needs eight zero diagonals

**Written result.** A real ordinary order-fourteen DIRK tableau of width twenty and exactly nine numerical abscissae whose true original cubic \(d=\Delta X^2\) has a nonzero weighted square pool at a clock has **at least eight zero primitive diagonals**. In fact neither of its anchored fifth commutator-kernel pivot sets can be a singleton, at any zero count. This strengthens the exact-six cubic-mark consequence in this specific carrier; it does not exclude nine abscissae or width twenty. The new argument is written, with only ten rational sign tests displayed below.

Use the square-leak census and common low flags above. Every weight is nonzero. Each of the nine numerical clocks has two nonliteral physical reads with unequal nonzero values of \(d\). The only other sites are the literal endpoints, with \(d=0\). On the active pair at \(x\), the two values solve
\[
d_i^2-\Sigma(x)d_i+\Pi(x)=0,\qquad
\deg\Sigma\le3,\quad \Pi=\eta D,\quad \eta\ne0,\quad D=L_7'/56,\quad D(0)=D(1)=1 .
\]
The fourth and fifth pure spaces are \(d\mathcal P_1,d\mathcal P_2\), and the sixth is \(d\mathcal P_3+\mathbb R d^2\). The normalized reflected spaces through six and their scalar models agree in the forward variable \(X\): the numeric spaces are the common low flags, and the models are unique by the paid low moment Gram. The normalized reflected cubic is proportional to \(d\). The [native nine-clock reflection application](../lean/RKCert/ReviewedNative/DIRKAutomaticFifthRank14.lean) pays ordinary reflected order in this carrier. Thus the proof can be reflected; the reflected square of its own cubic has the same nonzero pool up to clock reversal and a nonzero constant square. The products used below are genuine in the selected forward orientation.

### A singleton fifth is impossible, independently of the number of zeros

Use the true interior Schur pivot sets \(T^\pm\), the grade-filtered anchored sets \(P_j^\pm\), and the square/contact/visibility rules of the [preceding pivot proof](DIRK14-NO-PROPER-FIVE-FIVE-CONTACT.md). If \(P_5^+=\{a\}\), its grade-three pivot is \(a\) and the fifth image fills \(F_7^+\). Every true left interior pivot is then visible at grade six. The grade-three square contact excludes \(a\in T^-\). In particular the earliest interior zero diagonal \(r_1\), always in \(T^-\), satisfies \(r_1<a\). Choose a grade-three right column \(u\) starting at \(a\), and a genuine normalized left sixth \(w\) ending at \(r_1\). Both models are nonzero: for \(u\) use the actual leading-clock read of \(Ld\); for \(w\) use the [localized disjoint pure test](DIRK14-TEN-CLOCK-BB.md#2-three-facts-about-matched-pivots). The preceding disjoint \((3,6)\) scalar bank now gives, after rescaling, the models \(X^m\), \(1\le m\le3\), and \(H(X)=(1-X)Q_m(X)/Q_m(0)\), with \(Q_m\) the degree-five Jacobi polynomial for \(X^m(1-X)\). In particular \(H(0)=1\), \(H(1)=0\).

Write \(u=X^m(C)\mathbf1+\gamma d\) and \(w=H(C)\mathbf1+d\,q(C)+\alpha d^2\), where \(\deg q\le3\). On nonliteral sites put \(R=H-\alpha\Pi,\ S=q+\alpha\Sigma\), so \(w_i=R(x)+S(x)d_i\). If \(\gamma=0\), disjoint support gives \(R=S=0\) on the eight nonzero clocks, hence identically. The only resulting column is \(\alpha\eta(e_1+e_{20})\), impossible for the anchored nonzero \(w\). With \(\gamma\ne0\), reduce the pointwise product \(uw=0\) on each pair by its quadratic relation. Two distinct values of \(d_i\) separate the constant and linear terms. The linear coefficient has degree at most six and vanishes on nine labels, so \(R=-S(\Sigma+X^m/\gamma)\) identically. The constant coefficient then gives \(SM=0\) on the nine labels, with
\[
M=(X^m/\gamma)^2+\Sigma X^m/\gamma+\Pi .
\]
Here \(M(0)=\eta\ne0\); also \(S\) is nonzero, since \(R=S=0\) is the impossible endpoint-only column. The bounds \(\deg S\le3,\deg M\le6\) must be exact, their roots are simple, and their root sets partition the nine labels.

At each of the six roots \(t\) of \(M\), exactly one of the two active values is \(d_i=-t^m/\gamma\), the other being \(\Sigma(t)+t^m/\gamma\). Thus exactly the active row where \(u=0\) has \(w\ne0\). At the three roots of \(S\), neither active site has \(u=0\). The **entire nonliteral zero support of \(u\)** therefore consists of the six measured rows of \(w\), at distinct nonzero clocks \(\mathcal D\). All are at or before \(r_1<a\), and every interior row before \(a\) has \(u=0\). Consequently \(r_1=7\) and \(a=8\) in physical order, with no intervening or extra rows in the cut. Also \(S(0)=0\) gives \(\alpha\eta=1\), so \(R=H-D\); \(R(1)=-1\) gives \(S(1)\ne0\), hence \(1\in\mathcal D\).

Let \(y=c_{r_1}\) and \(K=X\prod_{t\in\mathcal D\setminus\{y\}}(X-t)\). This degree-six input vanishes on the entire strict physical cut and the actual diagonal at \(r_1\) is zero. Thus \(\Delta K=-JK(C)\mathbf1\) through \(r_1\), with \(J\) the anchored primitive. The true \(7+6\) pairing with \(w\) is zero. Meanwhile the five actual marks \(d C^i\), \(0\le i\le4\), pair to zero with \(w\) at grades \(3+i+6\le13\). All six products \(b_i w_i d_i\) are nonzero and form the degree-four cofactor on \(\mathcal D\). At those sites \(d_i=-t^m/\gamma\). The literal origin term has \(JK(0)=0\). It follows that
\[
0=\sum_{t\in\mathcal D}\frac{JK(t)}{t^m P_{\mathcal D}'(t)} .
\]
For \(m=2\) the quotient \(JK/X^2\) is a quintic with leading coefficient \(1/7\), so the sum is \(1/7\). For \(m=3\) it is a polynomial of degree at most four plus \(P_{\mathcal D\setminus\{y\}}(0)/(2X)\), giving \(1/(2y)\) by the partial fraction formula for \(1/P_{\mathcal D}\). For \(m=1\) the sum is \((7y-\sum\mathcal D)/42\).

For \(m=1\), the root \(1\) and \(R=-S(\Sigma+X/\gamma)\) give
\[
M/\eta=D-X\,P_{\mathcal R}(X)/P_{\mathcal R}(1),
\]
where \(P_{\mathcal R}\) is the monic cubic proportional to \(R/S\). Its roots are three of the five nonzero roots of \(R\), since \(S(0)=0\). The correction has degree four; the top two coefficients of \(M/\eta\) are those of \(D\), so \(\sum\mathcal D=3\) and \(y=3/7\). To check the remaining condition without a resultant, Rodrigues gives
\[
R=-X(297X^5-825X^4+855X^3-405X^2+85X-6).
\]
At the successive pairs of numerators \((139,140),(343,344),(574,575),(785,786),(934,935)\), divided by 1000, the quintic signs are \((-,+),(+,-),(-,+),(+,-),(-,+)\). These isolate its five roots \(v_1<\cdots<v_5\). Set \(y=3/7\); \(D(y)=-4499/117649\), of magnitude strictly between \(1/30\) and \(1/10\). For \(P_{\mathcal R}\), only triples \(123,124,125,345\) give a negative \(yP_{\mathcal R}(y)/P_{\mathcal R}(1)\), because two of the five \(v_i\) are below \(y\). The isolations give
\[
  \frac13<\left|\frac{y-v_1}{1-v_1}\right|<\frac{17}{50},\quad
  \frac18<\left|\frac{y-v_2}{1-v_2}\right|<\frac2{15},\quad
  \frac13<\left|\frac{y-v_3}{1-v_3}\right|<\frac7{20},\quad
  \frac32<\left|\frac{y-v_4}{1-v_4}\right|<\frac{17}{10},\quad
  \left|\frac{y-v_5}{1-v_5}\right|>7.
\]
The first two triples have magnitude below \(1/30\); the other two have magnitude above \(1/10\). So \(M(y)\ne0\), the final contradiction. Reflection excludes a left singleton as well.

### Five interior zero diagonals then cannot suffice

First, every \(P_4^+\) position precedes every \(P_5^-\) position, and every \(P_5^+\) position precedes every \(P_4^-\) position. The cubic mark excludes a match. For a disjoint grade-four/fifth pair, if the fourth is nonpure, the old scalar disjoint and localized pure tests rule it out whether or not the fifth is pure. If the fourth is pure, its \(d\)-affine form can vanish on at most two nonliteral sites on its pickup side, because only one root clock can be omitted. A disjoint opposite fifth would be supported on at most those two sites and the literal endpoint. But \(P(C)+dQ(C)\), with \(\deg P\le5,\deg Q\le2\), cannot be nonzero with that support: all but at most two of the nine active pairs have both entries zero, forcing both polynomials to vanish.

Suppose there are five interior zero diagonals \(r_1<\cdots<r_5\). Denote the complements of \(T^\pm\) in this set by \(O^\pm\), of common size \(r=\operatorname{rank}K_{\rm Schur}\). The sorted omissions satisfy \(O_i^+<O_i^-\): \(O^+\) greedily selects independent Schur columns from the right and \(O^-\) independent rows from the left. Their square minor is invertible, and a nonzero term in its determinant matches each strictly earlier column to a later row. Hence \(T^+\) has at most as many members as \(T^-\) in every chronological prefix, and at least as many in each suffix.

Write \(\ell_\pm=|P_5^\pm|\), and take grade-three pivots \(a,b\) so that \(P_5^+<b,\ a<P_5^-\). In particular \(r_1\notin P_5^-\), \(r_5\notin P_5^+\). By the cubic marker, the two fifth sets are disjoint, and grade six cannot match opposite grade four. The same visibility argument loses at most \(\ell_\mp-1\) true pivots at grade six, so \(|T^\mp\cap P_4^\pm|\le\ell_\pm-1\). If a fourth set is singleton, its image fills the sixth, making its grade-three pivot forbidden in the opposite true set by the \((3,7)\) contact. Thus for either \(\ell_\pm=2\), its fifth set contains an opposite omission: for a singleton fourth use the grade-three pivot, and for a two-element fourth use the grade-six count.

* For sizes \((2,3)\), orient with size two on the right. The five positions are partitioned, so the right set contains \(r_1\); the left true set has at least four positions (including \(r_1\)), but omits a member of the right fifth. Thus \(r=1\). The unique omitted left pivot is the second member of the right fifth. With singleton right fourth it equals \(a\) and must precede the three left fifths, forcing \(r_2\). With two right fourth pivots the entire right fifth precedes the left fifth, again making the omitted left pivot \(r_2\). The omitted right pivot would have to be \(r_1\), which is in the right fifth.
* For sizes \((2,2)\), both opposite omissions are required. At rank one the omitted right \(e\) is in the left fifth and the omitted left \(f\) in the right fifth, with \(e<f\). The strict fourth/fifth order implies neither is in its corresponding fourth (\(e\notin P_4^-\), \(f\notin P_4^+\)). Then the right fourth is a singleton, forcing the missing left \(f\) to be that right grade-three pivot, a contradiction. At rank two, \(T^+=P_5^+\cup\{r_5\}\), \(T^-=P_5^-\cup\{r_1\}\); higher rank is impossible by these inclusions. Compare the true prefix counts through the last right fourth pivot: no left fifth occurs there, so the right fourth is singleton. Mirror using suffix counts for the left. Then \(a\in O^-\), \(b\in O^+\). The ordered omissions require one omitted right before \(a\) and one omitted left after \(b\). Such positions belong to neither fifth set, so both would be the unique spare position, contrary to \(a<b\).

The previous cubic mark excludes six or fewer zero diagonals in this carrier. Five interior zeros, or seven total, have now been excluded as well. The argument does not exclude six or more interior zeros.


## Actual primitive advances fix the order of the fifth pivots

**Written result.** In the real ordinary order-fourteen, width-twenty, nine-clock cubic-square-pool leak carrier, two opposite anchored grade-five columns starting and ending at zero-diagonal sites cannot have the right support start strictly after the left support ends. In particular **every right fifth commutator-kernel pivot is strictly earlier than every left fifth pivot**, since the previous cubic mark also forbids a match. If there are exactly eight zero diagonals, the interior Schur complement has rank at most two. This rules out the minimal alternating rank-three arrangement, not the remaining exact-eight cases. There is no new arithmetic replay.

Use the [square-leak census and common six-band](DIRK14-NINE-ABSCISSAE-CUBIC-SQUARE-POOL.md). Write \(d=\Delta X^2\), \(B=\operatorname{diag}(b)\) and \(N=B^{-1}A^{\mathsf T}B\) in the original physical coordinates. All weights are nonzero. At each numerical clock \(x\) there are two active physical sites with distinct nonzero cubic values, satisfying \(d_i^2-\Sigma(x)d_i+\Pi(x)=0\) with \(\deg\Sigma\le3\), \(\Pi=\eta D\), \(\eta\ne0\), \(D=L_7'/56\). The only other sites are the literal endpoints, with \(d=0\). Both normalized numerical fifths have the scalar plus \(d\mathcal P_2\) form; both sixth pure spaces are \(d\mathcal P_3+\mathbb R d^2\), with a common scalar model in the forward variable by the paid low moment Gram. The [native reflection application](../lean/RKCert/ReviewedNative/DIRKAutomaticFifthRank14.lean) permits reversal: the reflected ordinary tableau has the same carrier since its true cubic is proportional to \(d\) after normalization and its square still leaks.

### Earn a monomial and a real Jacobi model

Suppose \(u\) starts strictly after the ending row of \(w\), with \(u\) a grade-five right column and \(w\) a normalized grade-five opposite word. Neither is pure: a nonzero \(d\mathcal P_2\) column can omit at most four nonliteral rows on its zero side, and a nonzero fifth has at least seven active rows. The latter follows from its form \(P(C)\mathbf1+d\,q(C)\), \(\deg P\le5,\deg q\le2\): if \(q\ne0\), both active entries vanish at at most two labels; if \(q=0\), at least four pairs survive.

If one anchored model has three or more occupied exponents, its two-step scalar descendant span has dimension at least five by the primitive Vandermonde in the [finite contact bank](DIRK-MATCHED-FINITE-BANK.md). The ambient pairing of anchored degree-at-most-seven polynomials with opposite anchored sextics has a one-dimensional kernel, by the weighted Gram for \(X(1-X)\,dX\). The other side's one-step descendants therefore have dimension at most two: all such descendant pairings are zero by disjoint causal support and cost at most \(5+2+5+1=13\). A nonmonomial model has three independent first descendants \(H,YH,JH\), so the other model is monomial. If neither side has three exponents and both are binomial, the unmarked clock and primitive at length one force two different moments of the opposite binomial to vanish. This is impossible: the ratio of its two beta moments is, up to a nonzero constant, \(\prod_{j=a+2}^{b+1}(z+j)\) for exponents \(1\le a<b\), strictly increasing for \(z\ge0\). Thus at least one model is monomial.

Orient and scale to give \(u\) model \(X^m\), \(1\le m\le5\); use \(H\) for the model of \(w\) in the same variable. The four disjoint clock tests give \(\int_0^1 X^{m+j}H(X)\,dX=0\) for \(0\le j\le3\). With the left anchor this means \(H=(1-X)Q\), where \(Q\) is a nonzero degree-four Jacobi polynomial for \(X^m(1-X)\,dX\). It has four simple roots in \((0,1)\), by the sign-change test under this positive weight. In particular \(H(0)\ne0\).

### The true primitive at one side must fail

Write \(u=X^m(C)\mathbf1+d\,p(C)\), \(w=H(C)\mathbf1+d\,q(C)\). Reduce \(uw=0\) on each active pair. At numerical zero its constant coefficient gives \(\Pi(0)p(0)q(0)=0\), then its linear coefficient gives \(H(0)p(0)=0\), so \(p(0)=0\). At one the same two equations, using \(H(1)=0\) and \(X^m(1)=1\), give \(q(1)=0\). These are genuine polynomial factors, not divisions of numerical reads. Thus
\[
 u=C u_4,\qquad w=(I-C)w_4,\qquad
 u_4=X^{m-1}(C)\mathbf1+d f(C),\quad w_4=Q(C)\mathbf1+d g(C),
 \qquad \deg f,\deg g\le1 .
\]
On the seven proper active pairs \(u_4 w_4=0\). Its reduced linear coefficient
\[
 T=X^{m-1}g+Q f+\Sigma fg
\]
has degree at most five, so \(T=0\) identically. Neither \(f\) nor \(g\) is zero: the identity would force both zero, and \(X^{m-1}Q\) cannot vanish at all seven proper labels. The reduced constant \(F=X^{m-1}Q-\Pi fg\) vanishes at all seven proper labels. It is nonzero as a polynomial: otherwise at the six nonzero Lobatto roots of \(D\), the degree-four \(Q\) would vanish. With \(\deg F\le8\), at least one of \(F(0),F(1)\) is nonzero.

* **\(F(0)\ne0\).** At both active zero sites \(u_4w_4=F(0)\ne0\), hence \(w=(I-C)w_4\) is nonzero there. The genuine \(Au\) starts at or after the first site of \(u\), so it vanishes on both. Its actual sixth representation is the model \(JX^m\) plus \(d\mathcal P_3+\alpha d^2\). On all active sites express it as \(R+dS\) with \(R=JX^m-\alpha\Pi\), \(\deg S\le3\). The two unequal zero-site cubes force \(R(0)=0\), so \(\alpha=0\). Causal disjointness gives \((Au)w=0\); at the eight clocks other than one the reduced linear coefficient of \((Au)w_4\) is therefore zero. Its degree is at most seven, so \(gR+(Q+\Sigma g)S=0\) identically. Multiply by \(f\) and use \(T=0\) to obtain \(fR=X^{m-1}S\). Since \(R=X^{m+1}/(m+1)\), the genuine sixth identity becomes \(Au=Cu/(m+1)\) on **every** physical row, including both literal endpoints (the square coefficient was removed). At the starting site of \(u\), the actual diagonal is zero, so its clock must be zero. But both nonliteral zero sites have \(w\ne0\), contrary to separation of the supports.
* **\(F(1)\ne0\).** Both active unit sites now have \(u\ne0\). The genuine normalized \(Nw\) ends at or before the ending site of \(w\), so vanishes on both. Its sixth representation on active sites has \(R=J^*H-\alpha\Pi,\ \deg S\le3\), where \(J^*H(X)=\int_X^1 H(t)\,dt\). Again \(R(1)=0\) forces \(\alpha=0\). At the eight clocks other than zero, \(u_4(Nw)=0\) gives the identically zero degree-at-most-seven coefficient \(fR+(X^{m-1}+\Sigma f)S\). Multiplication by \(g\) and \(T=0\) give \(gR=QS\). At least three roots of \(Q\) would then be roots of \(R=J^*H\) since \(\deg g\le1\). This includes two consecutive roots of \(Q\), impossible because between consecutive roots \((1-X)Q(X)\) has a strict constant sign.

These advances use true causal triangularity, not the transport of a rooted product through a change of stages. Only the products of two scalar read expressions on a physical clock pair were used for interpolation.

### Debit to the exact-eight Schur complement

Use the [anchored pivot definitions and true Schur complement](DIRK14-NO-PROPER-FIVE-FIVE-CONTACT.md). Let \(\ell_\pm=|P_5^\pm|\), let \(T^\pm\) be the true interior pivot sets, and use the already established no-singleton result for this carrier, \(\ell_\pm\ge2\). A grade-five match is excluded by the genuine cubic mark \(5+5+3=13\), and a right pivot strictly after a left pivot is excluded above, so \(P_5^+<P_5^-\). Every chronological prefix contains at most as many true right as true left pivots: the sorted right omissions precede the sorted left omissions, by their nonsingular minor in the strictly lower triangular interior Schur complement. Through the last right grade-five pivot, the true left set therefore has at least \(\ell_+\) positions, none in \(P_5^-\). It also contains the \(\ell_-\) left fifth pivots after that cut. Thus the common true interior dimension is at least \(\ell_++\ell_-\ge4\). With six interior zeros this gives Schur rank at most two. No assertion about Schur ranks zero, one or two is made.

## The common support calculation

For the cubic-marked pairing \(\sum_i b_i d_i w_i u_i\), let \(r\) be the first nonzero coordinate of \(u\) and \(s\) the last nonzero coordinate of \(w\). If \(r>s\), the pairing is zero. If \(r=s\), it equals \(b_r d_r w_r u_r\), which is nonzero at a marked interior pivot. Thus an order condition forcing the pairing to vanish rules out an equal pivot. For several matched pivots listed in physical order, the same support calculation gives a lower triangular pairing matrix with nonzero diagonal. The order conditions are needed only to show any further zeros below the diagonal, not for full rank.

## The mixed rank-two contacts force both terminal eighth defects

**Written necessary condition.** Keep the real ordinary width-twenty, nine-clock cubic-square-pool leak, exactly eight zero primitive diagonals, interior Schur rank two, fifth pivot sizes \((2,2)\), and both fourth pivot sets singletons. Then \(LE_6\) has a nonzero actual read at the original literal terminal, and the reflected commutator image of the common sixth has a nonzero actual read at its literal terminal. The new requirement concerns the commutator image, not the existence of a terminal defect in the full eighth pure space. This is not a contradiction to order fourteen or a rank-two exclusion.

Use original physical coordinates, \(L=CA-AC-A^2\), \(B=\operatorname{diag}(b)\), and \(L^\ast=B^{-1}L^{\mathsf T}B\); all opposite spaces hereafter are normalized by \(B^{-1}\). The common numerical \(E_5,E_6,E_7\), common \(F_6,F_7\), and both literal endpoints' zero reads on \(F_7\) are the [nine-clock leak banks](DIRK14-NINE-ABSCISSAE-CUBIC-SQUARE-POOL.md). In particular \(\mu_d(t)=0\), \(\mu_{d^2}(t)=\rho/P_\Lambda'(t)\) with \(\rho\ne0\), two active distinct nonzero \(d\)-reads at each clock, and \(\mu_{d^3}(t)=\Sigma(t)\mu_{d^2}(t)\) with \(\deg\Sigma\le3\).

Write \(a,b\) for the right and left third pivots. Strict fifth ordering and rank two give \(|T^\pm|=4\), with the two extra left pivots through the last right fifth pivot and the two extra right pivots from the first left fifth pivot onward. The separated \((3,6)\) argument for this bank, together with the cubic mark at a match, gives \(a<P_6^-\) and \(P_6^+<b\): the separated argument uses the actual grade-three kernel column and its zero diagonal, not the size of its fifth pivot set. At most one true pivot in each orientation is not visible at grade six. Hence \(a\) is the first right fifth pivot and \(b\) the last left fifth pivot. The singleton fourths give full opposite grade-seven visibility and exclude \(a\) from \(T^-\) and \(b\) from \(T^+\) by the \((3,7)\) contact. Consequently the two unused fifth sites are the first and last interior zero sites. These constraints place
\[
\begin{array}{c|cccc}
 & P_3=P_4&P_5&P_6&P_7=T\\ \hline
 +&2&23&234&2346\\
 -&5&45&345&1345
\end{array}
\]
in the ordered list \(r_1<\cdots<r_6\) of nonliteral zero diagonals. Here true grade-six visibility loses at most one pivot, and all true opposite pivots are visible through seven because the fourth sets are singletons. The first mixed contact has actual \(u\in E_5\cap\ker L\) starting at \(r_3\) and actual normalized \(w\in E_6\cap\ker L^\ast\) ending there. Their product is supported only at \(r_3\). The second contact is its mirror at \(r_4\).

### One genuine new seventh detects the pure seventh

For the \(B\)-pairing \(F_7\times E_7\), the quotients by \(F_6\) on the left and \(E_6\) on the right are legitimate by the paid \(6+7\) tests. In the representatives \((C^4d,Cd^2)\) for \(F_7/F_6\), and the first two columns \((C^7\mathbf1,C^4d)\) of \(E_7/E_6\), the matrix is
\[
 \begin{pmatrix}0&\rho\\ \rho&\rho[X^3]\Sigma\end{pmatrix}.
\]
These are evaluations of actual paired powers, not a claim of new grade-fourteen order: the first entry uses the individual zero cube pools, and the other entries use the known square/cube cofactors and degree-eight Lagrange sums. Its rank is two. Thus the annihilator of \(F_7\) inside \(E_7\) has dimension thirteen. It is exactly \(E_6+\operatorname{span}(e_1,e_{20})\): both literal axes lie in \(E_7\), vanish against \(F_7\), and their sum, but neither alone, belongs to \(E_6\).

Choose a genuine opposite seventh kernel column ending at \(r_1\), which is in \(P_7^-\setminus P_6^-\). It cannot lie in that annihilator. Otherwise the endpoint-sum relation would write it as an \(E_6\) column plus a multiple of the true remote left kernel axis \(e_1\). Subtracting that multiple would keep both the left kernel and the literal reflected anchor at row \(20\), and would not change the last nonzero read at \(r_1>1\). The resulting \(E_6\) column would incorrectly realize \(r_1\) at grade six. This proves a nonzero test on \(F_7\) by an actual left kernel column. Since every vector in \(\operatorname{im}L\) annihilates it and \(LE_5\subseteq F_7\) has dimension \(9-(2+1)=6\),
\[
                \operatorname{im}L\cap F_7=LE_5 .
\]
The grade-six right kernel has dimension \(3+1\), including the seed, so \(\dim LE_6=12-4=8\). Consequently \(\dim(LE_6+F_7)=8+7-6=9\).

### The paid replacement works precisely if the terminal is silent

No nonzero \(E_5=P_5(C)\mathbf1+d\mathcal P_2(C)\) column is supported on the two literal endpoints: zero on both active levels at nine clocks kills both polynomial coefficients. Hence the two literal read functionals on the eleven-dimensional \(E_5^{\perp_B}\) are independent. Its subspace of zero reads at both endpoints has rank nine and equals \(dE_5\), by injectivity of multiplication by \(d\) on \(E_5\) and the genuine rooted \(5+5+3=13\) annihilation. Also \(dE_5=d\mathcal P_5+d^2\mathcal P_2\) is genuinely word-pure through eight by clock shifts of the true cubic and square.

If \(LE_6\) had zero literal terminal read, then \(LE_6+F_7\) would lie in \(E_5^{\perp_B}\) with both literal reads zero. Here \(LE_6\subset F_8^+\) by the exact commutator model, the \(8+5\) pairing is paid, and the initial read vanishes for all genuine forward pures. The two spaces of rank nine would be equal. The actual left sixth \(w\) kills \(LE_6\) by its kernel equation and kills \(F_7\) by \(6+7\). This would give \(\langle w,du\rangle_B=0\) by this paid representation, contradicting the support calculation at the matched pivot \(r_3\). Thus \(LE_6\) really leaks at the literal terminal. Reflect for \(L^\ast E_6\) at literal row one.

Since \(dE_5\) is a rank-nine word-eighth subspace in either direction and these terminal reads add one dimension on the respective side, the exact numerical conclusions are
\[
 F_8^+=E_5^{\perp_B}\cap\{v_1=0\},\qquad
 B^{-1}F_8^-=E_5^{\perp_B}\cap\{v_{20}=0\},\qquad
 F_8^+\cap B^{-1}F_8^-=dE_5 ,
\]
where \(F_8^-\) in this display is the original unnormalized reflected space. The endpoint hyperplanes alone are not special to rank two. The literal terminal axis \(e_{20}\) has true seventh model \(XD\), and \(Ae_{20}=0\), so \(J(XD)(C)\mathbf 1\) is an eighth pure with terminal value \(1/56\); reflection gives the other endpoint. The stronger conclusion here is that each terminal read is already attained on the corresponding commutator image of the sixth space.

## A separated seventh forbids a singleton fourth in the nine-clock square-leak carrier

**Result.** In the real ordinary width-twenty DIRK14 nine-clock cubic-square-pool leak carrier, a normalized opposite grade-seven column with a nonliteral last read cannot end strictly before an anchored right grade-three commutator-kernel pivot. Thus neither fourth pivot set can be a singleton, at any zero-diagonal count in this exact carrier. In particular the exact-eight rank-two, both-singleton residual is excluded; no exclusion is claimed when both fourths have two pivots. No new replay is needed.

Use the original square-leak pair law: every nonliteral row is active, there are two distinct nonzero cubic reads at each numerical clock, \(F_4=d\mathcal P_1,\ F_5=d\mathcal P_2,\ F_6=d\mathcal P_3+\mathbb R d^2\), and \(E_7=\mathcal P_7+d\mathcal P_4+d^2\mathcal P_1\) in both normalized directions. On the active pair at \(x\), reducing by \(d_i^2-\Sigma(x)d_i+\Pi(x)=0\) gives a seventh's active reads \(R(x)+d_i S(x)\) with \(\deg R\le7,\ \deg S\le4\). Two zero reads at a clock kill both coefficients there. The actual first two nonliteral clocks \(u_0=c_2,v_0=c_3\) are distinct and nonzero: zero at the second or third makes that cubic zero by \(C(2)\); a tie at the third gives both cubes \(u_0^3/6\).

Suppose \(w\) is such an opposite seventh ending strictly before a right third pivot \(a\), realized by \(u=G(C)\mathbf1+\gamma d\in\ker L\), \(L=CA-AC-A^2\). A nonliteral \(w\) cannot have only one nonzero active read (eight absent labels force \(R=S=0\)), so the strict cut before \(a\) includes physical 2 and 3. The second diagonal is nonzero by the literal order-two condition and \(c_2\ne0\), so a pivot with these strictly earlier active reads cannot occur at physical 2 or 3. The anchored model has \(G(0)=0\). If \(\gamma=0\), it is proportional to \(K=X(X-u_0)(X-v_0)\), and every clock strictly before \(a\) is one of its three roots. A full active pair at a nonzero root in that cut is impossible: the true \(\Delta K,\Delta(XK)\) have equal reads \(-JK,-J(XK)\) there (their actual inputs vanish throughout the cut), while their pure representations are \(d\) times polynomials. Unequal cubes therefore require both primitives to vanish at that root. At \(u_0\) their nonzero-power factors are \(2v_0-u_0\) and \(5v_0-3u_0\), incompatible; interchange at \(v_0\). Now \(S=0\) from the six absent numerical labels, so any nonzero active \(w\)-read needs a full pair. Only the numerical-zero pair could remain, and eight roots of \(R\) exclude it. This contradicts the nonliteral last read.

Thus \(\gamma\ne0\). On the entire strict cut, \(d=h(C)\mathbf1\) with \(h=-G/\gamma\) of degree at most three, \(h(0)=0\). There is no nonliteral zero and no complete active pair on the cut. As a result \(S\) for \(w\) cannot be zero, so at least five distinct nonzero clocks carry active \(w\)-reads before \(a\). The actual primitive \(Au=-\gamma Jh(C)\mathbf1+d q_1(C)\), \(q_1\) affine, vanishes strictly before \(a\). Consequently \(\gamma Jh=h q_1\) on those five clocks and identically in degree at most four. Comparing the least power \(m\) gives \(q_1/\gamma=X/(m+1)\); comparing every power then gives \(h=kX^m\). Substitution gives the exact global \(Au=Cu/(m+1)\). The diagonal at the actual pivot is zero, so its nonzero \(u_a\) forces \(c_a=0\).

Now the **genuine sixth is detected through \(a\)**. If \(d p_3+\alpha d^2\) vanishes there, the five distinct nonzero strict clocks give \(p_3+\alpha h=0\) identically in degree at most three. At the actual nonliteral zero pivot, \(p_3(0)=0\) and \(d_a\ne0\) then force \(\alpha=0\), hence \(p_3=0\). Thus the genuine \(L(Cu)\in F_6\), which vanishes through \(a\) by causality and \(Cu=0\) there, is identically zero. Unwinding the two exact commutators,
\[
 Au=\frac{Cu}{m+1},\qquad Lu=0
   \ \Longrightarrow\ A(Cu)=\frac{C^2u}{m+2},\qquad
 L(Cu)=0\ \Longrightarrow\ A(C^2u)=\frac{C^3u}{m+3}.
\]
The actual \(Cu\) is nonzero by its scalar model and \(\langle b,Cu\rangle=-\gamma k/(m+2)\ne0\). At its first nonzero numerical read both \(Cu\) and \(C^2u\) have zero strict past. The two primitive equations force the same real diagonal to equal \(c/(m+2)\) and \(c/(m+3)\) at a nonzero clock. This contradiction proves the separation veto.

If the right fourth pivot set were singleton, the right grade-four kernel would have dimension two including the seed. Thus \(LE_4=F_6\) by the ranks seven and five. All true opposite kernel columns then lie in \(E_7^-= (F_6^+)^{\perp_B}\) in normalized coordinates. In particular the true left kernel has a nonliteral column ending at the earliest interior zero diagonal \(r_1\): backward substitution from that zero solves all earlier nonliteral coordinates, and the literal first equation follows from \(L\mathbf1=0\) and the nonzero first weight. A right third pivot \(a\) exists by the grade-three rank budget. If \(r_1<a\) the separation veto applies; if \(r_1=a\), the support calculation contradicts the vanishing cubic-marked pairing of total grade \(3+3+7=13\). Reflect, using the already paid ordinary reflection in this square-leak mask, for the other fourth set.

The preceding conditional terminal-trace result for two singleton fourths is therefore not a surviving configuration. Its proof is retained to distinguish the terminal trace from weaker endpoint conditions.

## A separated sixth bounds the fourth and fifth pivot counts

**Result.** In the real ordinary width-twenty DIRK14 nine-clock cubic-square-pool leak carrier, each fifth pivot set has at least three members. The interior Schur rank is at most the number of zero diagonals minus eight. In particular exactly eight zero diagonals require Schur rank zero. This leaves that rank-zero case open and is not an unrestricted width-twenty exclusion. No new replay is needed.

Use original physical coordinates, \(B=\operatorname{diag}(b)\), \(N=B^{-1}A^{\mathsf T}B\), \(L=CA-AC-A^2\); opposite spaces are weight-normalized. The square-leak bank has all weights live, two unequal nonzero cubes at every clock, \(F_j=d\mathcal P_{j-3}\) for \(j=4,5\), \(F_6=d\mathcal P_3+\mathbb R d^2\), \(F_7=d\mathcal P_4+d^2\mathcal P_1\), and \(E_j=\mathcal P_j+F_j\) through seven. Always \(d_i^2-\Sigma(x)d_i+\Pi(x)=0\) on the active pair at \(x\), with \(\deg\Sigma\le3,\ \deg\Pi\le6\). The scalar primitive \(J\) is anchored at zero.

### The strict cut earns the primitive identity before any terminal test

Let the actual forward \(u=G(C)\mathbf1+d\,p(C)\in\ker L\) start at the new fourth pivot \(a\), with \(\deg G\le4,\deg p\le1\). Its literal zero entry gives \(G(0)=0\). Let the actual opposite sixth \(w\) have its last nonzero entry at a nonliteral site strictly before \(a\). The weight normalization is invertible and keeps this support. On the active pairs write
\[
 w_i=R(c_i)+d_i S(c_i),\qquad \deg R\le6,\quad\deg S\le3 .
\]
These are the full grade-six degrees, obtained by reducing its square term with the actual pair law; no terminal silence lowers them. The real product \(u\odot w\) is pointwise zero by support. The two unequal active levels separate its linear coefficient
\[
                G S+pR+\Sigma pS
\]
at each of nine labels. It is identically zero since its degree is at most seven.

If \(S=0\), the nonliteral read of \(w\) ensures \(R\ne0\), so \(p=0\) and \(G\ne0\). At least three distinct numerical labels have \(R\ne0\) by its degree bound. Both active sites of each such label lie strictly before \(a\), and \(G\) vanishes on the entire actual strict cut because \(u=G(C)\mathbf1\) does. The genuine pure \(\Delta G=A G(C)\mathbf1-JG(C)\mathbf1\in F_5\) consequently reads \(-JG\) at both sites of each such pair, with \(J\) anchored at zero. Being \(d\) times a polynomial, it can have equal reads on the unequal cube pair only if \(JG=0\) there. These three distinct double roots of \(JG\) contradict its degree at most five.

If \(S\ne0\), at least six distinct labels carry an active read of \(w\), since any missing pair makes \(S\) zero there. Each gives a genuine site in the strict cut with \(d_i\ne0\). Neither \(p\) nor \(G\) is zero: the linear coefficient handles \(p=0\), and the six reads of \(u=0\) handle \(G=0\). Write the genuine fifth
\[
                Au=JG(C)\mathbf1+d\,q(C),\qquad \deg q\le2 .
\]
Both \(u\) and \(Au\) vanish on the real strict cut. Hence \(pJG-qG\), of degree at most six, vanishes at all the six labels, with no division by \(p\) or \(d\). Its anchored origin is one additional root if those labels exclude zero. If a supported active row has numerical zero, its actual equations give \(p(0)=q(0)=0\) since \(d_i\ne0,\ G(0)=JG(0)=0\); the origin is then a double root. In either case
\[
                           pJG=qG
\]
identically. This paid actual origin is the extra mark; it costs no terminal hypothesis.

### The actual pivot forces incompatible diagonals

If nonconstant \(p\) divides \(G\) but not \(q\), form the genuine third \(z=d+(G/p)(C)\mathbf1\) by polynomial quotient. The identities \(u=p(C)z,\ Au=q(C)z\) show that \(z\) is zero at every strict site because \(p,q\) have no common root. At \(a\) it is nonzero. The genuine \(Lz\in F_5=d\mathcal P_2\) vanishes strictly before \(a\) by causality; the six actual distinct clocks with nonzero cubic reads detect that whole fifth, so \(Lz=0\). This would realize \(a\) already at grade three.

Otherwise \(q/p=JG/G\) is a polynomial, since a nonconstant \(p\) not dividing \(G\) must divide \(q\). Degree comparison gives degree one, and the anchored least power followed by coefficient comparison gives
\[
 G=kX^m,\quad 1\le m\le4,\qquad Au=Cu/(m+1).
\]
At the actual zero-diagonal pivot, \(u_a\ne0\) and \(Au\) has zero read, so \(c_a=0\) and \(p(0)\ne0\). If \(p\) is constant then \(m=4\), because otherwise \(u\) would already be an anchored third kernel column at \(a\).

Consider a genuine \(dP_4(C)+d^2Q_1(C)\in F_7\) which vanishes throughout the strict cut. Its six actual reads with \(d_i\ne0\) give \(pP_4=GQ_1\) there, hence identically by degree at most five. If \(p\) is nonconstant it is coprime to the monomial \(G\) (since \(p(0)\ne0\)), so \(Q_1\) is a scalar multiple of \(p\). If \(p\) is constant the same follows from \(m=4\) and \(\deg P_4\le4\). Thus the strict-null space is exactly \(\mathbb R(d\odot u)\), which is nonzero at \(a\). The actual \(F_7\) is detected through \(a\).

Now \(L(Cu)\) is a true seventh and, by causality, vanishes through \(a\) since \(Cu\) does. Hence it is zero. Unwinding \(Lu=L(Cu)=0\) with \(Au=Cu/(m+1)\) gives
\[
         A(Cu)=C^2u/(m+2),\qquad A(C^2u)=C^3u/(m+3).
\]
The actual \(Cu\) is nonzero: its scalar output is \(\int_0^1 XG(X)\,dX=k/(m+2)\ne0\) by the original scalar moments and zero local cubic pools. At its first actual nonzero read, both strict inputs in the two displayed primitive equations are zero. They force the same actual diagonal to equal \(c/(m+2)\) and \(c/(m+3)\) at a nonzero clock. This contradiction proves the separation veto.

### Counting the pivots

Every forward fourth pivot precedes every opposite sixth pivot. For fourths already present at grade three this is the earlier separated \((3,6)\) obstruction; for novel fourths it is the obstruction just proved. Equality is impossible by the support calculation and the vanishing cubic-marked pairing of total grade \(3+4+6=13\). Reflect for the other orientation.

Write \(\ell_+=|P_5^+|\). Since \(\dim E_5^+=9\) and the kernel at fifth consists of the seed and \(\ell_+\) interior directions, \(\dim LE_5^+=8-\ell_+\). The anchored opposite kernel annihilates this subspace of the rank-seven \(F_7^+\). Its pairing with \(F_7^+\) therefore has rank at most \(\ell_+-1\). The zero part lies in \(E_6^-+\mathbb R e_1\) by the paid annihilator relation; subtracting the actual remote kernel axis \(e_1\) preserves each interior last pivot. Thus at most \(\ell_+-1\) true opposite pivots are missing at grade six.

Through the last forward fourth pivot, true prefix dominance gives at least \(|P_4^+|\) true opposite pivots. All are missing at sixth by the strict ordering. Hence \(|P_4^+|\le\ell_+-1\); the reflected inequality follows in the same way. The preceding singleton exclusion gives at least two fourths in either direction, so each fifth set has at least three. Strict fifth ordering requires at least six true interior directions. With two literal zero diagonals, the interior Schur rank is therefore at most the number of zero diagonals minus eight. At exactly eight zeros both fifth sets have size three, both fourth sets have size two, and the interior Schur complement has rank zero.

## The six matched contacts and the first actual cut at rank zero

**Result.** In the real ordinary width-twenty DIRK14 nine-clock cubic-square-pool leak, assume exactly eight zero diagonals and interior Schur rank zero. The six interior pivot pairs have complementary grades summing to eleven and diagonal nonzero original cubic-marked pairing. The first and last interior zeros lie at physical \(5\) or \(6\) and \(15\) or \(16\), respectively. This is a localization, not an exclusion of this chart or another zero count. No replay is needed.

All flags below use the original physical coordinates and normalized opposite weights. Use the known two active unequal nonzero cubic reads per clock, \(F_5=d\mathcal P_2,\ F_6=d\mathcal P_3+\mathbb R d^2\), the true sixth/seventh seams, and the strict fifth, fourth/sixth and third/seventh ordering in this square-leak carrier. Write \(r_1<\cdots<r_6\) for the interior zeros.

### The whole marked flag

Rank zero makes all six sites true pivots on both sides. The two fifth sets have size three (each has size at least three, and they are strictly ordered). Fourth and sixth visibility, together with strict fourth/sixth order, gives \(P_4=12/56\) and \(P_6=1234/3456\): at most two true pivots can be invisible at sixth, since \(LE_5\) has codimension two in \(F_7\). Then \(LE_4\) has codimension one in \(F_6\), so at most one opposite true pivot is invisible at seventh. Strict third/seventh order forces \(P_3=1/6,\ P_7=12345/23456\). Digits name locations in the interior zero list, not physical positions.

The actual numerical \(E_8\) in either direction is \(F_5^{\perp_B}\). Indeed it contains \(\mathcal P_8+dE_5\). The intersection of these two summands has dimension one: reducing \(P(C)\mathbf1=d f(C)+d^2q(C)\) on the actual pairs yields \(f+\Sigma q=0,\ P=-\Pi q\) identically by their degrees and nine labels; literal zero reads require \(q(0)=q(1)=0\) with \(\deg q\le2\). Conversely those identities give actual equality. The sum therefore has dimension \(9+9-1=17=\dim F_5^{\perp_B}\), and the paid pairing gives the reverse inclusion. Since \(LE_3=F_5\) by rank, all opposite true pivots are visible at eighth; reflect for the other direction.

Choose actual anchored \(u_i,w_i\) starting and ending at \(r_i\), of grades \(i+2,9-i\), respectively. The support calculation makes the matrix \((\langle w_j,d\odot u_i\rangle_B)_{j,i}\) lower triangular with nonzero diagonal. For \(i<j\) its entry also vanishes: the original marked pairing has total grade \(3+(i+2)+(9-j)\le13\) and its pure model is zero. Thus the matrix is diagonal. The literal remote axis and the seed are the radical on each side: the axis is killed by \(d\), and the seed test is zero since \(d\in F_5\) and each kernel lies in its opposite annihilator. Thus the diagonal marks are actual grade-fourteen values, not further order conditions.

### Localize the first matched \((3,8)\)

Write \(a=r_1\), \(u=u_1=G(C)\mathbf1+\gamma d\), and \(w=w_1\) ending at \(a\). On active pairs the latter has reduced reads \(R+dS\), \(\deg R\le8,\deg S\le5\), by the numerical eighth description. The actual clocks \(u_0=c_2,v_0=c_3\) are nonzero distinct by the quadratic identity and the nonzero unequal cubes. If \(a\le4\) there are at most three active reads of \(w\), so \(S=0\) and a full active pair is required. Only a row-four tie to \(u_0\) or \(v_0\) can supply it. But throughout that cut the inputs of \(K=X(X-u_0)(X-v_0)\) and \(XK\) vanish. Their genuine fourth/fifth discrepancies require \(JK=J(XK)=0\) at a full unequal pair there; the root factors \(2v_0-u_0,\ 5v_0-3u_0\), or their swaps, cannot both vanish. Thus \(a\ge5\).

If \(\gamma\ne0\), the entire strict cut has distinct nonzero active labels and \(d=h(C)\mathbf1\), \(h=-G/\gamma,\ h(0)=0\). Four such labels together with literal zero would give \(Jh=h\) times an affine polynomial identically in degree at most four, from the true \(Au=0\) there. As in the published third-pivot primitive argument, this forces a monomial and \(Au=Cu/(m+1)\), so the actual pivot clock is zero. Those four distinct strict labels detect the polynomial \(p_3+\alpha h\) of any vanishing sixth \(d p_3+\alpha d^2\); the actual active zero pivot then forces \(\alpha=0\). Hence \(L(Cu)\in F_6\) is zero by its causal zero cut, and the two actual primitive ratios at the first nonzero \(Cu\) contradict. So in this case \(a=5\).

If \(\gamma=0\), normalize \(G=K\); the whole strict cut uses \(0,u_0,v_0\). The same two true primitive tests forbid any repeated nonzero label there. At most two nonliteral numerical-zero rows can occur, so \(a=5\) or \(6\), requiring an actual active zero in the strict cut. With \(Au=JK+d q_1\), \(A(Cu)=J(XK)+d q_2\), their actual zero reads at that active zero give \(q_1(0)=q_2(0)=0\). Both tableau vectors also vanish at the distinct nonzero \(u_0,v_0,x=c_a\), for the last site using the actual zero diagonal. Here \(q_1\) is a nonzero multiple of \(X\), so the two primitive values give \(J(XK)/JK=q_2/q_1\) affine on these three labels.

Explicitly put \(s=u_0+v_0,\ m=u_0v_0,\ Q=X^2-sX+m,\ P_2=3X^2-4sX+6m,\ P=12X^2-15sX+20m\). The affine comparison at the two old labels uniquely gives \(5J(XK)/JK=(s m+6(4m-s^2)X)/(9m-2s^2)\) there, with \(9m-2s^2\ne0\) by the nonzero \(JK\) reads. The difference numerator is
\[
 X P(9m-2s^2)-P_2(s m+6(4m-s^2)X)
       =6Q\bigl[(6m-s^2)X-s m\bigr].
\]
The actual new clock therefore satisfies \(x=s m/(6m-s^2)\), with nonzero denominator. The positions and scalar condition mirror at the last zero. No vanishing of a matched grade-fourteen mark is assumed.

## The first two pivots cannot be physical 5 and 6

**Written localization.** In the published exact-eight, Schur-rank-zero, width-twenty DIRK14 nine-clock square-leak chart, the second interior zero is at physical \(r_2\ge7\) (mirror \(r_5\le14\)). If the first two are physical \(6,7\), their actual clocks must coincide at a nonzero label, with a nonzero strict primitive tap between them. No diagonal grade-fourteen mark is set to zero. This is not a rank-zero exclusion and uses no new replay.

Use the published actual right third \(u_1=G(C)\mathbf1+\gamma d\) starting at \(r_1\), opposite seventh \(w_2\) ending at \(r_2\), and the outer localization \(r_1\in\{5,6\}\). Write \(u,v\) for the distinct nonzero physical clocks at rows 2 and 3, and \(J\) for the anchored primitive. Every original weight and every nonliteral cubic read is nonzero.

### Rule out adjacent physical 5 and 6

Assume \(r_1=5,r_2=6\). On active pairs \(w_2\) has reduced form \(R+dS\), with degrees \(7,4\). If \(S=0\), it needs at least two whole active pairs in its support (otherwise \(R\) has eight roots). No such two whole pairs can occur among physical 2–6. If there are just two nonzero labels (this includes the possibility that one whole pair is numerical zero), the actual hull \(K=X(X-u)(X-v)\) and \(XK\) vanish through the cut. Their true fourth and fifth discrepancies would require \(JK=J(XK)=0\) at a repeated nonzero label by its unequal cubes; the incompatible root factors are \(2v-u,5v-3u\) or their swaps. If there are three nonzero labels and two whole pairs, both pairs are nonzero. The actual degree-four hull having these three labels and zero as roots would require its primitive to have double roots at the two repeated labels and at zero, impossible in degree five. These exhaust two whole pairs among five actual rows.

Thus \(S\ne0\); its degree forces at least five active support labels on those five rows. Hence all their clocks are distinct and \(w_2\) is nonzero on both 5 and 6. Since \(Lu_1=0\) at row 6 and the adjacent diagonals are zero, the nonzero clock contrast makes \(A_{65}=0\): the actual \(L_{65}=(c_6-c_5)A_{65}\). Therefore both \(Au_1\) and \(A(Cu_1)\) vanish through physical six, including the actual tap from 5.

Write the genuine fourth/fifth representations
\[
 Au_1=f(C)\mathbf1+d\,q_1(C),\qquad
 A(Cu_1)=g_2(C)\mathbf1+d\,q_2(C),\qquad
 f=JG,\quad g_2=J(XG)=Xf-Jf,
\]
with \(q_1\) affine and \(q_2\) quadratic or less. The actual zero reads force \(q_1g_2-q_2f\) to vanish on the five distinct active labels. It has degree at most six and at least a double origin since \(G(0)=0\). If one of the five labels is numerical zero, its real active equations give \(q_1(0)=q_2(0)=0\), so the origin has multiplicity at least three. In either case \(q_1g_2=q_2f\) identically. Here \(G\ne0\) by the actual strict cubic reads, and \(q_1\ne0\) since otherwise \(f\) would vanish on five distinct labels in degree at most four.

If \(\gamma=0\), physical row 4, strictly before the pivot, is an active numerical-zero row by the first-cut theorem and the no-repeat hull test. Thus \(q_1\) is a nonzero multiple of \(X\) and \(q_2(0)=0\). It follows that \(Jf/f=X-q_2/q_1\) is affine, forcing \(f\), and hence \(G\), monomial. This is incompatible with the two nonzero strict roots \(u,v\).

If \(\gamma\ne0\), put \(H=\gcd(f,Jf)\). The reduced \(f/H\) divides the nonzero affine \(q_1\). If it is constant, \(Jf/f\) is affine, giving the monomial conclusion. Otherwise \(R_1=f/H\) is affine nonconstant with \(R_1(0)\ne0\), and the reduced \(Jf/H\) has degree two. Every distinct root of \(H\) is a root of \(Jf/H\) (at a common root where \(f\) has multiplicity \(k\), \(Jf\) has multiplicity \(k+1\)), so the simple-root hull of \(H\) has degree at most two. The coprime reductions of \(f,g_2\) give \(q_1=kR_1,\ q_2=k g_2/H\) for the same nonzero scalar \(k\). On each of the three distinct nonzero strict active clocks before 5, the actual equations and \(G+\gamma d=0\) give \(H=-kd=kG/\gamma\); use whichever reduced factor is nonzero there. Consequently \(G/H=R_1'+R_1H'/H\) equals a constant at these three clocks. If \(P_*\) is the simple-root hull, then \(P_*R_1'+R_1P_*H'/H\) has degree at most \(\deg P_*\le2\); the three reads therefore make that equality an identity, impossible because \(R_1(0)\ne0\) gives a genuine pole at zero.

Thus only \(G\) monomial can remain when \(\gamma\ne0\); if its exponent is \(m\), the true old fits force \(q_1=\gamma X/(m+1)\) identically and \(Au_1=Cu_1/(m+1)\). The *off-diagonal* original marked pairing \(\langle w_2,d\odot u_1\rangle_B=0\) is paid at \(7+3+3=13\). Its overlap is exactly within 5–6; the read at 5 is nonzero, so \(u_1\) is nonzero at 6 as well. The true \(Au_1=0\) at both rows would then require \(c_5=c_6=0\), contradicting distinctness. This proves the claimed physical exclusion.

### What adjacency at 6 and 7 would require

If \(r_1=6,r_2=7\), the earlier first-cut theorem forces \(\gamma=0\). Normalize \(G=K=X(X-u)(X-v)\); strict rows 4 and 5 are the two active numerical-zero copies. In the preceding notation \(q_1=\alpha X,\ q_2(0)=0,\ \alpha\ne0\). Let \(x=c_6,y=c_7\). If \(y\ne x\), the same actual adjacent-zero equation \(0=(Lu_1)_7=(y-x)A_{76}(u_1)_6\) gives \(A_{76}=0\), so \(Au_1,A(Cu_1)\) vanish also at 7. The already proved affine primitive comparison then forces the new read clock \(y\) (nonzero since both zero copies are used) to be one of \(u,v,x\). As \(y\ne x\), it repeats \(u\) or \(v\). The two zero \(Au_1\)-reads at its actual unequal pair would then force \(q_1(y)=0\), impossible. Hence \(x=y\ne0\). At those two sites, the actual primitive gives the precise strict tap
\[
                   A_{76}=\frac{\alpha x(d_7-d_6)}{K(x)}\ne0 .
\]
This follows by subtracting the zero read at row 6 from \(JK+d q_1\) at row 7 and using the first actual nonzero \(u_1\)-entry at 6 and the zero current diagonal. Both assertions reflect in the paid normalized opposite direction.

## The middle interior pivots straddle the tenth stage

**Result.** In the same real width-twenty nine-clock square-leak case with exactly eight zero diagonals and Schur rank zero, \(r_3\le10<r_4\). This is a necessary condition, not an exclusion of the rank-zero case. No arithmetic certificate is needed.

The obstruction is that a forward fifth starting at stage 11 or later leaves too little freedom for the genuine sixths with the same zero prefix. The two active rows at each abscissa count separately, even when their abscissae coincide.

Suppose \(r_3\ge11\), and take the actual \(u\in E_5\cap\ker L\) starting at \(r_3\) from the six-pivot flag. Its reads are \(G(C)\mathbf1+d\,p(C)\), with \(\deg G\le5,\deg p\le2\). The strict prefix of \(u\) contains at least nine active rows. Any actual \(z\in E_6\) vanishing on that prefix has reduced active reads \(R+dS\), of degrees at most \(6,3\), using \(d^2=\Sigma d-\Pi\). At each prefix clock \(GS-pR=0\). If both active rows at a clock belong to the prefix, then \(G,p,R,S\) all vanish there by the unequal reads, so the root has multiplicity at least two. Thus the determinant, of degree at most eight, is identically zero.

Divide \((G,p)\) by its polynomial gcd to get a relatively prime pair. It is nonzero, since the fifth is determined by its active reads. Every \((R,S)\) is a polynomial multiple of this pair. On the strict prefix each clock at which the pair fails to vanish at some actual row forces one linear factor of the multiplier, and these factors suffice. Multiply the relatively prime pair by their product to obtain \((G_*,p_*)\). All reduced pairs of prefix-zero sixths are polynomial multiples of \((G_*,p_*)\). Put
\[
 t=\max\{\deg G_*,\,3+\deg p_*\},
\]
omitting a zero component from the maximum. Since the original fifth is such a multiple, \(t\le5\).

If \(t\le4\), the polynomial \(G_*^2+\Sigma G_*p_*+\Pi p_*^2\) has degree at most eight. It vanishes on the prefix abscissae, with a double root when both active rows occur there, by the same two-read argument. It is identically zero, so \(p_*\ne0\) and \(h=-G_*/p_*\) is a polynomial: a rational root of the monic equation \(h^2-\Sigma h+\Pi=0\) lies in \(\mathbb R[X]\). Its complementary factor is \(\Sigma-h\). Their product is \(\Pi=\eta D_6\) of degree six and their sum has degree at most three, so both have degree three. In particular \(h\) has three distinct roots in \((0,1)\).

Now \(G=-hp\). The actual \(Au\) also vanishes on the prefix and belongs to \(E_6\), and its active scalar part after reduction is \(R=JG-\alpha\Pi\) for some \(\alpha\in\mathbb R\). The proportionality forces \(R=-hS\), so \(h\) divides \(JG\). The [anchored primitive lemma](ANCHORED-PRIMITIVE-DIVISIBILITY.md)
applied to \(G=-hp\) gives \(\deg p\ge3\): the three distinct
roots of \(h\) are nonzero, so its radical together with the anchor
has degree four. This contradicts \(\deg p\le2\).

Hence \(t=5\), and the reduced pair for any such sixth is an affine multiple of the reduced pair for \(u\). The full vector is the same affine multiple of \(u\): both sides vanish at the initial literal row, and the terminal axis alone is not in \(E_6\). For the latter fact, any \(E_6\) column supported only at the literal endpoints has zero reduced pair by the nine distinct abscissae and two unequal reads. Its model is then a multiple of \(\Pi\), whose initial value is nonzero unless the multiple is zero.

In particular \(Au=(\alpha+\beta C)u\). Its scalar model is \(JG=(\alpha+\beta X)G\). Here \(G(0)=0\) and \(G\ne0\); a pure \(d\,p(C)\) clearing nine active rows would have at least five distinct roots of \(p\). The anchored monomial corollary gives \(G=kX^n\), so \(JG=XG/(n+1)\) and \(Au=Cu/(n+1)\). The actual diagonal at \(r_3\) is zero, so \(c_{r_3}=0\). The vector \(Cu\) is nonzero by its scalar model but vanishes through \(r_3\). The genuine sixth starting at \(r_4\) is in \(\operatorname{span}(u,Cu)\) by the same prefix argument. Its read at \(r_3\) is zero, so it is a nonzero multiple of \(Cu\).

Finally \(Lu=0\) and the formula for \(Au\) give \(A(Cu)=C^2u/(n+2)\). At the first nonzero coordinate of \(Cu\), now \(r_4\), lower triangularity forces \(A_{r_4r_4}=c_{r_4}/(n+2)\ne0\), contrary to the pivot being a zero diagonal. Reflection gives \(r_4\ge11\).

### The paired prefix at the boundary

In the same chart, suppose \(r_3=10\) and the eight active rows strictly before \(r_3\) form four complete pairs. None of these pairs is at zero, the pivot itself has nonzero abscissa, and \(c_{r_4}\ne c_{r_3}\). The reverse statement applies at \(r_4=11\), with numerical zero replaced by numerical one. In particular adjacent central pivots of the same abscissa require a split pair among the first eight active rows and also among the last eight.

The two distinct cubic values at each pair force both reduced polynomials of a prefix-zero column to vanish at the four labels. The polynomial multiplying \(d\) has degree at most two for the fifth and at most three for a sixth, so it is zero in either case. Thus the anchored fifth is \(u=G(C)\mathbf1\) with \(G(0)=0\) and \(G\ne0\), and \(Au\) reads \(JG-\alpha\Pi\) on the active rows. It vanishes at the four paired labels and at \(r_3\), the latter because the current diagonal is zero. A zero abscissa in either place would give \(\alpha=0\) by \(JG(0)=0\) and \(\Pi(0)\ne0\). Then the four paired labels would be double roots of \(JG\), since \(G\) vanishes at them too. This is impossible in degree at most six.

Finally, the genuine sixth starting at \(r_4\) is also prefix-zero, so its active reads agree within each pair. If \(c_{r_3}=c_{r_4}\), its nonzero read at \(r_4\) would equal its zero read at \(r_3\).

### The two fifths at a common central abscissa

Suppose the two middle pivots are adjacent, at physical \(10,11\), and have the same abscissa \(\xi\). Take the anchored forward fifth \(u\) starting at 10 and the normalized opposite fifth \(w\) ending at 11. Write their active reads as \(G+d p\) and \(H+d q\), respectively, with scalar degrees at most five and \(d\)-coefficients of degree at most two. Then
\[
                      Gq+Hp+\Sigma pq=0
\]
identically. In particular \(u_{10}w_{10}=u_{11}w_{11}\), even though the two cubic values there differ.

Indeed, their pointwise product is zero except possibly on the one pair at \(\xi\). On each of the other eight pairs its reduction modulo \(d^2-\Sigma d+\Pi\) has zero coefficient of \(d\), by the two different cubic values. That coefficient has degree at most seven, so it vanishes identically. This uses the common fifth's degree bound and actual support, not a vanishing diagonal pairing of order fourteen.

Of the other eight abscissae, call a pair split if one row lies in \(2,\ldots,9\) and one in \(12,\ldots,19\). If there are exactly two split pairs, the three complete left pairs force \(p=0\) and the three complete right pairs force \(q=0\). Now \(G\) vanishes at the five labels represented on the left and at the literal abscissa 0. Since \(G\ne0\) and has degree at most five, 0 must be one of those five labels. Likewise 1 must be represented on the right. Thus a common central abscissa requires either at least four split pairs, or two split pairs with these specified endpoint occurrences; the zero-split case was excluded above.

If at least four pairs are split, neither \(p\) nor \(q\) can be zero. The polynomial identity would otherwise force both to vanish, but a pure \(G\) would have at least six distinct zero labels from the left side alone. When exactly four pairs are split, each side has two complete pairs. Thus \(p\) is a nonzero constant times the hull of the two complete left labels, and \(q\) is a nonzero constant times the hull of the two complete right labels. The same hulls divide \(G\) and \(H\), respectively. The functions
\[
                         h=-G/p,\qquad h^\ast=-H/q
\]
are therefore polynomials of degree at most three, and the identity above gives \(h+h^\ast=\Sigma\). At every split label \(t\) the left and right actual cubic values are \(h(t)\) and \(h^\ast(t)\), because the two fifths vanish there on their respective sides and their denominators are nonzero. In particular all four split labels are roots of \(h h^\ast-\Pi\), of degree at most six.

Neither 0 nor 1 can be split in this four-split case. At a split 0 the forward anchor \(G(0)=0\) would give \(h(0)=0\), contrary to \(\Pi(0)\ne0\). At a split 1 the opposite anchor \(H(1)=0\) gives the same contradiction.

**The central coupling is nonzero in the four-split case.** On the
active pairs the genuine sixth \(Au\) has reduced form \(R+dS\), where
\(R=JG-\alpha\Pi\), \(\deg S\le3\), and \(J\) is anchored at zero.
The two complete left pairs give \(R=S=0\) at their abscissae, since
\(Au\) vanishes at both sites of each pair and their cubic values
differ. Each split pair gives \(R+hS=0\) at its left site. Thus
\(R+hS=\lambda M\), where \(M\) is the monic hull of these six labels
and \(\lambda\) is a scalar.

The [common two-site interpolation argument](#the-middle-tap-is-nonzero-in-every-common-center-configuration)
below proves \(A_{11,10}\ne0\) for every split count,
with no endpoint placement assumption.

In fact \(\lambda\ne0\): otherwise the zero read at row 10 and
\(u_{10}=p(\xi)(d_{10}-h(\xi))\ne0\) would force \(S(\xi)=0\),
contrary to the nonzero read at row 11. Evaluating at zero now
shows \(\alpha=0\) exactly when zero is a complete left label.
In the opposite orientation the corresponding criterion is that one
is a complete right label. This leaves the nonzero-coupling case open.
These are written deductions within the four-split case, not a
stage-bound improvement or a Lean verification.


**Complete-endpoint reduction.** If zero is a complete left label,
then \(R=JG\) and \(\lambda\ne0\). Since \(G=-ph\) and \(\deg p=2\),
a degree at most four for \(G\) would force both \(JG\) and \(hS\)
to have degree at most five, contradicting \(\deg(\lambda M)=6\).
The complete left labels are double roots of \(JG\), since both
\(JG\) and its derivative \(G\) vanish there. Hence \(JG=p^2U\)
for a quadratic \(U\). If one is a complete right label, the
opposite primitive likewise has the form \(J^\ast H=q^2V\)
for a quadratic \(V\).

When both endpoint assignments hold, let \(Q\) be the monic hull of
the four split labels. Since \(S\) vanishes at the complete left
labels, write \(S=p\ell\), with \(\ell\) affine. After dividing the
six-label identity by \(p\) and absorbing its leading coefficient
into the nonzero \(\lambda\), the forward identity is
\[
                  \lambda pQ=(1-\ell\,\mathrm D)(p^2U),
                  \qquad \mathrm D=\frac{\mathrm d}{\mathrm dX}.
\]
With \(a=q(X-\xi)\), the polynomial \(apQ\) is a nonzero
multiple of the nine-label hull. Its product with \(X^j\) vanishes
at every quadrature node and has degree at most thirteen for
\(0\le j\le4\). Integrating by parts in the forward identity therefore
gives the five tests
\[
        \int_0^1 p^2U\bigl(aX^j+(\ell aX^j)'\bigr)\,\mathrm dX=0,
        \qquad 0\le j\le4.
\]
The endpoint term vanishes because \(p(0)=a(1)=0\). This is a
\(5\times3\) linear system for the coefficients of \(U\) that involves
none of the four split labels. The opposite system interchanges
the two complete-pair hulls and uses the opposite sign on the
derivative. These are necessary tests; they do not exclude the
complete-endpoint case or improve the unrestricted stage bound.

### Two nonendpoint abscissae determine the quadrature hull

This reduction only needs the nine-clock square-leak assumptions.
Let \(D_j\) be the monic orthogonal polynomial of degree \(j\) for
\(X(1-X)\,dX\), so \(D_6\) is proportional to the earlier normalized
Lobatto polynomial. Dividing the monic nine-label hull by \(X(X-1)\)
gives a monic septic \(T\) orthogonal to \(\mathcal P_4\) for this
measure: the degree-thirteen scalar quadrature integrates the hull
times \(\mathcal P_4\) to zero. By the three-term recurrence,
\[
                       T=(X-\tau)D_6-\kappa D_5.
\]
Here \(\kappa\ne0\), since no abscissa is a root of \(D_6\).
At each nonendpoint abscissa \(x\),
\(x=\tau+\kappa D_5(x)/D_6(x)\). Thus two distinct nonendpoint
abscissae uniquely determine \(\tau,\kappa\), and determine all
seven nonendpoint abscissae as the roots of \(T\).
In the both-complete-endpoint reduction, the nonendpoint root of
each of \(p,q\) fixes the entire hull. The central abscissa must
be one of its other five roots, and the four split abscissae are
then fixed. This uses no chronological information about those
four abscissae.

For the modified quadrature with weights
\(\omega_x=x(1-x)\sum_{c_i=x}b_i\) at the seven nonendpoint
abscissae, exactness holds through degree eleven. The relation
\(TD_5=0\) at the abscissae and the orthogonality of \(D_6\) to
degrees through five give
\[
            \sum_x\omega_x D_6(x)^2
            =\kappa\int_0^1 X(1-X)D_5^2\,dX.
\]
Indeed, \(XD_5-D_6\) has degree at most five. In the basis
\(D_0,\ldots,D_6\), all other entries of this discrete Gram matrix
agree with the continuous Gram, since their degrees are at most
eleven. Evaluation at the seven distinct roots of \(T\) is
invertible. Consequently all seven modified weights are positive
if \(\kappa>0\); exactly one is negative if \(\kappa<0\).
This is a sign statement about the modified weights, not the
original individual weights.

### Finite primitive reconstruction at fixed abscissae

For a complete endpoint in one orientation, fix the split hull
\(Q\) and write the monic complete-pair hull as \(p=X^2+kX\), with
\(k\ne0\). Absorb the nonzero \(\lambda\) into \(U\) to normalize the
identity to \(pU-\ell(2p'U+pU')=Q\). There are at most nine candidates
for the pair \((U,\ell)\) in this orientation.

To see this, set \(W=\ell U\), \(S=(1+\ell')U\). The identity is
\(pS-2p'W-pW'=Q\). At each root of \(p\), the value of \(W\) is
\(-Q/(2p')\), which is nonzero. Let \(w_0+w_1X\) be the interpolant
of these two values and write
\[
 W=w_0+w_1X+p(tX+r),\qquad
 S=H+3p'(tX+r)+pt,\qquad
 H=\frac{Q+2p'(w_0+w_1X)+pw_1}{p}.
\]
Here \(H=X^2+h_1X+h_0\) is fixed. If \(S=0\) its leading two
coefficients determine \(t,r\), and each candidate \(\ell\) has slope
\(-1\) and a root among the at most three real roots of \(W\).
Otherwise \(S=LX^2+vX+u\) is quadratic, where
\[
 L=1+7t,\qquad v=h_1+6r+4kt,\qquad u=h_0+3kr.
\]
The quotient \(W/S\) must be affine: its leading and constant
coefficients are \(t/L\) and \(N/L^2\), where
\(N=(r+kt)L-tv\). Its slope cannot be one; otherwise
\(W/S=\ell/(1+\ell')\) would be impossible. The remaining two
coefficient equations are
\[
 E=L^2w_0-Nu=0,\qquad
 F=L^2(w_1+kr)-tLu-Nv=0.
\]
The combination \(6E-3kF=A(t)r+B(t)\) is affine in \(r\).
Its two coefficients have leading terms \(-72k^2t^2\) and
\(36k^3t^3\), respectively. Clearing denominators in
\(A^2E(t,-B/A)\) gives a degree-seven polynomial with leading
coefficient \(-27216k^7\). It is divisible by \(L\): at \(L=0\),
\(6E-3kF=-N(6u-3kv)\), whose second factor is independent of
\(r\). Hence either \(A=B=0\), or substituting \(-B/A\) kills \(N\).
The quotient by \(L\) therefore has degree six and covers every
admissible \(t\) in the quadratic case.

At a root with \(A\ne0\), at most one \(r\) is possible. If
\(A=B=0\), that root counts at least twice in the sextic, and
\(E(t,r)=0\) gives at most two values of \(r\). Indeed its quadratic
coefficient is \(-3k(1+t)\); at \(t=-1\), \(N\) is independent of
\(r\) and the equation is linear or has no solution because
\(w_0\ne0\). This proves the bound of six in the quadratic case,
and nine including \(S=0\). These are candidates for the primitive
identity, not tableau candidates without further tests.

**Recovering the opposite model.** In the both-complete-endpoint
case, one need not take a Cartesian product of the two lists.
The split clock relations give \(hh^\ast=\eta D_6\pmod Q\), with
\(\eta\ne0\). Since \(D_6\) is nonzero at each split clock, each
candidate \(h=-G/p\) must be invertible modulo \(Q\). The opposite
cubic is then, up to a nonzero scalar, the unique degree-at-most-three
representative of \(D_6/h\pmod Q\). Take this representative
as \(h^\ast\) and form \(K=J^\ast(-qh^\ast)\). It must have degree six
and be divisible by \(q^2\).
The remaining opposite primitive identity is
\(K/q+\ell^\ast h^\ast=\lambda^\ast Q\), so \(\ell^\ast\) is the
unique degree-at-most-three representative of
\(-(K/q)/h^\ast\pmod Q\). Reject it if it is not affine or if
\(\lambda^\ast=0\). The normalization of either model merely rescales
its primitive identity and does not affect these tests. Thus at most
nine model pairs up to nonzero scales survive the primitive and
split-product tests at fixed complete and central abscissae, before
the joint moment and chronological tests.

**Calibrating the two central rows.**
Write \(F=JG,\ K=J^\ast H\), and use the two primitive identities
\(F/p+h\ell=\lambda Q\) and \(K/q+h^\ast m=\mu Q\).
All quantities in the next display are evaluated at the shared
central clock \(\xi\):
\[
 \frac{\lambda}{\ell}+\frac{\mu}{m}=0,\qquad
 \frac{F}{p}+\frac{K}{q}=0,\qquad
 \frac{FK}{pq\ell m}=\Pi,\qquad
 \frac{b_{11}}{b_{10}}=\frac{m}{\ell}.
\]
In fact the zero reads of \(Au,Nw\) give
\(d_{10}=-F/(p\ell)\), \(d_{11}=-K/(qm)\). The other two central
reads of these primitives are nonzero, so \(\ell,m\) are nonzero.
Taking the sum and product of \(d_{10},d_{11}\) gives the first
and third identities, using \(\Sigma=h+h^\ast\).
For the weight ratio, write \(t=A_{11,10}\ne0\).
Then \(t u_{10}=(d_{11}-d_{10})p\ell\) and
\((b_{11}/b_{10})t w_{11}=(d_{10}-d_{11})qm\).
Insert \(u_{10}=-\lambda pQ/\ell,\ w_{11}=-\mu qQ/m\) and the
first identity to get the stated ratio. The zero first cubic
pool then yields \(F/p+K/q=0\).
The ratio is not \(-1\), since the central scalar pool is nonzero.

For a pair of independently normalized model candidates, the first
identity fixes their relative scale, while the product test is
scale invariant once \(hh^\ast=D_6\pmod Q\) is normalized.
After fixing the relative scale, the second identity and the test
\(d_{10}\ne d_{11}\) are additional local checks. These need no
weighted sum over the other stages.

### Joint moment constraints at the middle pair

The forward and opposite scalar models cannot be chosen independently.
Write \(N=B^{-1}A^{\mathsf T}B\) in physical coordinates and retain the
forward variable \(X\). The zero diagonals at 10 and 11 make \(Au\)
vanish through 10 and \(Nw\) vanish from 11 onward. Triangularity
preserves these disjoint supports for \(A^2u\) and \(Nw\). Their scalar
models are \(JG,J^\ast H\) and \(J^2G,J^\ast H\), respectively.
The opposite fifth and sixth are in the common normalized bands, so
the original weighted pairing applies. At total grades \(12,13,13\)
it gives
\[
\int_0^1 JG\,J^\ast H=0,\qquad
\int_0^1 XJG\,J^\ast H=0,\qquad
\int_0^1 J^2G\,J^\ast H=0.
\]
This argument needs neither the split count nor the endpoint
assignments. Integration by parts identifies the reflected third
equation with the same equation.

More generally, a physical product supported only at abscissa
\(\xi\) pairs to zero after a mark by \(C-\xi I\). The support of
\(u\odot w\) is confined to rows 10 and 11, and that of
\((Au)\odot w\) to row 11. The same grade budget therefore gives
\[
\int_0^1 (X-\xi)^j GH=0\quad(1\le j\le3),\qquad
\int_0^1 (X-\xi)^j JG\,H=0\quad(1\le j\le2).
\]
The reflected marked equations hold as well. The unmarked
\((Au)\odot w\) pairing is instead nonzero in the four-split case:
it equals \(b_{11}A_{11,10}u_{10}w_{11}\).

With both endpoints complete, the two unmarked moments also
give exact tests before solving any tableau equations. In the
following right-hand sides all factors are evaluated at \(\xi\);
\(\beta_\xi=b_{10}+b_{11}\) comes from scalar quadrature:
\[
 \int_0^1 GH=\beta_\xi pq(hh^\ast-\Pi),
 \qquad
 \int_0^1 FH=\beta_\xi qF\frac{\lambda Q}{\ell}.
\]
Indeed, the pair law makes \((d-h)(d-h^\ast)=hh^\ast-\Pi\)
at each central site, so summing \(u\odot w\) gives the first
identity. For the second, let the two central cubic reads be
\(d_{10},d_{11}\). The only nonzero contribution is the row-11
read of \(Au\) times that of \(w\), with weight \(b_{11}\).
These reads are \(p\ell(d_{11}-d_{10})\) and
\(q\lambda Q/\ell\), respectively. The zero mean of the central
cubic gives \(b_{11}(d_{11}-d_{10})=-\beta_\xi d_{10}\);
the zero row-10 read of \(Au\) gives \(F=-p\ell d_{10}\).
This gives the second identity, whose right-hand side is nonzero.
Both equations use only the already reconstructed model pair and
weights, not the rest of the matrix or the ordering of the other
complete pairs.

In the both-complete-endpoint case, substitute \(JG=p^2U\) and
\(J^\ast H=q^2V\). The first two disjoint-support equations force
\(UV\) to change sign at least twice in \((0,1)\): otherwise a
constant or a linear factor makes the product of one sign, and
integration against the positive-a.e. weight \(p^2q^2\) is nonzero.
In particular, the two quadratics cannot be proportional. For fixed
\(p,q,U\), the three disjoint-support equations are rows of a
homogeneous system for \(V\). At column \(k=0,1,2\), the rows are
\[
\int_0^1 p^2q^2 U X^k,\qquad
\int_0^1 p^2q^2 U X^{k+1},\qquad
\int_0^1 q^2 J(p^2U) X^k .
\]
They can be stacked with the five opposite moment rows above:
the combined matrix has rank at most two. The marked equations
also give linear rows in \(V\), using \(H=-(q^2V)'\). None of
these rows needs the four split labels as inputs.

Finally, at either complete left label \(t\), differentiate
\((1-\ell\,\mathrm D)(p^2U)=\lambda pQ\):
\[
                    -2\ell(t)p'(t)U(t)=\lambda Q(t)\ne0.
\]
Thus \(U\) and \(\ell\) are nonzero at both complete left labels;
the opposite identity gives the corresponding guard for \(V\).
The endpoint guards apply separately in either orientation. These
are necessary conditions, not an exclusion of the chart.

### Complete endpoints cannot have central abscissa one half

Suppose both endpoints are complete, the other complete labels
are \(a,1-a\) in the left and right orientations, and the central
abscissa is \(1/2\). This symmetry is assumed only for the abscissae,
not for the tableau or its scalar models. The case is impossible.

Write \(F=JG=p^2U\), \(K=J^\ast H=q^2V\). The true \(A^2u\) vanishes
through 11, since \(Au\) is zero through 10 and the diagonal at 11
is zero. Its active scalar part after reducing the square defect is
\(JF-D\Pi\), where \(D\) is affine by the seventh pure band.
Both cubic values occur at each of \(0,a,1/2\) among those zero
reads, so \(JF-D\Pi\) vanishes at the three abscissae. At zero this
forces \(D(0)=0\). Eliminating the slope gives the linear constraint
\[
        \tfrac12 D_6(1/2) JF(a)-aD_6(a)JF(1/2)=0 .
\]
The same argument in the reflected variable puts \(K(1-X)\) in
the same constrained space of \(p^2\) times quadratics, because
\(D_6(1-X)=D_6(X)\).

Apply the joint moments to the tensor product of these two
two-dimensional spaces. In particular, the six bilinear forms
with integrands
\[
 FK,\quad (X-\tfrac12)FK,\quad (JF)K,\quad
 (X-\tfrac12)F'K',\quad (X-\tfrac12)^2F'K',\quad
 (X-\tfrac12)^2FK'
\]
all vanish on the actual pair, using \(F'=G\) and \(K'=-H\).
The [exact polynomial replay](../tools/check-dirk14-mirror-primitives.py)
shows that these forms have rank four at every admissible \(a\).
It divides the trace row on \((p^2,Xp^2,X^2p^2)\) by
\(a(2a-1)\), nonzero here, and checks the three resulting coefficients
have constant gcd. For each nonzero pivot coefficient \(v_k\), use
the basis obtained by subtracting the pivot component from the
other two columns. The gcd of three specified maximal minors
in that basis is a nonzero constant times \(v_k^4\).
Thus some basis has full rank at every admissible \(a\).
This forces the actual tensor to vanish although both primitives
are nonzero. No other assignment of abscissae is excluded by
this calculation.

The nonmirrored assignments at central abscissa \(1/2\) are
also impossible. Write \(a\) for the other left complete label and
\(1-b\) for the other right complete label. Here \(b\ne a\) (not
mirrored) and \(b\ne1-a\) (distinct physical labels). In the
two-abscissa hull, \(T(1/2)=0\) forces \(\tau=1/2\). With
\(M=D_5/(X-1/2)\), all other roots occur in reflected pairs.
The condition at \(a\) determines \(\kappa=D_6(a)/M(a)\);
\(M(a)\ne0\) since \(D_6(a)\ne0\). It follows that
\[
     \frac{M(a)D_6(b)-D_6(a)M(b)}
          {(b-a)(b-(1-a))}=0.
\]
The quotient is a polynomial, quartic in \(b\) at admissible
\(a\). The two trace spaces are now evaluated at \(a\) and at
\(b\) in their respective anchored variables.

Take the common three rows with integrands \(FK,(X-1/2)FK,(JF)K\),
and append either \((X-1/2)^2F'K'\) or \((X-1/2)^2FK'\).
These give two maximal minors. Divide each by
\(v_0(a)^2v_0(b)^2\), where \(v\) denotes the divided trace row.
This is exact polynomial division. To see why the divided minors
remain necessary even if one of these pivots is zero, the wedge
of the two pivot-basis vectors is the pivot coefficient times the
same trace normal, up to sign. On the tensor basis each change-of-basis
determinant enters squared. Thus the divided minors equal those
formed with any other nonzero pivots and divided by their squares.
The constant gcd of the trace coordinates guarantees such pivots.

The same exact replay takes the two resultants in \(b\) of these
divided minors with the quartic. Both have degree 176 in \(a\),
and their gcd is constant over the rationals. Thus no values on
the nonmirrored branch satisfy both necessary rank conditions.
Together with the mirrored case, this excludes central abscissa
\(1/2\) in the both-complete-endpoint four-split chart; it does not
exclude other central abscissae.

### Only finitely many abscissa assignments remain with complete endpoints

Keep the four-split case with both complete endpoints, and now
allow any shared central abscissa \(c\). As before, let \(a,1-b\)
be the other complete labels in physical coordinates. The two
seventh-primitive constraints take the same form as above, with
\((a,c)\) on the left and \((b,1-c)\) in reflected coordinates.
For a complete label \(z\) and central label \(d\) in one orientation,
divide the trace row on \(p_z^2\mathcal P_2\), \(p_z=X(X-z)\), by
\(zd(z-d)\). The division is polynomial and the divisor is nonzero
at the actual clocks. The trace is nonzero: the evaluations of
\(J(p_z^2U)\) at \(z,d\) are independent already on affine \(U\).
Indeed their ratios on \(U=X\) and \(U=1\) are weighted means of
\(X\) between zero and the respective abscissae. They are strictly
increasing on each side of zero and have opposite signs across
zero. Thus the same pivot-independent divided tensor minors still
apply. Use the two minors chosen in the centered proof, replacing
the marks \(X-1/2\) by \(X-c\).

For elimination, write
\(W(X)=D_5(X)D_6(c)-D_6(X)D_5(c)\).
The two-abscissa identity implies \(W(a)\ne0\).
The following polynomial, evaluated at \(X=1-b\), must vanish:
\[
 \frac{[W(a)/(a-c)](X-c)D_6(X)-D_6(a)W(X)}
      {(X-a)(X-c)} .
\]
In fact the numerator is a scalar multiple of the recovered septic,
and both displayed factors divide it identically as a polynomial in
the parameters. The quotient has separate degrees at most five in
\(a,b\). Each divided minor has separate degrees at most 22 in
\(a,b\): the divided trace coefficients have degree at most seven
in the complete label, the hull square adds two, and division by
the pivot square removes fourteen in each label. Thus the two
resultants in \(b\) have degrees at most 220 in \(a\).

The [exact replay](../tools/check-dirk14-mirror-primitives.py)
specializes \(c=1/3\) and works modulo 1009. Both inner resultants
retain degree 220 and are coprime. This proves that their resultant
in \(a\), a polynomial in \(c\), is nonzero over the rationals:
all the degrees used for specialization are retained. The
reductions commute with the polynomial divisions; their divisors
are monic in the divided variable or have a coefficient that is a
unit at the chosen prime. Every actual triple of abscissae makes
the two inner resultants vanish, so its central abscissa is among
the finitely many roots of the outer resultant.

It remains to rule out an entire family of outer labels over one
of those roots. Fix the other complete left label at \(a=1/3\)
instead of fixing the central label, and keep \(c\) as a variable
in the same two inner resultants. The two degrees in \(b\) remain
22 for the divided minors and five for the quotient of the septic;
thus taking these resultants commutes with this specialization.
The exact rational replay finds that their gcd in \(c\) is the
monic factor \(D_6(c)^{10}\). Since \(D_6(c)\) cannot vanish at an
actual clock, the two inner resultants cannot both be identically
zero as polynomials in \(a\) at any admissible \(c\).
At least one therefore restricts \(a\) to at most 220 values.
For each \((a,c)\), the quintic restricts \(b\) to at most five
values, and the nine-abscissa hull then determines the four
remaining labels. This gives finitely many full abscissa
assignments, not an enumeration or exclusion of those assignments.

**Central roots of the preceding Jacobi polynomial are excluded.**
Besides the already excluded \(1/2\), the roots of \(D_5\) have the
irreducible polynomial
\(66c^4-132c^3+84c^2-18c+1\). In \(2c-1\) coordinates this is
proportional to \(33Z^4-30Z^2+5\). It has no rational value of
\(Z^2\) at a root; a quadratic factorization with opposite
nonzero linear coefficients would require equal constant
coefficients with square \(5/33\) after making it monic.
The replay evaluates the same two inner resultants at the
residue \(c=403\) modulo 1009, where the quartic vanishes but
\(D_6\) does not. Both retain degree 220 and have constant gcd.
Thus their outer resultant cannot vanish identically modulo
the quartic over \(\mathbb Q\): the reduction is defined and
the degrees are unchanged in this specialization. By
irreducibility none of the four quartic roots can be an
actual central abscissa. This supplements the elimination
of \(c=1/2\); it does not yet enumerate the other roots of
the outer resultant.

**Remove the Lobatto factor before the outer elimination.**
Both inner resultants have the factor \(D_6(c)^{10}\) identically
in \(a\), not only at the fixed sample. Work first over the field
of rational functions in \(a\). At a root \(c_0\) of \(D_6\), the
quintic in physical coordinates becomes a nonzero multiple of
\(D_6(X)/(X-c_0)\), by substitution in its numerator. Its five
simple roots continue as formal power series in \(c-c_0\).
On each branch the two arguments \(b\) and \(1-c\) of the
reflected trace start at distinct roots of \(D_6\), so every
component of that trace vanishes to first order or higher.
A divided tensor minor is homogeneous of degree two in each
trace normal: this follows from the wedge of the two kernel
basis vectors and the squared determinant in the tensor
change of basis. The assertion is polynomial even at a zero
trace, since with universal trace coordinates the pivot
quotients agree and their possible denominators are coprime.
Thus each of the five branch values has order at least two,
giving the tenth power in their resultant. Equivalently,
after taking the remainder of a divided minor modulo the
quintic, one can remove \(D_6(c)^2\) from its coefficients over
the local ring at each Lobatto root before taking the norm.

The inner resultants have degree at most 220 in \(c\) as well
as in \(a\). For the \(c\)-bound, the divided trace has degree
at most five in its central argument and its constant-coordinate
pivot has degree five. In the determinant replace the second row
by the \(XFK\) row using the first. Only the final row has a mark
that adds degree in \(c\) (at most two); normalizing the two pivots
then gives degree at most \(40+2-20=22\). The quintic has
degree at most five in \(c\). Removing the Lobatto factor
therefore reduces the degree bound in \(c\) to 160 for each
inner resultant. It produces a nonzero outer resultant of degree
at most \(70400\) in \(c\), with no loss at an actual abscissa.

### Finite reconstruction and linear realization

A surviving abscissa assignment and a projective pair of primitive
models determine the stage weights up to the ordering of the two
cubic values at each complete label. Indeed, the central
calibration fixes the relative model scale. Thus the cubic-pair
law determines every pair of defect values up to the same
overall nonzero scale, which drops out of the weight equations.
At each split label, the two branches specify their physical
order; at the center the two primitive zero reads specify it.
Each complete pair contributes only two possible orders, provided
its quadratic has distinct real roots.

The scalar weight pool at each abscissa is the integral of its
Lagrange basis polynomial by quadrature. Subtract the known
literal weight \(1/56\) at zero and one to get the active sum
\(\beta_x\). For ordered distinct normalized cubic values \(d',d''\)
there, the original mean-zero condition uniquely gives weights
\[
          \frac{\beta_xd''}{d''-d'},\qquad
          -\frac{\beta_xd'}{d''-d'}.
\]
Hence at a fixed physical chronology there are at most
\(9\cdot2^4\) weight candidates per abscissa assignment, all
algebraic. The central coupling is also determined by each
candidate: it equals \(-\ell^2(d_{11}-d_{10})/(\lambda Q)\) at the
central clock, with numerator and denominator in the same model
scale.

The overall cubic scale is fixed too. At physical row two,
\(c_1=0\), \(c_2\ne0\), and \((A\mathbf c)_2=c_2^2/2\), so
\(A_{22}=c_2/2\) and \(d_2=c_2^3/6\). Thus the assigned nonzero
second cubic root fixes the scale before the matrix is sought.
The analogous calculation with \(N\) at physical row 19 fixes
the nonzero ratio between the true reflected and forward cubics.

With the weights and defects fixed, require both primitive actions
through input grade five: for a column of grade \(j\le5\), the
image under \(A\) or \(N\) belongs to grade \(j+1\) and has scalar
part \(J\) or \(J^\ast\), respectively, of the input's scalar part.
At grade six the only additional test is the bilinear identity
\[
        v^{\mathsf T}B A w
        =\int_0^1 g(X)(Jf)(X)\,dX ,
\]
where \(g,f\) are the scalar parts of \(v,w\), respectively.
If \(w\) has grade at most five, the forward action and the
weighted output identity already give this equation. If \(v\)
has grade at most five, the reverse action does the same, using
\(\int (J^\ast g)f=\int g Jf\). Thus only the three new
columns \(C^6\mathbf1,C^3d,d^{\odot2}\) on each side need to be
paired: at most nine scalar equations, with target zero except
for the first pair, whose target is \(1/98\).
No grade-seven image-membership check is needed. All these
equations are linear in \(A\). The defining cubic equation,
triangularity, known zero entries and central tap are linear as
well. The chart's two central commutator equations can also be
included linearly, since the inner images in \(A^2u\) and \(N^2w\)
are fixed. The following observation shows that no higher order
equations need to be imposed on a solution of the primitive-action
equations. Separate requirements defining the chart, such as its
rank and nonzero conditions, still need to be checked.

**Why these linear equations suffice for order fourteen.**
Check the scalar quadrature through degree thirteen and the square
output pools \(\mu_2(x)=\rho/P_\Lambda'(x)\) on the finite data
before solving for \(A\). For a polynomial in \(X,d\), give
\(X\) degree one and \(d\) degree three. In weighted degree at
most thirteen, the weighted stage sum agrees with the integral
of the \(d\)-free part. For \(d\) this follows from
\(\mu_1(x)=0\) at each clock; for \(d^2\) it follows from the
cofactor identity against polynomials of degree at most seven.
The pair law gives \(\mu_3=\Sigma\mu_2\) and
\(\mu_4=(\Sigma^2-\Pi)\mu_2\), so their allowed scalar multipliers,
of degrees at most four and one respectively, again give zero.
There are no higher powers to consider.

For any rooted tree with at most fourteen vertices, choose a
vertex whose removal leaves components of at most seven vertices.
Such a vertex is found by moving towards a component containing
more than half the vertices until there is none. If all components
have at most six vertices, keep the original
parent-child orientation on every edge, but sum over the stage
indices starting at the ends and finishing at the chosen vertex.
When a component is attached across an edge in the original
direction, its contribution is acted on by \(A\). Across an edge
in the opposite direction it is acted on by \(N\): the identity
\(b_i A_{ij}=b_j N_{ji}\) transports the output weight from the
original root to the chosen vertex. Contributions multiply
entrywise at each vertex.

A component of \(k\) vertices has grade at most \(k-1\) before
the attaching edge acts. Thus every edge uses only the assumed
actions on grades zero through five. At the chosen vertex the
resulting product has weighted degree at most thirteen. Taking
its scalar part replaces \(A,N\) by \(J,J^\ast\); the final
weighted sum then integrates that scalar part. The result is the
volume of the region in the unit cube with each child's variable
at most its parent's. Indeed, either order of elimination
integrates the same region: conditioning on the attachment
variable integrates over \([0,X]\) or \([X,1]\) according to the
original edge direction. Integrating instead in the original
rooting gives \(1/t!\) by the tree-factorial recursion.

In the remaining case an edge splits a fourteen-vertex tree
into two seven-vertex components. Contract each component
toward its endpoint on that edge, retaining all the original
orientations. Every edge inside a component acts on input grade
at most five, and the two contracted columns have grade at most
six. The final contraction, with \(v\) on the parent side, is
exactly \(v^{\mathsf T}B A w\). The displayed bilinear identity
therefore supplies the remaining scalar integral. This proves
all ordinary order conditions, including nonlinear ones, without
forming any actual grade-seven columns. At general odd order
\(2m+1\), the vertex argument uses input grades through \(m-1\);
at even order \(2m\), input grades through \(m-2\) and the one
type of bridge pairing at grade \(m-1\) suffice.

**The cut identity does not require invertible weights.**
The root-side half is a linear functional on the attaching
column. Start its coefficient vector at \(\mathbf b\), multiply
entrywise by the contributions of side branches at each vertex,
and apply \(A^{\mathsf T}\) at each edge along the path to the
cut. Stop before applying the cut edge; if the resulting
coefficient vector is \(\mathbf m\), its contraction with the
child half \(w\) is \(\mathbf m^{\mathsf T}\!Aw\). This is just
a regrouping of finite sums and works over any commutative ring.
Here \(\mathbf m=Bv\) gives the weighted-adjoint formula above.
In a chart with zero weights a scalar-model criterion would
still need compatible models for these functionals; it cannot
assume that they are all of the form \(Bv\).


**Eliminating the matrix entries by triangular interpolation.**
Introduce coefficients for the pure parts of the two grade-five
actions. With these coefficients temporarily specified, the
action equations for \(M=BA\) take the form
\(MU=Y,\ M^{\mathsf T}V=Z\), where the columns of \(U,V\)
are fixed input bases. The columns of \(Y,Z\) depend affinely
on the pure coefficients. To solve the two equations, first
solve \(M^{\mathsf T}V=Z\) column by column under lower
triangularity and the prescribed diagonal zeros, obtaining
\(M_0\). This step uses only suffixes of \(V\).

Choose a basis \(f_i\) of \(\ker V^{\mathsf T}\) with distinct
first nonzero coordinates \(i\). The differences of possible
matrices are exactly \(\sum_i f_i r_i^{\mathsf T}\), where
\(r_i\) is supported on the prefix through \(i\), or through
\(i-1\) when the diagonal there is prescribed zero. For the
forward equation, first require \(V^{\mathsf T}Y=Z^{\mathsf T}U\).
This lets us expand \(Y-M_0U\) in the fixed basis \(f_i\).
If its coefficient row for \(f_i\) is \(s_i^{\mathsf T}\),
solve \(r_i^{\mathsf T}U=s_i^{\mathsf T}\) on that prefix. These
are ordinary prefix row-space tests, independent for each
\(i\). The representation of the differences follows because
a combination of the \(f_i\) first appears at its earliest
nonzero pivot, so the support restriction of a column holds
exactly when it permits all its pivot terms.

These suffix and prefix solves eliminate the triangular matrix
entries using only fixed coefficient matrices. The remaining
equations, including the nine bridge entries, can then be imposed
on the pure coefficients and the surviving nullspace parameters;
known strict taps may be imposed there too. For fixed action
images the number of free matrix parameters before those extra
equations is the sum, over the first pivots of
\(\ker V^{\mathsf T}\), of the row-nullities of the corresponding
prefix matrices of \(U\). This is an exact solver reduction, not
a feasibility claim for any of the remaining candidates.

### A fourth pivot cannot border the middle pair

In the same four-split case, the previous interior zero \(r_2\)
cannot be physical 9, and the next interior zero \(r_5\) cannot
be physical 12. Thus the remaining central four-split layouts
satisfy \(r_2\le8\) and \(r_5\ge13\). This is a positional
exclusion, not an exclusion of the full case.

Suppose \(r_2=9\). Take its actual anchored fourth \(v\in\ker L\),
where \(L=CA-AC-A^2\), starting at 9. Write its active components
as \(F+dQ\) with \(\deg F\le4,\deg Q\le1\), in the common
normalized fourth space. If row 9 is the earlier row of a split
pair, all through8 include both complete left pairs and three
split rows, at five different abscissae. The complete pairs
force \(Q=0\); then the five abscissae force \(F=0\), contrary
to \(v_9\ne0\).

Otherwise row 9 belongs to a complete left pair, at abscissa
\(\ell\). The other complete left pair, at \(k\ne\ell\), gives
\(F(k)=Q(k)=0\) from its two earlier rows. On the earlier row of
each of the four split pairs, \(d=h\) by the established
factorization. Thus \(F+hQ\), of degree at most four, vanishes
at those four distinct abscissae and at \(k\). It is identically
zero. Hence \(Q\ne0\) and is proportional to \(X-k\).
At the central abscissa \(\xi\) it is nonzero, and
\[
 v_{10}=Q(\xi)(d_{10}-h(\xi))\ne0
\]
by the corresponding nonzero component of \(u\).

The three diagonal entries at 9, 10 and 11 are zero. Therefore
\((Av)_9=0\) and \((A^2v)_{10}=0\); the actual equation
\((Lv)_{10}=0\) gives
\((\xi-\ell)A_{10,9}v_9=0\), hence \(A_{10,9}=0\).
Now \(Av\) vanishes through10, so \((A^2v)_{11}=0\).
The next component of \(Lv=0\) gives \(A_{11,9}=0\), and thus
\((Av)_{11}=A_{11,10}v_{10}\ne0\) by the already proved
nonzero central coupling.

Pair \(d\odot Av\) with the actual opposite fifth \(w\).
The cubic has zero scalar model, and the total grade
\(3+(4+1)+5=13\) is paid by ordinary order fourteen.
Yet the pairing is supported only at 11 and equals
\(b_{11}d_{11}A_{11,10}v_{10}w_{11}\ne0\).
This proves \(r_2\ne9\). Reflection gives \(r_5\ne12\) in the
common normalized spaces. No over-budget cubic-marked
fifth/fifth pairing is used.

### A one-row gap cannot finish a complete pair

In this same exact four-split case, if \(r_2=8\), then rows 8 and 9
have different clocks. The reflected assertion holds for \(r_5=13\)
and rows 12 and 13. This does not exclude a fourth pivot at row 8
with a different clock at row 9.

Otherwise rows 8 and 9 are a complete left pair at \(\ell\). Take the
actual anchored fourth \(v\) starting at row 8 and write its reduced
active reads as \(F+dQ\), with degrees at most four and one.
The other complete left label and the four earlier split rows force
\(F+hQ=0\), exactly as in the bordering-pivot argument, with \(Q\) a
nonzero linear polynomial whose root is that other complete label.
In particular \(v_{10}\ne0\).

Let \(z=Av\). It vanishes through row 8 because the current diagonal is
zero. At row 9 the commutator \(CA-AC\) vanishes on \(v\) because the
two donor clocks agree. Thus \((Lv)_9=0\) reads \(A_{99}z_9=0\).
The diagonal at 9 is nonzero by the consecutive interior pivot
positions \(r_2=8,r_3=10\), so \(z_9=0\).

At row 10, \((A^2v)_{10}=0\). The equation \((Lv)_{10}=0\)
multiplies the combined contribution from rows 8 and 9 by
\(\xi-\ell\ne0\), so \(z_{10}=0\).
The same equation at row 11 kills the combined contribution
from 8 and 9 there, leaving \(z_{11}=A_{11,10}v_{10}\ne0\).
The paid grade-thirteen pairing of \(d\odot z\) with \(w\) now
has just the nonzero term \(b_{11}d_{11}z_{11}w_{11}\), a contradiction.
Reflection gives the opposite exclusion.

### The one-row gap cannot contain two split rows

In the same four-split case, if \(r_2=8\), at least one of rows 8 and
9 belongs to a complete left pair. The reflected constraint holds
for \(r_5=13\) and rows 12 and 13. Together with the preceding
exclusion, this leaves only different clocks with at least one
complete pair represented at the two positions in question.

Suppose both rows 8 and 9 are split. The rows before 8 include both
complete left pairs and two of the split labels. The actual anchored
fourth \(v\) starting at 8 has reduced reads \(F+dQ\), with
\(\deg F\le4\), \(\deg Q\le1\). The two complete pairs force
\(Q=0\). The nonzero quartic \(F\) has roots at all four earlier
labels and at the literal origin. Since the split labels cannot be
zero, one of the complete labels is zero; denote the other by \(k\).

Both actual primitives \(Av,A^2v\) vanish through row 8, since the
diagonal at 8 is zero. The reduced scalar part of \(Av\) is \(JF\).
That of \(A^2v\) is \(J^2F-\theta\Pi\) with \(\theta\) constant.
The complete pair at zero forces \(\theta=0\), because the
anchored primitive vanishes at zero and \(\Pi(0)\ne0\).
Consequently \(F,JF,J^2F\) all vanish at 0 and \(k\). For monic
\(F\), writing \(M=X(X-k)\), these multiplicities give
\[
                 J^2F=M^3/30,\qquad JF=M^2M'/10 .
\]

The two primitives have reduced \(d\)-coefficients of degrees at
most two and three, respectively. Both coefficients vanish at
the two complete labels, so they have the form \(\alpha M\)
and \(M\ell\), with \(\ell\) affine. Here \(\alpha\ne0\):
otherwise \(JF\) would have, besides the two double roots at
the complete labels, three distinct split roots through row 8,
which is impossible in degree five.

At those three split labels the primitive reads are both zero on
the earlier active site. Eliminating its actual cubic value gives
\(\alpha J^2F-\ell JF=0\) at each of the three labels. After
division by \(M^2\), the resulting quadratic
\[
                       \alpha M/30-\ell M'/10
\]
must therefore vanish identically. But at \(X=k/2\) the second
term vanishes and the first does not. This proves the exclusion.
No commutator equation or additional order conditions are needed
for this last case.

### If the fourth pivot is followed by a second completed pair

Continue to assume \(r_2=8\). If rows 8 and 9 finish different
complete left pairs, their clocks are \(a,b\) respectively. Then
\(a,b\ne0\) and the left split polynomial \(h\) must be a nonzero
scalar multiple of \(X^m\), \(1\le m\le3\). The next section rules out
this remaining possibility.

Indeed before row 8 all four split clocks and the first copy of
each complete clock have occurred. Write the fourth's active
reads as \(F+dQ\) and the actual primitive's as \(JF+dS\).
Then \(F+hQ\) vanishes at the four split clocks and at zero:
if zero is a complete left clock its first copy gives \(Q(0)=0\)
from \(F(0)=0\), and otherwise \(G(0)=0\) and \(p(0)\ne0\)
give \(h(0)=0\). Hence \(F=-hQ\). The nonzero read at row 8
now gives \(a\ne0\), \(Q(a)\ne0\), and \(h(a)\ne0\):
at its first copy the cubic had to equal \(h(a)\).

If \(b=0\), the first active zero-clock row gives \(S(0)=0\):
its \(Av\) read is zero, its cubic value is nonzero, and \(JF(0)=0\).
Hence the \(Av\) read at the second copy, row 9, is also zero.
Then \(JF+hS\) vanishes at all six left clocks, so it vanishes
identically in degree at most five. The two complete pairs give
\(S\) proportional to \(X(X-a)\), and \(Q\) is proportional to \(X\).
It follows that \(JF\) is proportional to \((X-a)F\), impossible
by the anchored monomial corollary since \(a\ne0\).

If \(b\ne0\), then \(JF+hS\) vanishes at the four splits, at
the complete clock \(a\) and at zero. Hence \(JF=-hS\).
It follows that \(S\) is a nonzero multiple of \(X(X-a)\):
the complete pair gives the root \(a\), and the anchored primitive
lemma gives the root zero and all factors of the radical of \(h\).
Since \(h(a)\ne0\), the only possible irreducible factor is \(X\),
giving the stated monomial. If \((Av)_9=0\) then the
second complete pair would give \(S(b)=0\), which is impossible.

If instead exactly one of rows 8 and 9 finishes a complete left
pair, the *other* complete left pair must be at clock zero.
To see this, let \(a\) be the clock completed at row 8 or 9 and
\(k\) the one already complete through row 7. The prefix through
7 contains three split clocks, the pair at \(k\), and one active
site at \(a\).

If \(a=0\), the earlier origin site and the complete pair at \(k\)
force two different roots of \(Q\), so \(Q=0\). Then \(F\) has five
roots (the three split clocks and \(a,k\)), impossible in degree four.
If instead both \(a,k\ne0\), we have \(h(0)=0\). The three split
clocks, \(k\), and zero give five roots of \(F+hQ\), which must
therefore vanish identically. Row 8 cannot then be the fourth
split row, since \(v_8\) would vanish there. It must complete the
pair at \(a\).

Now \(Av\) vanishes through row 8, so \(JF+hS\) vanishes at the
three earlier split clocks, both complete left clocks, and zero.
These six roots force \(JF=-hS\). The complete pairs give two
roots \(a,k\) of \(S\), and the anchored primitive lemma gives a third
root at zero. But \(S\) is nonzero and at most quadratic. This excludes the case
\(a,k\ne0\), leaving \(k=0\) as claimed. The argument reflects.

### Only the mixed border with an earlier complete origin survives

The two-completion case with \(a,b\ne0\) is also impossible.
Consequently, for \(r_2=8\), one of rows 8 and 9 is split and the
other completes a nonzero pair, while both active origin rows
occur before row 8. The reflected statement holds for \(r_5=13\).

In the nonorigin case just reduced to \(h\) proportional to \(X^m\),
the first copy of \(b\) already occurs before row 8, so its \(Av\) read
is zero. Because \(JF=-hS\) and \(S\) is a nonzero multiple of
\(X(X-a)\), that row's cubic value equals \(h(b)\). Consequently
\(h(b)h^\ast(b)=\Pi(b)\), as already holds at \(a\) and the four splits.
The key now is to pair a whole pencil of grade-five columns with
the opposite fifth, rather than evaluate a single primitive.

For any polynomial
\(K\) of degree at most two, the actual column
\((d-h(C)\mathbf1)\odot K(C)\mathbf1\) has grade at most five and
scalar model \(-hK\). Its pointwise product with \(w\) vanishes
on all active pairs except possibly the central one: by the cubic
pair law it equals \(Kq(hh^\ast-\Pi)\), zero at all four splits
and \(a,b\) by hypothesis and at the complete right clocks by
\(q=0\). The two literal reads also vanish: \(h(0)=0\) and \(w_{20}=0\).

Choosing \(K=(X-\xi)T\) for arbitrary affine \(T\) kills the central
pair as well. The paid scalar pairing against \(w\), with any
additional clock power through degree three, gives
\[
          \int_0^1 h(X)H(X)(X-\xi)P(X)\,\mathrm dX=0,
          \qquad \deg P\le4 .
\]
Indeed products of an affine \(T\) and a test of degree at most three
span all polynomials through degree four. The total grade is at most
\(5+5+3=13\).

The zero clock is neither complete left nor split, so it is either
central or complete right. Thus \((X-\xi)H(X)\) vanishes at zero
(by \(\xi=0\) or \(q(0)=0\)), and it vanishes at one by the
opposite anchor \(H(1)=0\). Write it as \(X(1-X)R(X)\), with
\(R\ne0\) of degree at most four. As \(h\) is a nonzero multiple
of \(X^m\), taking \(P=R\) gives a strictly positive integral
of \(X^{m+1}(1-X)R(X)^2\) equal to zero.

### The mixed border has a nonzero first primitive at row 9

In either surviving mixed layout, the fourth \(v\) has \(z=Av\)
starting at row 9. To see this, write \(a\ne0\) for the nonorigin
complete left clock and \(x,y\) for the distinct clocks at 8 and 9.
The ninth equation of \(Lv=0\) reads
\[
                   (y-x-A_{99})z_9=(y-x)A_{99}v_9 .
\]
Indeed \(z\) vanishes through 8, so the commutator sees the single
earlier term \((y-x)A_{98}v_8\), and \((A^2v)_9=A_{99}z_9\).
In particular \(z_9=0\) would imply \(v_9=0\).

If row 9 completes the pair at \(a\), this would force \(Q(a)=0\)
from its two unequal cubic reads. The earlier complete origin
already gives \(Q(0)=0\). The resulting pure quartic \(F\)
would vanish at the origin, \(a\), and the three split labels
before row 8, a contradiction.

Otherwise row 9 is split. If both \(z_9,v_9\) vanish, \(v\)
vanishes at all four split sites on the left and at the complete
origin, so \(F+hQ=0\) in degree at most four. Meanwhile \(z\)
vanishes on all six left labels, so \(JF+hS=0\) in degree at most
five. The two complete pairs give \(S\) proportional to \(X(X-a)\),
and the origin gives \(Q\) proportional to \(X\).
The anchored monomial corollary forbids
\(JF\) proportional to \((X-a)F\), proving \(z_9\ne0\).

This second chronology also requires \(h(0)\ne0\).
Here row 8 completes the nonorigin pair, so both complete labels
appear through 8, forcing \(S=\alpha p\). If \(\alpha=0\),
the primitive \(JF\) would vanish doubly at zero, at \(a\),
and at the three split labels before row 8, impossible in
degree five. Moreover \(JF-\alpha G\) is a nonzero multiple
of the monic hull of those five distinct labels: it is the
scalar model of the pure-clock column \(z-\alpha u\) vanishing
through 8, and this column has nonzero ninth read.
Differentiating at zero, where \(F(0)=0\), gives
\(\alpha p'(0)h(0)\ne0\). Both conclusions reflect.

### The complete-first mixed border reduces to a two-dimensional primitive map

Suppose row 8 completes the nonorigin pair at \(a\), and row 9 is
split. Let \(M=X(X-a)\), and let \(P\) be the monic hull of the
five labels through row 8: the two complete labels and the three
earlier splits. The grade-five columns vanishing through row 8
are exactly the span of \(u\) and \(P(C)\mathbf1\). The grade-six
columns with that same zero prefix are exactly the span of those
two columns and their clock multiples. Moreover the grade-six
cubic coefficients of their two actual primitives span
\(M\mathcal P_1\).

For the fifths, the complete pairs force the cubic coefficient
to be proportional to \(p\). Subtract the corresponding multiple
of \(u\); the remaining scalar polynomial must vanish on the five
prefix labels, hence is a multiple of \(P\). At grade six the
constant square-defect correction is zero: the literal origin
forces the scalar model to vanish at zero, and the two active
zero-clock reads then force the constant correction to vanish
since \(\Pi(0)\ne0\). The two complete pairs now require both
polynomial coefficients to be divisible by \(M\).
Subtract an affine multiple of \(u\) to remove the cubic
coefficient; the remaining pure polynomial is an affine
multiple of \(P\). These decompositions are on actual stages.

For any fifth in the resulting two-dimensional space, its scalar
model \(g\in\operatorname{span}(G,P)\) vanishes at \(0,a\).
Its actual primitive still vanishes through row 8, hence has
scalar part \(Jg\) divisible by \(M^2\). If its cubic coefficient
were zero, \(Jg\) would also vanish at all three earlier split
labels, giving seven roots counted with multiplicity in degree
at most six. Thus \(g=0\), which forces the original column to
be zero: \(G\) is nonzero at the split labels, whereas \(P\)
vanishes there. This proves that the primitive's cubic
coefficient is an isomorphism onto the two-dimensional
space \(M\mathcal P_1\).

In particular \(JG(a)=JP(a)=0\): both \(h\) and the cubic
factor \(P/M\) have zero integral against \(X(a-X)\) between
the two complete clocks. At least one of the three earlier
split clocks therefore lies strictly between \(0\) and \(a\).
These are necessary tests for this chronology, not an exclusion.

### The last row before the central pair must complete a pair

If row 9 were split, its strict prefix would contain two complete
pairs and three distinct split labels. Any actual \(F_7\) column
vanishing on this prefix is zero. Indeed, writing its reads as
\(d_i(T(c_i)+d_iD(c_i))\) with \(\deg T\le4\) and \(D\) affine,
the two complete pairs kill \(D\), and the resulting five roots
kill \(T\).

Now let \(P\) be the degree-five hull of the five strict-prefix
labels. The actual column \(P(C)\mathbf1\in E_5\) starts at row 9:
the additional split clock is new. Since \(A_{99}\ne0\) by the earlier
\(r_2\ne9\) argument, \(L(P(C)\mathbf1)\in F_7\) starts at row 9 as
well, by its diagonal entry \(-A_{99}^2\). This contradicts the
prefix detection of \(F_7\). Hence row 9 completes a left pair,
and by reflection row 12 completes a right pair. This does not
require \(r_2=8\) or \(r_5=13\).

### Both mixed layouts are impossible at the one-row border

**Result.** In this exact four-split case the fourth pivots satisfy
\(r_2\le7\) and \(r_5\ge14\). This closes the intervening positions
\(r_2=8\) and \(r_5=13\), not the full four-split case.

By the preceding reductions, the only remaining mixed layout at
\(r_2=8\) has row 8 split, row 9 completing a nonzero pair, and both
origin sites before row 8. The first primitive \(z=Av\) starts at
row 9. Therefore the actual commutator defect \(Lz\) also starts
there, with read \(-A_{99}^2z_9\ne0\).

As \(Lz\in F_7\), use the same coefficient polynomials \(T,D\).
The complete origin pair gives \(T(0)=D(0)=0\). The four split
reads through row 8 have \(d=h\), so \(T+hD\) has those four distinct
roots and zero. It is identically zero in degree at most four.
Consequently \(D\) is a nonzero multiple of \(X\), since \(Lz\ne0\).
At the earlier active site of the incomplete nonzero label \(a\),
the zero read of \(Lz\) now forces its cubic value to be \(h(a)\).
As the fourth \(v\) vanishes there too, \(F+hQ\) vanishes at \(a\),
at the three earlier split labels, and at zero. Hence \(F+hQ=0\),
contradicting the nonzero fourth on the split row 8.
Reflection gives \(r_5\ge14\).

### A complete left origin must finish at row 9

In the same four-split case, a nonzero clock \(a\) completed at
row 9 has earlier cubic value different from \(h(a)\). In
particular, if zero is a complete left label, it must be the
pair completed at row 9. These conclusions do not require
any particular fourth-pivot position.

Write \(k\) for the other complete left label. If the earlier
value at \(a\) were \(h(a)\), the actual grade-four column
\[
                 z_i=(c_i-k)(d_i-h(c_i))
\]
would vanish through row 8 and have nonzero ninth read.
At the literal origin the vanishing holds because either \(k=0\)
or neither complete left clock is zero, in which case \(h(0)=0\).
At the active sites in the prefix it follows from the complete
pair at \(k\), the four splits, and the assumed earlier value at
\(a\). Then \(Lz\) starts at row 9 but belongs to \(F_6\). Its form
\(d(T+dD)\) has \(\deg T\le3\) and \(D\) constant. The complete
pair at \(k\) kills \(D\), and the four distinct split roots kill
\(T\), a contradiction.

If \(k=0\), there is also an actual grade-five column
\[
     z_i=c_i\bigl(d_i-h(c_i)+\lambda Q_4(c_i)\bigr),
\]
where \(Q_4\) is the monic split hull and \(\lambda\) makes
the earlier read at \(a\) zero. This column starts at row 9
because its two reads at \(a\) differ. Thus \(Lz\in F_7\) starts
there. Now \(D\) is affine and \(\deg T\le4\). The complete
origin gives \(T(0)=D(0)=0\) and the four split reads force
\(T+hD=0\) by degree. Consequently \(D\) is a nonzero multiple
of \(X\), and the zero read of \(Lz\) at the earlier copy of
\(a\) forces its cubic to be \(h(a)\). This contradicts the
grade-four argument. So if the origin is complete left,
it finishes at row 9, and by reflection a complete right
clock one finishes at row 12.

### The first copy of a complete origin cannot be physical 4

In the same four-split case with complete left origin, its copies
are at a stage from 5 to 8 and at stage 9. The first two interior
zeros are at stages 5 and 7: the only alternative, stages 6 and 7,
would put both origin copies at 4 and 5 by the first-cut result,
contrary to completion at 9. The right conclusions follow by
reflection. These are chronological restrictions, not a full
exclusion.

Suppose row 4 were the first nonliteral origin. Write
\(x=c_2,y=c_3,z=d_3\); all three are nonzero and \(x\ne y\).
On the first four rows, the row moments of orders one and two
determine the needed entries. In row 3 they give
\[
 A_{32}=\frac{z-y^3/6}{x(x-y)},\qquad
 A_{33}=\frac y2-\frac{x}{y}A_{32}.
\]
In row 4 they give \(A_{42}x=-A_{43}y=d_4/(x-y)\).
Also \(d_2=x^3/6\) and \(A_{22}=x/2\).

The grade-four defect column
\(AC^3\mathbf1-C^4\mathbf1/4\) is \(d\) times an affine
polynomial in the abscissa. Its normalized reads at \(x,y,0\)
are \(3x/2\), \(x+y+y^3(y-2x)/(12z)\), and \(x+y\),
respectively. Their affine relation is
\[
             6(x-2y)z=xy^2(y-2x).
\]
Likewise the normalized reads of \(Ad\) are \(x/2\),
\(A_{32}x^3/(6z)+A_{33}\), and
\((x^2/6-z/y)/(x-y)\). The corresponding affine relation,
after clearing nonzero denominators, is
\[
                 (xy^2-6z)(x^2y-6z)=0.
\]
The first factor would force \(x=y\) in the defect equation.
The second instead gives \(x^2=y^2\), so \(y=-x\).

Now the anchored third starting at \(r_1=5\) has no cubic
component: it vanishes at the nonliteral origin row 4 where
its scalar part vanishes and \(d_4\ne0\).
The first-cut affine comparison for this pure third forces
\(c_5=(x+y)xy/(6xy-(x+y)^2)=0\). This is impossible, since
the two origin copies would then be at 4 and 5, not ending at 9.

### A fifth-stage origin forces a monomial on the three earlier clocks

Keep the complete-left-origin case and suppose its first active
copy is at row 5. The anchored third starting at row 5 cannot be
pure: its pure case would require an active origin in its strict
prefix. Normalize it as \(u_1=d-h(C)\mathbf1\), where \(h(0)=0\)
and \(\deg h\le3\). The clocks at rows 2, 3 and 4 are then
distinct and nonzero, since a repeat would give equal cubic
reads from \(h\).

The true primitive is \(Au_1=-(Jh)(C)\mathbf1+d\,q_1(C)\)
for an affine \(q_1\). It vanishes through row 5: the input
starts there and that diagonal is zero. At the active origin
this gives \(q_1(0)=0\), so \(q_1=kX\). The polynomial
\(Jh-kXh\) of degree at most four vanishes at the three earlier
distinct nonzero clocks and has a double root at zero. It is
therefore identically zero. Coefficient comparison gives
\(h=\alpha X^m\) for \(m\in\{1,2,3\}\), \(\alpha\ne0\), and
\(Au_1=Cu_1/(m+1)\) globally.

Let \(Q=X^3-eX^2+fX-g\) be the monic hull of the three
earlier nonzero clocks. The pure column \((XQ)(C)\mathbf1\)
vanishes through 5, as does its primitive by causality.
Its grade-five defect has the form \(d\) times a quadratic
whose constant term is zero by the nonliteral origin.
On the three earlier clocks, the defect coefficient is
\(-J(XQ)/(\alpha X^m)\). Accordingly the degree-at-most-two
remainder \(R_m=J(XQ)/X^m\bmod Q\) must have zero constant
term; division is valid because \(g\ne0\). The constant terms
from ordinary polynomial division for \(m=1,2,3\) are
\[
               -eg/20,\qquad -3g/10,\qquad -f/6 .
\]
This rules out the quadratic monomial even when the sixth
clock is fresh. The two surviving branches satisfy \(e=0\)
for \(m=1\) or \(f=0\) for \(m=3\).

In this fifth-stage case the sixth read of \(u_1\) is nonzero.
Indeed, \(Lu_1=0\) and the formula for \(Au_1\) give
\(A(Cu_1)=C^2u_1/(m+2)\). If \((u_1)_6=0\), then \(Cu_1\)
vanishes through 6, so its primitive vanishes through 7 by
the zero diagonal there. Because \(c_7\ne0\), this gives
\((u_1)_7=0\). The clocks at rows 2, 3, 4 and 6 would then be
distinct and nonzero: at all four, the actual cubic is \(h\).
But the anchored fourth starting at 7 has form
\(P(C)\mathbf1+d q(C)\) with \(\deg P\le4\) and \(q\) affine.
Its zero reads at the literal and active origin give
\(P(0)=q(0)=0\); the four other strict-prefix reads give four
more roots of \(P+hq\). Hence \(P+hq=0\), and the fourth is
a multiple of \(Cu_1\). It cannot start at 7 since
\((u_1)_7=0\). This contradiction proves the nonzero read.

Thus two sixth-row entries are determined without solving a
matrix system:
\[
 A_{66}=\frac{c_6}{m+2},\qquad
 A_{65}=\frac{c_6(u_1)_6}{(m+1)(m+2)d_5}\ne0.
\]
The first equation is the sixth read of \(A(Cu_1)\), since its
only nonzero input through 6 is \(c_6(u_1)_6\). Substituting
into the sixth read of \(Au_1\) gives the second. The proof
uses no choice of ordering for the middle cubic pair.

If the sixth clock \(t=c_6\) repeats one of the first three
nonzero clocks, write the other two as \(ta,tb\). Then
\(ab-(a+b)/2+3/10=0\). In the cubic-monomial branch \(m=3\),
the two ratios are therefore \((1\pm\sqrt{21})/10\).

To see this, let \(Q\) be the monic cubic with roots the three
strict nonzero clocks before row 5. For the anchored fourth
at 7, write its scalar and cubic coefficients as \(P,q\).
The two origin reads give \(P(0)=q(0)=0\), and the three
strict nonzero reads give \(P+hq=\gamma XQ\).
If row 6 repeats \(t\), its unequal cubic forces \(q(t)=0\).
Since \(q\) is affine and already vanishes at zero, the
anchored fourth is a nonzero multiple of \(XQ\) evaluated
on the stages. Its primitive vanishes on both copies of
\(t\) by causality. The grade-five discrepancy is \(d\)
times a quadratic; the two unequal cubic reads give
\(J(XQ)(t)=0\). After scaling the integration variable by
\(t\), this says \((X-a)(X-b)\) integrates to zero against
\(X(1-X)\) on \([0,1]\), giving the stated relation.
For \(m=3\), the previous first-three-clock equation gives
\(a+b+ab=0\). Together these yield \(a+b=1/5\) and
\(ab=-1/5\), hence the two displayed ratios.

For this cubic-monomial repeat, the entire clock set now has
at most nine possibilities, without using the general outer
resultant. Put
\[
 Q_t(X)=(X-t)(X^2-tX/5-t^2/5).
\]
The three pinned clocks are roots of the Jacobi hull, so the
remainder of \(XD_6\) modulo \(Q_t\) lies in the span of the
remainders of \(D_6,D_5\), using their monic normalizations.
The determinant of these three coefficient columns, after
clearing denominators and taking its primitive part, is a
degree-fifteen polynomial in \(t\) with positive leading
coefficient. Exact rational root isolation gives one simple
root in each of
\[
 (-3,-5/2),\ (-5/2,-2),\ (-2,-1),\ (-1,-1/2),\ (-1/2,0),
 \ (1/2,2/3),\ (2/3,1),\ (1,3/2),\ (3/2,2)
\]
and no other real roots. This calculation can be reproduced by
taking the coefficient determinant of the three ordinary
remainders and applying Sturm root counts. For each admissible
\(t\), any two of the three pinned clocks determine the two
Jacobi parameters uniquely, since their values of \(D_5/D_6\)
must differ. The other clocks are then roots of that fixed
hull. This restricts the unordered abscissae only; it does
not establish that any of those possibilities is realizable.

In fact none of the nine hulls permits a choice of the complete
and central clocks in this branch. Since row 6 completes a
nonzero pair, the only proper complete left label is \(t\).
For each candidate \(t\), the
[exact interval replay](../tools/check-dirk14-cubic-repeat-hulls.py)
fixes the Jacobi parameters by a nonzero two-by-two minor of the
coefficient system above. Seven disjoint sign-changing rational
brackets then exhaust its monic septic. Test each of the 30
ordered assignments of the proper complete right label and
the center from the six roots other than \(t\). For each, use
the two second-primitive traces to choose bases for the
two-dimensional primitive spaces. With the three common
moment rows \(FK,(X-\xi)FK,(JF)K\), at least one of the rows
\((X-\xi)^2F'K'\) and \((X-\xi)^2FK'\) gives a nonzero
maximal minor on their tensor product. Thus none of the 270
assignments can support the required nonzero tensor.
All sign and nonzero decisions use outward-rounded dyadic
intervals; approximate roots only propose initial brackets.
This excludes the cubic-monomial sixth-repeat branch, not
the other monomial exponents or a fresh sixth clock.

The linear monomial is excluded in the same way: in the
repeat normalization above, \(e=0\) gives \(a+b=-1\),
hence \(ab=-4/5\). Substitute \(Q_t=(X-t)(X^2+tX-4t^2/5)\)
in the same determinant and exact interval replay. It
exhausts nine real scales and all 270 assignments, with a
nonzero moment minor at each. Thus a fifth-stage active
origin requires a fresh sixth clock.

The same primitive also gives a check at a fresh sixth clock
\(t\). Its tableau read there is \(A_{66}tQ(t)\), while its
model read is \(J(XQ)(t)-d_6 R_m(t)/\alpha\). Subtract the
contribution with \(d_6=h(t)\) and use \(A_{66}=t/(m+2)\).
Polynomial division gives
\[
 \frac{(u_1)_6}{\alpha} R_m(t)
     = k_m t^2 Q(t),\qquad
 k_1=-2/15,\quad k_3=3/10,
\]
with \(R_1=X(4fX-9g)/30\) for \(e=0\) and
\(R_3=X(5e-6X)/20\) for \(f=0\). In particular \(R_m(t)\ne0\)
and this equation fixes the sixth cubic before any matrix
solve. It does not exclude the fresh-clock branch.

The seventh clock cannot equal the fresh sixth clock. Indeed,
the anchored fourth at 7, normalized by its scalar coefficient
of \(XQ\), is
\[
                 v=(XQ)(C)\mathbf1+\eta Cu_1,qquad
                 \eta=-Q(t)/(u_1)_6 .
\]
The shape follows from the two origin reads and the first
three nonzero reads as in the repeat calculation. The coefficient
of \(XQ\) is nonzero, since otherwise the sixth read would
force the whole fourth to vanish. For \(s=c_7\), the zero
seventh read of \(Av\) gives
\[
 \frac{(u_1)_7}{\alpha}
 \left(R_m(s)-\frac{\eta\alpha s^2}{m+2}\right)
   =\left(k_m+\frac1{m+2}\right)s^2Q(s).
\]
Here \(Av\) vanishes through 7 because \(v\) starts there and
the diagonal there is zero. At \(s=t\), the coefficient on
the left is \(R_m(t)(1+1/(k_m(m+2)))\ne0\).
The same equation holds at row 6, so a repeated clock would
have equal sixth and seventh cubic reads, impossible.

The equation also gives \((u_1)_7\ne0\): if \(s\) is not a root
of \(Q\), the right-hand side is nonzero, and if it is a root,
the seventh cubic differs from \(h(s)\) at its earlier copy.
The seventh read of \(A(Cu_1)\) then determines the nonzero tap
\(A_{76}=s^2(u_1)_7/((m+2)t(u_1)_6)\). A repeat of one of
the first three nonzero clocks must satisfy
\(R_m(s)/s^2=-R_m(t)/(k_m(m+2)t^2)\); it is not excluded by
the argument against a repeat of the sixth clock.

If the seventh clock repeats one of the three early nonzero
clocks, only finitely many Jacobi hulls can occur. This is a
separate restriction, not an exclusion. Write \(z=c_7\) and let
the other early clocks be \(za,zb\). For \(m=1\), put \(u=ab\);
then \(a+b=-1\). For \(m=3\), put \(u=a+b\); then \(ab=-u\).
Solving the last displayed constraint on the seventh repeat
gives the fresh sixth clock \(t=zn/d\), with
\[
 (n,d)=(15u,10u-4)\quad(m=1),\qquad
 (n,d)=(2(1+u),3(1-u))\quad(m=3).
\]
In either case \(d=0\) is impossible: before division the
equation is \(dt=zn\), and \(n\ne0\) at the sole zero of \(d\).

Use the remainder matrix of \(D_6,D_5,XD_6\) modulo the monic
cubic of the three early clocks, as for a sixth repeat. Append
a fourth row by evaluating the three original polynomials at
\(t=zn/d\) and multiplying by \(d^7\). All four clocks belong
to the same Jacobi hull, so the matrix has rank at most two.
Let \(F,G\) be the determinants of rows \((1,2,3)\) and
\((2,3,4)\), respectively, after clearing constant
denominators and taking primitive integer parts. The same
[exact checker](../tools/check-dirk14-cubic-repeat-hulls.py)
verifies bidegrees \((15,5),(15,12)\) in \((z,u)\), and that
\(F(0,u)\) is a nonzero constant. At \(u=2\), both polynomials
retain degree 15 in \(z\) modulo 1009 and their gcd is 1.
Hence the resultant in \(z\) is nonzero over \(\mathbb Q[u]\)
and has degree at most \(15\cdot12+15\cdot5=255\). Each of
its roots admits at most 15 values of \(z\), since \(F\) never
vanishes identically at fixed \(u\).

Each admissible pair \((u,z)\) determines the four clocks
and at most one hull, since any two clocks determine the
Jacobi parameters. The only proper complete left clock must
be \(z\), already completed at row 7. Thus the same moment
tests as for sixth repeats can be applied to a finite set.

**Excluding the old seventh-clock repeat.** Use all three maximal
minors involving the appended row, not just \(G\). For each minor,
take its resultant in \(z\) against \(F\), and take the gcd of the
three resultant polynomials in \(u\). Discard factors supported
on forbidden shape parameters: \(u=0\), a vanishing numerator
or denominator of \(t/z\), or \(t/z\) equal to one of \(1,a,b\).
The remaining shape polynomials have degrees 90 and 110 for
\(m=1,3\), respectively. After restricting to distinct real
early abscissae, exact real-root isolation gives 30 and 40
parameter intervals.

For each interval, count all 15 scale roots using disjoint
complex discs, one root per disc by dominance of the linear
Taylor term on its boundary. A disc centered on the real
axis contains a real root by conjugation; all other discs
are disjoint from the real axis. Reject intervals on which
one of the minors is separated from zero. A nonzero two-by-two
minor on the candidate abscissae determines the Jacobi
parameters. After the same exact root check on the resulting
septic, apply the two primitive traces and tensor moment
minors from the sixth-repeat test. Here the left proper
complete abscissa is \(z\), already completed at row 7.
The exact run excludes 900 assignments for \(m=1\) and
1,200 for \(m=3\). The command is
`python check-dirk14-cubic-repeat-hulls.py --seventh`
from the tool directory. Floating-point values only propose
root-disc centers; every exclusion is verified with
outward-rounded dyadic intervals.

Therefore, if the complete active origin first occurs at row 5
in this chart, both the sixth and seventh abscissae are fresh.
This does not exclude that fresh-clock case or change the
unrestricted stage bound.

**The eighth abscissa must repeat one of rows 2–4.** Keep the
fifth-origin branch after the sixth- and seventh-repeat exclusions.
The strict prefix of the middle fifth has two complete pairs and
four single sites from split pairs. The origin is completed at
row 9. The five nonzero abscissae at rows 2–4, 6 and 7 are
distinct, so row 8 must complete the proper left pair. Let \(a\)
be its abscissa. We show that \(a\) cannot be \(c_6\) or \(c_7\).

If it were, the three labels at rows 2–4 would all be split.
Their cubic values on the left are those of the earlier monomial
and of the middle cubic \(h\). Rescale the abscissae by \(a\)
and the cubic by \(\alpha a^m\). Thus the proper complete label
is now 1 (not necessarily the original numerical 1), and
\[
    p=X(X-1),\qquad h=X^m+\gamma Q,
\]
where \(Q\) is the monic cubic of the three rescaled early labels.
It is \(X^3+fX-g\) for \(m=1\) and \(X^3-eX^2-g\) for \(m=3\).
In both cases \(gQ(1)\ne0\), since none of the early abscissae
is the origin or the proper complete label.

The genuine middle primitive has scalar polynomial
\(F=-J(ph)\), with \(F(1)=0\) because the pair at 1 is complete.
At the early split labels the primitive vanishes on the left,
so \(F+ph\ell=0\bmod Q\) for an affine \(\ell\).
In particular, the coefficient determinant of the three
remainders of \(pX^m,pX^{m+1},F\) modulo \(Q\) must vanish.
Scale invariance here follows by substitution in the primitive
formula; the affine multiplier of the rescaled \(ph\) is still
affine.

But \(F(1)=0\) gives
\[
 \gamma=-5/(5f-10g+2)\quad(m=1),\qquad
 \gamma=2/(3e+10g-2)\quad(m=3).
\]
The respective denominators cannot vanish, by the same equations
before division. Substitution gives the determinants
\[
 \frac{g^2Q(1)}{6(5f-10g+2)}\quad(m=1),\qquad
 -\frac{g^4Q(1)}{3(3e+10g-2)}\quad(m=3),
\]
as verified by ordinary polynomial remainders in the
[same checker](../tools/check-dirk14-cubic-repeat-hulls.py).
Both are nonzero. Thus the first copy of the proper complete
label is one of rows 2–4, and the two fresh labels at rows 6 and 7
are split. The choice among rows 2–4 remains open.

**Excluding a first active origin at row 5 without root isolation.**
The preceding remainder determinant test for the proper complete
label does not need the sixth- or seventh-repeat exclusions.
It only needs the three old labels at rows 2–4 to be split.
It therefore forces the proper complete label to be one of
those three, regardless of its second occurrence.

Normalize this complete label to 1 as above. Let \(B\) be
the monic quadratic of the other two early labels, which are
split. The conditions \(e=0\) and \(f=0\) on \(Q=(X-1)B\)
give respectively
\[
 B=X^2+X+u\quad(m=1),\qquad B=X^2-uX-u\quad(m=3).
\]
Here \(u\ne0\), and the two roots of \(B\) are distinct, real,
and different from 1. Write the normalized middle cubic as
\(h=X^m+B(vX+w)\). Put \(p=X(X-1)\) and \(F=-J(ph)\).
The complete pair gives \(F(1)=0\). Its genuine middle
primitive has an affine multiplier \(\ell\), recovered
uniquely from \(F/p+X^m\ell=0\bmod B\) since \(X\) is
invertible modulo \(B\). By the middle primitive identity
\[
                 K=(F/p+h\ell)/B
\]
is quadratic and its roots are the two other split labels.
They are distinct and different from 0 and 1.

If the sixth label is a repeat, it is the proper complete
label 1. The earlier primitive condition \(J(XQ)(1)=0\)
forces \(u=-4/5\) for \(m=1\) or \(u=1/5\) for \(m=3\).
At either of these shapes the recovered \(K\) is a scalar
multiple of a square for every admissible \(h\): respectively
\(-(25X-6w)^2/150\) or \(-(10X-3w)^2/30\).
This excludes the repeat without isolating any Jacobi roots.

Otherwise the sixth label \(t\) is split and \(h(t)\) is
its cubic value. The sixth-stage primitive equation,
after cancelling \(tB(t)\ne0\), reads
\[
           (vt+w)R_m(t)/t-k_m t(t-1)=0 .
\]
The normalized \(R_m/X\) is \((4(u-1)X-9u)/30\) for
\(m=1\) and \((5(1+u)-6X)/20\) for \(m=3\). For the two
shapes just considered the square contradiction still applies.
At all other shapes eliminate \(w\) using \(F(1)=0\). The
resultant in \(v\) of \(K(t)\) and the sixth equation is,
up to a nonzero factor and a power of the nonzero \(t\),
\[
 \begin{cases}
 (10tu-4t-15u)^2(10tu+8t-5u-5), & m=1,\\
 (3tu-3t+2u+2)^2(15tu-3t-8u+2), & m=3 .
 \end{cases}
\]
The simple-factor branch forces \(u=-2/5\) for \(m=1\)
or \(u=1/9\) for \(m=3\) on substitution in the sixth
equation. Off these two shapes, the double-factor branch
gives \((2u+1)v=3\) for \(m=1\) or \(uv=-1\) for \(m=3\).
In either case substitution in \(K\) gives \(K(1)=0\).
The shape \(u=-1\) for \(m=3\) is already excluded by the
negative discriminant of \(B\). If a coefficient of \(t\)
in a linear factor vanishes, its constant term is nonzero.

At the remaining two shapes take the resultant of \(K\)
and the sixth equation in the abscissa instead. Each real
parameter root makes \(K\) either linear, have a repeated
root, or vanish at 0 or 1. The
[exact symbolic check](../tools/check-dirk14-cubic-repeat-hulls.py)
verifies these degeneracies, the square identities, and the
generic resultant. This excludes a first active origin at
row 5 in the both-complete-endpoint four-split chart. The
proof uses neither the seventh-stage primitive nor the
interval exclusions above. Later first origins and the
unrestricted bound remain open.

### With first active origin at row 6, row 5 cannot be a repeat

Keep the both-complete-endpoint four-split chart and let row 6
be the first active origin. The genuine anchored third starting
at row 5 is \(u_1=d-h(C)\mathbf1\), with \(h(0)=0\) and
\(\deg h\le3\). The pure case would require an active origin
before its pivot, by the first-cut argument. Thus rows 2–4
have distinct nonzero abscissae and their cubic values are
the corresponding values of \(h\).

Suppose row 5 repeats one of these abscissae. This completes
the proper left pair. Normalize its label to 1 and rescale
\(A,C,d\) by the corresponding powers of the original
label, so both equations \(Lu_1=0\) and \(c_6=0\) are
preserved. Let \(Q=(X-1)(X-b)(X-c)\) be the cubic of the
three normalized labels.

The anchored fourth starting at 7 has affine cubic-defect
coefficient. Its zero reads on the active origin at 6 and
on the two unequal cubic copies at 1 force that coefficient
to vanish at 0 and 1, so it vanishes identically. The fourth
is therefore proportional to the pure column \((XQ)(C)\mathbf1\).
Its primitive is zero through row 7 by causality and the zero
diagonal there. The pure polynomial of this primitive is
\(J(XQ)\); its defect is \(d\) times a quadratic. The zero
reads at the active origin and on the pair at 1 give
\[
       J(XQ)(1)=0,\qquad
       \text{defect coefficient}=\theta X(X-1).
\]
Writing \(u=b+c\), the integral gives \(bc=u/2-3/10\).
Consequently \(Q=(X-1)(X^2-uX+u/2-3/10)\). In particular
\(5u-3\ne0\) and \(5u-7\ne0\), by nonzero distinct labels.

The primitive of the third is \(-Jh+d\,q\) with \(q\) affine.
Its zero reads through row 5 give \(Jh(1)=q(1)=0\) by the
unequal pair at 1. Write \(q=k(1-X)\).
The sixth read of \(Au_1\) is \(k d_6\), so
\(A_{65}(u_1)_5=(k-A_{66})d_6\). The sixth read of
\(Lu_1=0\) gives \(A_{65}(u_1)_5=-A_{66}k d_6\).
In particular \(A_{66}(1-k)=k\), so \(k\ne1\).

The three early labels give \(Jh-k(1-X)h=0\bmod Q\).
In the basis \(X,X^2,X^3\) the determinant of this
remainder map is
\[
        -(k-1)(5u-3)(20ku-24k+5u-3)/2400 .
\]
Since \(h\ne0\), this fixes \(k=(3-5u)/(20u-24)\), with
nonzero denominator. The remainder map and \(Jh(1)=0\)
then leave only scalar multiples of \(X(10X^2-12X+3)\):
that polynomial lies in the kernel, and the numerators
of the two-by-two minors of the combined map have gcd 1.

At \(b,c\) the pure fourth's primitive gives
\(J(XQ)+\theta X(X-1)h=0\bmod (X-b)(X-c)\).
For \(h=X(10X^2-12X+3)\) the determinant of these two
remainders is
\[
        -(5u-7)(5u-6)(5u-3)^2(25u-23)/100000 .
\]
The nonzero scalar multiplying \(h\) does not affect
vanishing. All factors except the last are nonzero by
the preceding guards, so \(u=23/25\) and \(bc=4/25\).

The complete label and early split labels therefore have
fixed ratios \(1:b:c\). Apply the same scale determinant
and exact tensor moment replay as for the sixth-stage repeat,
with these new ratios. Seven real scales survive the first
determinant, and all 210 assignments of the proper right
label and the central abscissa are excluded. The
[shared checker](../tools/check-dirk14-cubic-repeat-hulls.py)
verifies both the symbolic identities and the exact replay.
Thus with the first active origin at 6, row 5 has a new
abscissa. The result does not exclude this fresh case.

### The fresh fifth abscissa gives a coprime prefix reduction

Keep first active origin at row 6, now with \(a=c_5\)
different from the three earlier nonzero abscissae. Use the
anchored third \(u_1=d-h(C)\mathbf1\). Write the two genuine
primitives as
\[
 Au_1=-f(C)\mathbf1+d\,q(C),\qquad
 A(Cu_1)=-g(C)\mathbf1+d\,r(C),\qquad
 f=Jh,\quad g=J(Xh).
\]
Here \(q\) is affine and \(r\) has degree at most two.
Both primitives vanish through row 5. At row 6,
\(A^2u_1=A_{66}d_6 q(0)\), and \(Lu_1=0\) gives
\(r(0)=-A_{66}q(0)\). The actual sixth reads also give
\[
 A_{65}a(u_1)_5=d_6r(0),\qquad
 A_{65}(u_1)_5=d_6(q(0)-A_{66}).
\]
Hence \(A_{66}(a-q(0))=a q(0)\). As \(a\) and
\(A_{66}\) are nonzero, \(q(0)\ne0,a\) and \(r(0)\ne0\).

Let \(P\) be the monic hull of the four abscissae at rows 2–5.
The four zero reads imply that \(qg-rf\) vanishes at the
roots of \(P\). If \(h\) vanishes to order \(j\ge1\) at
zero, then \(f\) and \(g\) vanish to orders \(j+1,j+2\).
Since \(r(0)\ne0\), the polynomial \(qg-rf\) is nonzero
and vanishes to order exactly \(j+1\) there. Its degree
is at most six, and \(P(0)\ne0\). The root count forces
\(j=1\) and
\[
                      qg-rf=\sigma X^2P,\qquad \sigma\ne0.
\]
It also forces \(\deg h=3\), since degree at most two
would make the left-hand side have degree at most five.

The polynomials \(f/X^2\) and \(g/X^2\) are coprime.
A common nonzero root would have to be one of the four
roots of \(P\). There, the actual cubic value is nonzero
and the two primitive zero reads force \(q=r=0\). This
would make the corresponding root of \(qg-rf\) double,
a contradiction. The same multiplicity argument shows
that \(q,r\) have no common root, since \(q(0)\ne0\).

For fixed \(h\) and those four abscissae, this yields
a unique candidate for the two primitive coefficient
polynomials. Solve the five-dimensional linear system
\[
 q_\ast(g/X^2)-r_\ast(f/X^2)=P,\qquad
 \deg q_\ast\le1,\quad \deg r_\ast\le2 .
\]
Its homogeneous kernel is zero by coprimality and
\(\deg(f/X^2)=2>\deg q_\ast\). The actual \(q,r\) are
\(\sigma q_\ast,\sigma r_\ast\). Combining the two
sixth-row identities fixes the scale:
\[
 \sigma=\frac{a r_\ast(0)}
 {q_\ast(0)\,[r_\ast(0)-a q_\ast(0)]}.
\]
Every denominator is nonzero on an admissible prefix, by
the same equations before division. At each of rows 2–5
at least one of \(q,r\) is nonzero, so either primitive
determines the actual cubic value. Thus the prefix data
do not require a search over independent cubic values
or over the sixth diagonal. Rescaling \(h\) rescales
\((q_\ast,r_\ast)\) inversely and \(\sigma\) directly, so
\(q,r\) depend only on the shape of \(h\). The second-stage
calibration \(h(c_2)=c_2^3/6\) fixes its scale. This is a
necessary reduction, not yet an exclusion of the fresh case.

### The seventh abscissa has at most one possible repeat

Keep the fresh-fifth, sixth-origin case. Set \(k=q(0)\) and
\(\lambda=1-k/a\) in the preceding reduction. Both are nonzero.
At row 7 write \(x=c_7\), \(U=(Au_1)_7\) and \(V=(ACu_1)_7\).
The seventh diagonal vanishes, and \(u_1\) starts at row 5
while \(c_6=0\). Thus \(V=aA_{75}(u_1)_5\) and
\((A^2u_1)_7=k(U-V/a)\). The kernel equation \(Lu_1=0\)
at row 7 reads \((x-k)U=\lambda V\). Equivalently
\[
 d_7 W(x)=T(x),\qquad
 W=(X-k)q-\lambda r,\qquad T=(X-k)f-\lambda g .
\]
For earlier rows 2–5, the two zero primitive reads give the
same relation between \(d_i,W(c_i),T(c_i)\). The causal scale
fixing at the origin gives \(W(0)=0\). Moreover
\[
                    qT-fW=-\lambda\sigma X^2 P .
\]
In particular, \(W\) cannot be identically zero: the earlier reads
would force \(T\) to vanish on all four earlier nonzero
abscissae, and \(T\) has a
double origin and degree at most five. It would be zero
identically, contrary to its quadratic coefficient
\(-kh'(0)/2\).

If \(x\) repeats an earlier nonzero label, its two cubic
values differ, so \(W(x)=0\). Since \(W\) is a nonzero
polynomial of degree at most two vanishing at zero, it has
at most one eligible nonzero root. If \(x\) is fresh,
\(W(x)\ne0\) by the determinant identity, so \(d_7=T(x)/W(x)\).
This eliminates independent search over the seventh cubic
in the fresh case without dividing by \(q(x)\).

The same calculation identifies the anchored fourth and
explains why its first primitive supplies no additional
constraint at row 7. Let \(Q\) be the monic hull of the
three abscissae at rows 2–4. Then \(f-qh=\rho XQ\):
each early cubic is \(h\), and the coefficient of \(X\)
is \(-kh'(0)\ne0\), so \(\rho\ne0\). At row 5 this gives
\(q(a)(u_1)_5=\rho aQ(a)\).
The anchored fourth is proportional to
\[
                   v=-Au_1+k(I-C/a)u_1 .
\]
Indeed, its scalar polynomial is \(f-k(1-X/a)h\);
on writing \(f-qh=\rho XQ\), the corresponding column is
\(\rho (XQ)(C)\mathbf1-\frac{q(a)}a Cu_1\). This is the
unique anchored fourth direction: a fourth vanishing
through row 6 has zero scalar and affine defect coefficients
at the origin, and its three old zero reads and the fifth
read determine it up to scale. Finally \(Lu_1=0\) gives
\[
                    Av=(kI-C)Au_1+\lambda ACu_1 .
\]
Its zero seventh read is exactly the kernel relation
already used. The additional condition \(Lv=0\) must be
applied later; the seventh read of \(Av\) is not an
independent equation. No branch is excluded by this
reduction alone.

### The eighth row cannot repeat the seventh abscissa

Keep the same sixth-origin, fresh-fifth case. Use the anchored
fourth \(v\) above, so \(Lv=0\), \(v_7\ne0\), and \(Av\)
vanishes through row 7. Define \(H=f-k(1-X/a)h\) and
\(\gamma=q(a)/a\ne0\). The actual columns have the forms
\[
 v=H(C)\mathbf1-\gamma Cd,\qquad
 Av=T(C)\mathbf1-W(C)d .
\]
The polynomial
\[
                    HW-\gamma XT
\]
vanishes at the four earlier nonzero abscissae, since both
columns vanish there. It also vanishes to order at least
two at zero and has degree at most six. Its coefficient
of \(X^2\) is \(-kh'(0)W'(0)\). If \(W'(0)=0\), the root
count would make the polynomial identically zero and give
\(Av=(W/X)(C)v/\gamma\). The quotient is a polynomial because
\(W(0)=0\). But \(W\ne0\) would then be proportional to
\(X^2\), contrary to \(v_7\ne0\), \((Av)_7=0\), and
\(c_7\ne0\). Consequently \(W'(0)\ne0\) and
\[
                  HW-\gamma XT=-kh'(0)W'(0)X^2P/P(0).
\]
In particular, on any fresh nonzero label outside \(P\),
\(v\) and \(Av\) cannot both have zero reads.

Now write \(x=c_7\), \(y=c_8\), and \(D=A_{88}\ne0\).
By support, the eighth read of \(Lv=0\) is
\[
                (y-x)A_{87}v_7=D(Av)_8.
\]
If \(y=x\) this gives \((Av)_8=0\). Together with the zero
seventh read and the unequal cubic values at the two copies,
it gives \(W(x)=T(x)=0\). The preceding identity
\(qT-fW=-\lambda\sigma X^2P\) puts \(x\) among the four
earlier labels, but these would then be three copies of one
label. Thus \(y\ne x\).

In fact \((Av)_8\ne0\). Otherwise the same row equation
would force \(A_{87}=0\) and then \(v_8=0\). If \(y\) is
fresh this contradicts the determinant just proved. If
\(y\) repeats one of rows 2–5, the two values of \(v\)
differ by \(-\gamma y\) times the nonzero change in the
cubic, so \(v_8\ne0\). The origin is not available at row 8
because its pair completes at row 9. Hence \(A_{87}\ne0\)
as well, and
\[
 D=\frac{(y-x)(Av)_8}{(Av)_8+(y-x)v_8}.
\]
The denominator is nonzero by the row equation before
division. This determines the eighth diagonal from the
two indicated column values, and does not yet rule out
the remaining eighth labels.

These same equations determine two actual zeros in row 9.
At its origin, \(v_9=(Av)_9=0\), so
\(A_{97}v_7+A_{98}v_8=0\).
At this row the commutator equation also gives
\[
 x A_{97}v_7+A_{98}\bigl(yv_8+(Av)_8\bigr)=0.
\]
Subtract \(x\) times the first equation. The remaining
coefficient of \(A_{98}\) is the nonzero denominator of
the eighth-diagonal formula. Hence \(A_{98}=A_{97}=0\).
This is a statement about the actual lower-triangular
tableau, not only its polynomial model.

### The two origin rows exclude a first active origin at row 6

The fresh fifth was the last case at row 6. In that case
\(A_{97}=A_{98}=0\) by the preceding argument. Compare the
two normalized origin rows of \(A\):
\[
                  R=\mathbf e_9^{\mathsf T}A/d_9
                    -\mathbf e_6^{\mathsf T}A/d_6 .
\]
The row \(R\) is supported on stages \(1,\ldots,6,9\).
For a vector \(z\in E_4\), the actual primitive \(Az\)
has scalar polynomial anchored at zero, plus \(d\)
times a polynomial (there is no square at grade five).
Thus \((Az)_9/d_9=(Az)_6/d_6\), so \(R\) annihilates
\(E_4\). Evaluating on \(1,X,\ldots,X^4\) now separates
the four distinct nonzero abscissae at stages 2–5 from
one another and from zero. The Vandermonde matrix is
invertible, so every proper coordinate of \(R\) vanishes.

The remaining support is at the three literal or active
origin stages \(1,6,9\). There \(R\) annihilates both
\(\mathbf1\) and \(d\), since they belong to \(E_4\).
It therefore annihilates all of \(E_5\), whose origin
values have just those two components. For \(z\in E_5\),
the genuine \(Az\in E_6\) initially allows a scalar
coefficient \(\theta\) multiplying \(d^2\).
Comparing the same two normalized origin reads gives
\(\theta(d_9-d_6)=0\). The active cubic values differ,
so every \(Az\) for \(z\in E_5\) has no \(d^2\) component.

Consequently \(LE_4\subseteq d\mathcal P_3\): the terms
\(ACz,A^2z\) lie in \(AE_5\), and \(CAz\) has no square
since \(Az\in E_5\). The scalar parts cancel in \(L\).
The rank-zero fourth flag gives two interior kernel
directions and the seed in \(E_4\), of dimension seven.
Thus \(LE_4\) has dimension four and is all of
\(d\mathcal P_3\).

Now take the first actual opposite kernel column,
ending at \(r_1=5\). It annihilates \(LE_4\) in the
weighted pairing, hence annihilates \(d\mathcal P_3\).
On its support the four nonzero weighted cubic sites
are exactly rows 2–5, with four distinct abscissae.
The four corresponding Vandermonde moment equations
force all four reads of the column to be zero, contrary
to its nonzero fifth read. This excludes a first
active origin at row 6 without an additional arithmetic
replay. With the repeated fifth already excluded, no
sixth-origin branch remains in this chart. First active
origins at rows 7 and 8 are not covered.

### A seventh origin forces a distinct prefix and determines the eighth diagonal

Keep the both-complete-endpoint, four-split chart. Suppose that
row 7 is the first active origin and row 9 completes it. Then
the five proper abscissae at rows 2–6 are distinct. Row 8 must
repeat one of them; its diagonal is determined by the actual
anchored fourth and its primitive. The tap from row 9 to row 8
is zero. This reduces the chart but does not exclude it.

Take the actual fourth \(v\in E_4\cap\ker L\) starting at row 7.
Write its reads and those of its actual primitive as
\[
 v=p(C)\mathbf1+d\,q(C),\qquad
 Av=(Jp)(C)\mathbf1+d\,r(C),
 \qquad
 \deg p\le4,\quad \deg q\le1,\quad \deg r\le2 .
\]
The literal origin implies \(p(0)=0\); the nonzero seventh read
implies \(q(0)\ne0\). The primitive vanishes through row 7,
since \(A_{77}=0\), so \(r(0)=0\). Both columns vanish at the
five active proper rows 2–6. Each of these reads contributes
a root of \(p r-(Jp)q\), counted with multiplicity: at a
repeated abscissa the unequal cubic values force all four
coefficient polynomials to vanish there. At zero there is a
double root because \(p,r\) vanish and \(Jp\) has a double
zero. The determinant has degree at most six, hence
\[
                             p r=(Jp)q.
\]

In fact \(q,r\) cannot have a common proper root. Such a
root \(a\ne0\) gives \(q\mid r\), and then \(r/q\) is a
multiple \(kX\), since \(r(0)=0\ne q(0)\). Thus \(Jp=kXp\).
The polynomial \(p\) is nonzero: otherwise the zero reads
of \(v\) at two or more distinct proper abscissae (each
occurring at most twice and with nonzero cubic values) would
force \(q=0\). Comparing monomial coefficients in \(Jp=kXp\)
shows that \(p\) is a single monomial. In particular, at
any actual proper read where \(v=0\) one has \(q\ne0\),
since a nonzero monomial does not vanish there. Any repeated
proper abscissa in rows 2–6 would supply a common root of
\(q,r\) and also a zero of \(p\), contradicting that conclusion.

Only one proper label is complete in rows 2–9, so row 8
repeats one earlier proper read. Write its abscissa as \(x\).
The eighth read of \(Lv=0\) gives
\[
          x A_{87}v_7=A_{88}(Av)_8 .
\]
If \((Av)_8=0\), this forces \(A_{87}=0\) and then \(v_8=0\).
The two equal-abscissa reads, with unequal cubic values,
would force \(q(x)=r(x)=0\), which is impossible because
the earlier copy has zero \(v\)-read. Thus \((Av)_8\ne0\).
Using the difference of the cubic values at the two copies
to evaluate \(v_8,(Av)_8\), we obtain
\[
   A_{88}=\frac{x(Av)_8}{(Av)_8+xv_8}
          =\frac{x r(x)}{r(x)+xq(x)}.
\]
The denominator is nonzero by the eighth-row equation.
At row 9, \(Av\) has zero read because \(c_9=0\) and
\(r(0)=0\). The ninth read of \(Lv=0\) is then
\(A_{98}(xv_8+(Av)_8)=0\), proving \(A_{98}=0\).
Unlike in the sixth-origin argument, there are still six
distinct abscissae in the allowed support of the normalized
origin-row difference, so annihilating the degree-four
polynomials alone does not isolate the origin.

The third anchored column sharpens the determinant identity.
Write it as \(u_1=d-h(C)\mathbf1\), with \(\deg h\le3\)
and \(h(0)=0\). If \(q\) is nonconstant and divides \(p\),
then \(q\) cannot also divide \(r\) by the previous
common-root argument. At every one of rows 2–6 the two
zero reads then give \(d=-p/q\) evaluated as a polynomial:
if \(q\) vanishes at that abscissa, use the \(Av\)-read
and \(r\ne0\) there. The polynomial \(-p/q\) has degree
at most three and agrees with \(h\) at zero and the
three distinct abscissae of rows 2–4. They are therefore
equal. But then \((u_1)_5=0\), contrary to the third
pivot at row 5.

Thus either \(q\) is constant or \(p,q\) are coprime.
In both cases \(r/q=kX\) from the determinant identity
and \(r(0)=0\). Comparing coefficients again gives
\(p\) a nonzero multiple of \(X^m\) for some
\(1\le m\le4\), with \(k=1/(m+1)\). This gives actual
column identities, not only equalities at the first sites:
\[
           Av=\frac{Cv}{m+1},\qquad
           A(Cv)=\frac{C^2v}{m+2}.
\]
The second follows from \(Lv=0\) and the first.
In particular \(A_{88}=x/(m+2)\). If \(q\) is constant
then \(m=4\), since otherwise \(-p/q\) is a degree-three
polynomial and the same comparison with \(h\) applies.

### The grade-seven commutator excludes a first active origin at row 7

In the same seventh-origin case, the column \(Cv\) starts at
row 8: it vanishes at row 7 because that abscissa is zero,
and \((Av)_8=xv_8/(m+1)\ne0\) gives \(v_8\ne0\).
Thus \(z=L(Cv)\) starts at row 8 as well, since
\(L_{88}=-A_{88}^2\ne0\). But \(z_9=0\). Indeed,
\(C\) vanishes there and \(A(Cv)=C^2v/(m+2)\), so
\[
                   z_9=-\frac{m+3}{m+2}(AC^2v)_9=0.
\]
The only possible earlier contribution to \((AC^2v)_9\)
is from row 8, and \(A_{98}=0\).

By grade, \(z\in F_7\) has the actual form
\(z_i=d_i[T(c_i)+d_i D(c_i)]\), with
\(\deg T\le4\), \(\deg D\le1\).
The zero reads at the two active origin stages 7 and 9
imply \(T(0)=D(0)=0\) because the two cubic values there
are nonzero and distinct. Write \(h_{\mathrm{split}}\)
for the degree-at-most-three polynomial giving the actual
cubic values at the four left split stages. All four of
these occur among rows 2–6, where \(z\) is zero.
Hence \(T+h_{\mathrm{split}}D\) has those four distinct
proper roots and the root zero, and is identically zero
in degree at most four. Because \(z\ne0\), it follows that
\(D\) is a nonzero multiple of \(X\).

Let \(x=c_8\), the completed proper abscissa. The zero
read of \(z\) at the first copy of \(x\), where
\(d_i D(x)\ne0\), now forces \(d_i=h_{\mathrm{split}}(x)\).
Thus the five proper cubic values at rows 2–6 all come
from \(h_{\mathrm{split}}\). On the other hand, \(v\)
vanishes at those same five distinct abscissae. So the
polynomial \(p+q h_{\mathrm{split}}\) of degree at most
four is identically zero. This is impossible: for linear
\(q\) it contradicts the exclusion of \(q\mid p\) above,
and for constant \(q\) it contradicts \(\deg p=4\).
This excludes the seventh-origin case. Only row 8
remains as a first active origin in this chart.

### The eighth-origin case has two low-grade suffix directions

Keep the same chart and suppose the active origins are rows 8
and 9. Let \(a\) be the proper abscissa completed on the left,
\(h\) the left split cubic, and \(Q\) the monic hull of the
four left split abscissae. All of these proper sites occur
through row 7. The fifth primitive identity above gives
\(h(0)\ne0\): evaluate \(F/M+h\ell=\lambda Q\) at zero,
where \(M=X(X-a)\) and \(M^2\mid F\).

The actual columns in \(E_5\) vanishing through row 7 have
exactly the following form, with \(g\) affine:
\[
  (C-aI)\bigl[g(C)(d-h(C)\mathbf1)
                  +\lambda_g Q(C)\mathbf1\bigr],
  \qquad \lambda_g=\frac{h(0)g(0)}{Q(0)}.
\]
Indeed the two copies at \(a\) make both polynomial
coefficients divisible by \(X-a\). After division the
four split reads force the polynomial part plus \(hg\)
to be a multiple of \(Q\), and the literal origin fixes
that multiple. In particular the subspace with zero
eighth read is the line of the anchored fifth
\(U=M(C)(d-h(C)\mathbf1)\). The eighth read is
\(-a d_8 g(0)\).

Similarly the actual columns in \(F_7\) vanishing through
row 7 are spanned by the pointwise product
\(d\odot(C-aI)(d-h(C)\mathbf1)\). For \(d(T(C)\mathbf1+D(C)d)\)
in this suffix, the pair at \(a\) gives \(T(a)=D(a)=0\),
and the four splits then give \(T+hD=0\) by degree four.
These two suffix descriptions apply whether row 7 is
split or completes the proper pair.

Write \(v=p(C)\mathbf1+q(C)d\) for the anchored fourth
starting at row 7, and \(Av=(Jp)(C)\mathbf1+r(C)d\).
Here \(p\) is nonzero: its vanishing identically would
force the affine \(q\) to vanish at the distinct proper
labels before row 7. (Those five sites occupy at least
four proper labels, and their cubic values are nonzero.)
The actual \(Av\) vanishes through row 7, as \(A_{77}=0\).
Therefore \(r(0)\ne0\). Otherwise \(Av\) belongs to the
line \(\mathbb R U\), but the pure part of nonzero \(U\)
has a simple origin zero, since \(h(0)\ne0\), whereas
\(Jp\) has a double origin zero. This would force \(Av=0\)
and then \(Jp=0\), contrary to \(p\ne0\).

Put \(x=c_7\ne0\). Comparing \((C-xI)v\) to \(Av\) in
the two-dimensional suffix shows that
\[
      (C-xI)v=-\frac{xq(0)}{r(0)}Av+\beta U
\]
for a scalar \(\beta\); the coefficient follows by
evaluating at row 8. The actual eighth row of \(Lv=0\)
now determines the diagonal:
\[
 A_{88}=\frac{-x r(0)}{r(0)-xq(0)}.
\]
In fact \(-xA_{87}v_7=A_{88}(Av)_8\), and
\(A_{87}v_7=d_8[r(0)-A_{88}q(0)]\), which proves the
formula without assuming its denominator is nonzero.
This argument determines the eighth diagonal even when
\(q(0)=0\). It is a reduction, not an exclusion.

### The two active origin stages exclude the eighth-origin case

Use the preceding eighth-origin reduction. Write \(D=A_{88}\),
\(E=A_{99}\), and \(B_{98}=A_{98}\). At row 9 the anchored
fourth and its primitive have reads \(q(0)d_9\) and
\(r(0)d_9\). The only earlier nonzero read of \(Cv\) that
can contribute to this row is \(xv_7\). Consequently the
actual row equations are
\[
 \begin{aligned}
 A_{97}v_7&=r(0)d_9-q(0)(B_{98}d_8+E d_9),\\
 -x A_{97}v_7&=r(0)(B_{98}d_8+E d_9).
 \end{aligned}
\]
Eliminate \(A_{97}v_7\) and use the eighth diagonal formula.
This gives \(B_{98}d_8+E d_9=Dd_9\). Thus the restriction
of \(A\) to the two origin stages, on columns vanishing
through row 7, has eigenvector \((d_8,d_9)^{\mathsf T}\)
with eigenvalue \(D\).

Now apply \(L\) to \(Av\), which starts at row 8 and
restricts to \(r(0)(d_8,d_9)^{\mathsf T}\) on the two
origin rows. The two abscissae coincide, so \(CA-AC\)
is zero on this block. Hence the normalized reads of
\(L(Av)\), divided by \(d_i\), are the *same* nonzero
number \(-r(0)D^2\) at both stages. But \(L(Av)\in F_7\)
also vanishes through row 7. Its suffix description above
makes these normalized reads a common scalar times
\(-a(d_i-h(0))\). They cannot be equal and nonzero, since
\(a\ne0\) and \(d_8\ne d_9\). This is a contradiction.

This excludes the whole both-complete-endpoint, four-split
center chart of the nine-abscissa, cubic-square-leak,
zero-Schur-rank carrier. It does not exclude other charts
or improve the unrestricted order-fourteen DIRK bound.

### One primitive equation for all four-split endpoint assignments

The previous exclusion uses zero as a complete left label and
one as a complete right label. For the remaining assignments,
the reduced and unreduced scalar primitives differ. The
correction can be determined before solving for either stage
matrix.

In the same four-split central configuration, normalize the
left fifth \(u=p(C)(d-h(C)\mathbf1)\) with \(p\) monic, put
\(G=-ph\), and let \(F=JG\) be its scalar primitive. Use the
reduced active reads of \(Au\), namely \(F-\alpha\Pi+dp\ell\),
with \(\ell\) affine. The two complete left pairs force the
cubic coefficient to be divisible by \(p\). Their zero reads
and the four split zero reads give
\[
             F-\ell F'= \lambda pQ+\alpha\Pi ,
              \qquad \lambda\ne0.
\]
Unlike the corresponding formula in the both-complete case,
this equation is valid whether or not either endpoint is on
its own side. Since \(F(0)=F'(0)=0\), it gives
\[
             \alpha=-\lambda\,p(0)Q(0)/\Pi(0).
\]
Thus after scaling \(u\) to make \(\lambda=1\), the right-hand
side is a known polynomial from the abscissae and the cubic
pair law. Keep \(F(0)=0\) and \(F'\) divisible by \(p\)
when solving the equation. The reverse orientation is the
same calculation with \(Y=1-X\) and the opposite fifth.
These formulas do not identify \(F\) with its reduced
scalar part when the complete pair at zero is on the wrong
side or at the center.

For fixed affine \(\ell\) of slope \(s\), the operator
\(F\longmapsto F-\ell F'\) is triangular in a monomial basis
through degree six, with diagonal entries \(1-ks\)
for \(k=0,\ldots,6\). Unless \(s=1/k\) for some
\(1\le k\le6\), it therefore determines at most one
polynomial \(F\) for the given \(\ell\). At each exceptional
slope there is at most one free coefficient: in the coordinate
\(Y=X-\operatorname{root}(\ell)\) only the diagonal entry
for \(Y^k\) is zero. The endpoint and divisibility conditions
can be checked after this linear solve.

The same reduction keeps the weak moment equations small.
Put \(a=q(X)(X-\xi)\), where \(q\) is the opposite complete-pair hull.
For each \(0\le j\le4\), quadrature integrates \(apQX^j\)
to zero, so integration by parts gives
\[
 \int_0^1 F\bigl[aX^j+(\ell aX^j)'\bigr]\,dX
 =
 [F\ell aX^j]_0^1+\alpha\int_0^1\Pi aX^j\,dX .
\]
The last term only uses the endpoint values of \(aX^j\):
subtract its affine endpoint interpolant, divide the result
by \(X(1-X)\), and apply the degree-five orthogonality of
the monic Jacobi polynomial proportional to \(\Pi\).
Thus both corrections are explicit boundary terms; there
is no need to introduce any of the individual split-stage
coefficients into these five equations. With correct
complete-endpoint assignments the boundary terms vanish
and recover the earlier test. This is a reconstruction and
moment reduction, not a new exclusion.

### Correct placement of even one endpoint is impossible in the four-split chart

The preceding closure actually extends to a single correctly
placed endpoint. By reflection it suffices that zero is a
complete left label; no assignment of one is assumed.
The origin still completes at row 9, and the first two
interior zeros are still at 5 and 7. The local fifth-, seventh-,
and eighth-origin arguments apply with unchanged hypotheses:
they use the forward split model and its true primitive,
the causal forward columns, and the rank flags, not the
opposite complete-endpoint primitive. The fresh-fifth branch
of the sixth-origin argument also applies: its last opposite
column only uses the unconditional rank-zero flag at row 5,
not the abscissae on the right. It remains to give a
one-sided proof for the sixth-origin, repeated-fifth branch.

Take that branch and normalize the repeated proper left label
to 1. The determinant calculations above fix the other two
early abscissae as the roots of
\[
             B=X^2-\frac{23}{25}X+\frac4{25}.
\]
Their actual cubic reads, after scaling the nonzero cubic
model, are \(h=X(10X^2-12X+3)\) evaluated at those roots.
They are both split labels. Write the middle split model as
\(H=h+B(vX+w)\) and the proper and origin hull as \(M=X(X-1)\).
Its scalar primitive is \(F=-J(MH)\) because zero is
complete left, and \(F(1)=0\) because the pair at 1 is also
complete. Direct integration gives \(1500 F(1)=v-25\).
Set \(v=25\). The affine multiplier of the actual primitive
is uniquely fixed by \(F/M+h\ell=0\bmod B\): multiplication
by \(h\) is invertible modulo \(B\) since the actual split
cubic values are nonzero. This gives \(\ell=X+6w/175\).
The other two distinct split labels would have to be roots
of the quadratic
\[
                \frac{F/M+H\ell}{B}
                    =\frac{(175X+6w)^2}{1050}.
\]
It has only one distinct root. This contradiction replaces
the 210-assignment interval replay for the repeated fifth;
that replay remains reproducible as a historical check.
The [shared symbolic checker](../tools/check-dirk14-cubic-repeat-hulls.py)
verifies the three polynomial identities. The proof does not
use a right endpoint assignment, resolve both incorrectly
placed endpoints, or change the unrestricted bound.

### With an incorrectly placed origin, the proper pairs cannot bracket the fourth and middle pivots in this way

Continue the four-split, common-center case and suppose zero is
not a complete left label. Thus \(h(0)=0\). Let \(k\) be the
complete left label finished before row 9 and \(a\) the label
completed at row 9. We exclude the particular chronology in
which row 7 finishes \(k\) and row 8 is the first copy of \(a\).
In that chronology rows 2–6 contain the four split sites and
the other copy of \(k\). The fourth pivot is at row 7: it
cannot be earlier than 7, and a pivot at 8 would require an
earlier complete origin. In particular \(A_{77}=0\).

Write the anchored fourth and its true primitive as
\(v=p(C)\mathbf1+q(C)d\) and \(Av=(Jp)(C)\mathbf1+r(C)d\).
The four splits and the literal origin give \(p+hq=0\)
identically, by degree four. Then the first \(k\)-read of
\(v\) is zero and its second is nonzero, so the first cubic
value at \(k\) is \(h(k)\ne0\). The zero reads of \(Av\)
at both copies give \(Jp(k)=r(k)=0\). The four splits,
\(k\), and zero give \(Jp+hr=0\) identically, by degree
five. Here \(q\) is affine, \(r\) at most quadratic, and
\(p\ne0\) because \(h\) is nonzero and \(v\ne0\).
The anchored primitive lemma applied to \(J(-hq)=-hr\)
implies that every distinct root of \(h\) is a root of
\(r\). Since \(0\) is a root of \(h\) and \(k\) is not,
\(r\) is a nonzero multiple of \(X(X-k)\), and
\(h\) is a nonzero multiple of \(X^m\).

Set \(\delta_i=d_i-h(a)\) on the two \(a\)-stages,
and \(s=a-k\ne0\). The first \(\delta_8\) is nonzero
by the earlier rule for the label completed at row 9.
Also \(r(a)\ne0\). The primitive \(Av\) starts at row 8
and on the two \(a\)-stages its values are \(r(a)\delta_i\).
Using \(Lv=0\) at row 8 and \(v_i=q(a)\delta_i\) there
gives
\[
 A_{88}\bigl(r(a)+s q(a)\bigr)=s r(a).
\]
At row 9 the same calculation eliminates \(A_{97}v_7\):
\[
 \begin{aligned}
 A_{97}v_7
    &=r(a)\delta_9-q(a)(A_{98}\delta_8+A_{99}\delta_9),\\
 s A_{97}v_7&=r(a)(A_{98}\delta_8+A_{99}\delta_9).
 \end{aligned}
\]
It follows that \((\delta_8,\delta_9)^{\mathsf T}\) is an
eigenvector for the two-row block with eigenvalue \(A_{88}\).
Because their abscissae coincide, \(L(Av)\) has reads
\(-A_{88}^2 r(a)\delta_i\) at those two stages.

On the other hand, \(L(Av)\in F_7\) vanishes through 7.
Writing its general form as \(d(T(C)\mathbf1+D(C)d)\)
with degrees four and one, the pair at \(k\) forces
\(T(k)=D(k)=0\). Then the four splits and \(k\) imply
\(T+hD=0\); \(D\) is proportional to \(X-k\).
Thus the same two reads are proportional to \(d_i\delta_i\).
Their proportionality factor is nonzero because the eighth
read is nonzero. As \(d_8\ne d_9\), we must have
\(\delta_9=0\): the second copy at \(a\) has cubic
value \(h(a)\).

Now \(hh^\ast=\Pi\) at the four split labels and both complete
left labels, since each contains a read of \(h\) and the
sum of the paired cubic values is \(h+h^\ast\).
Use the pairing of \(K(C)(d-h(C)\mathbf1)\) with the opposite
fifth, as in the earlier monomial exclusion. Its pointwise
product can only be supported at the central pair; the
literal initial read is zero since \(h(0)=0\).
Taking \(K=(X-\xi)\) times an arbitrary affine polynomial
and additional marks through degree three gives
\[
             \int_0^1 h(X)(X-\xi)H(X)P(X)\,dX=0,
                         \qquad \deg P\le4 ,
\]
where \(H\) is the scalar model of the opposite fifth.
Since zero is not complete left and cannot be split, it is
either central or complete right; hence \((X-\xi)H\)
vanishes at zero. It vanishes at one by the opposite anchor.
Taking \(P=(X-\xi)H/[X(1-X)]\) now gives a nonzero integral:
\(h\) is a nonzero monomial and the other factor is a
nonzero square times \(X(1-X)\). This contradiction
excludes the stated chronology, not the remaining endpoint
assignments or the entire width.

### Earlier completion of the other pair fixes both late diagonals

Keep zero outside the complete left labels. Suppose the
pair at \(k\) is complete before row 7 but neither copy of
\(a\) occurs before row 7. The first five active rows then
contain three splits and the pair at \(k\). For the fourth
\(v=p(C)\mathbf1+q(C)d\), those three split roots, \(k\),
and zero give \(p+hq=0\) identically.
The fourth is nonzero at 7, so row 7 must be the first \(a\),
not the last split. Thus row 8 is the final split at \(x\),
and row 9 completes \(a\). The coefficient \(q\) is
proportional to \(X-k\).

Put \(Z=Av=(Jp)(C)\mathbf1+r(C)d\), and let \(Q_3\) be
the hull of the three early splits. Since \(Z\) is zero
through 7, its two zero reads at \(k\) give \(r(k)=Jp(k)=0\),
and
\[
                  Jp+hr=\nu X(X-k)Q_3 .
\]
In fact \(\nu\ne0\). Otherwise \(h\mid Jp\) and \(h(0)=0\)
force \(r(0)=0\) by anchored primitive divisibility.
Then \(r\) is a nonzero multiple of \(X(X-k)\).
But the seventh zero read would give \(d_7=h(a)\),
contrary to the first-copy mismatch. Thus \(Z_8\ne0\).
Also, the actual equation at row 7 gives
\(r(a)(d_7-h(a))=-\nu a(a-k)Q_3(a)\ne0\),
so \(Z_9=r(a)(d_9-d_7)\ne0\).

Since \(v_8=0\), applying \(Lv=0\) at row 8 gives
\(A_{88}=x-a\). At row 9 it gives
\(A_{98}Z_8+A_{99}Z_9=0\), since \(c_7=c_9=a\) and
\(v_8=0\). In particular the two local reads of \(LZ\) are
\[
             (LZ)_8=-(x-a)^2 Z_8,\qquad
             (LZ)_9=2(x-a)A_{99}Z_9 .
\]
For the second identity, the commutator contributes
\((a-x)A_{98}Z_8\), and the squared action contributes
\(-(x-a)A_{98}Z_8\), as \((AZ)_9=0\).

To determine the ratio of these two nonzero reads, write
\(LZ=d(T(C)\mathbf1+D(C)d)\in F_7\). Its zeros through 7
give \(T+hD=\lambda(X-k)Q_3\), \(D(k)=0\), and, at the
first \(a\), \(D(a)=\lambda r(a)/(\nu a)\).
Consequently its eighth and ninth reads are respectively
\(d_8\lambda Z_8/(\nu x)\) and \(d_9\lambda Z_9/(\nu a)\):
the eighth site is split; the ninth differs from the
seventh only by the change in cubic value. Dividing the
two expressions yields
\[
                    A_{99}=-\frac{(x-a)x\,d_9}{2a\,d_8}.
\]
Thus both late diagonals and the strict tap \(A_{98}\) are
determined, and none is zero. This is a necessary condition
for this chronology, not an exclusion.

### A common fourth-to-fifth relation for the remaining endpoint assignments

Suppose zero is not a complete left label, so \(h(0)=0\).
Write \(a\) for the label whose pair completes at 9,
\(k\) for the other complete left label, and \(y=c_7\).
As above, the fourth \(v\) starts at 7, with \(A_{77}=0\),
and the first cubic value at \(a\) differs from \(h(a)\).
Through row 8 there are the four left split sites, the
complete pair at \(k\), and the first copy of \(a\).

The columns in \(E_5\) with zero reads through 8 are
exactly the multiples of \(U=(C-aI)(C-kI)(d-h(C)\mathbf1)\).
Indeed, write such a column as \(P(C)\mathbf1+Q(C)d\).
The pair at \(k\) makes \(X-k\) divide both coefficients.
The polynomial \((P+hQ)/(X-k)\) has degree at most four
and vanishes at the four splits and at zero. Thus it is
identically zero. The mismatched first copy at \(a\)
then forces \(Q(a)=0\), giving the stated line.
In the same prefix the only vanishing \(F_7\) column is
zero: for \(d(T(C)\mathbf1+D(C)d)\), the pair at \(k\)
and the four split roots force \(T+hD=0\), and the mismatch
forces \(D(a)=0\) in addition to \(D(k)=0\).

It follows that the space of columns in \(E_5\) vanishing
through row 7 has dimension at most two, by restricting
to the eighth coordinate. In fact
\[
                       (C-yI)v,\qquad Av
\]
are a basis of that space. Both columns vanish through 7
by their construction and the zero seventh diagonal.
For independence write \(p\) for the pure scalar model of
\(v\). It is nonzero: otherwise its affine cubic multiplier
would vanish at multiple distinct nonzero reads before 7,
and \(v\) would vanish. Also \(p(0)=0\). The two displayed
columns have pure scalar models \((X-y)p\) and \(Jp\).
Their orders of vanishing at zero differ by one, since
\(y\ne0\), which proves independence.

In particular there are unique scalars \(\gamma,\delta\)
such that \(U=\gamma(C-yI)v+\delta Av\). The two polynomial
coefficients of this identity can be compared separately.
Applying \(L\) gives \(\gamma L(Cv)+\delta L(Av)=0\).
These relations follow without an endpoint choice on the
right, a matrix completion, or a new order condition.
They reduce the remaining prefix cases but do not exclude them.

In fact \((Av)_8\ne0\) in every such chronology. If \(Av\)
vanished through 8, then \(A^2v\) would also vanish there,
and \(Lv=0\) would give \(A(Cv)=0\) there. The eighth read
of \(A(C-yI)v\) is just \(A_{88}(c_8-y)v_8\), so
\((C-yI)v\) would also vanish through 8, since
\(A_{88}\ne0\). Two independent columns cannot lie in
that one-dimensional space. Thus \(\gamma\ne0\) in the
relation above.

Put \(x=c_8\) and \(Z=Av\). The eighth equation in
\(Lv=0\) is \((x-y)A_{87}v_7=A_{88}Z_8\), which rules
out \(x=y\). Since \(A_{87}v_7=Z_8-A_{88}v_8\) and
\(\gamma(x-y)v_8+\delta Z_8=0\), it also gives
\[
                        A_{88}=\frac{x-y}{1-\delta/\gamma}.
\]
Thus the same coefficient that expresses the anchored
fifth in the two-column basis determines the eighth
diagonal in all remaining chronologies.

### At fixed stage data the fourth-to-fifth relation has at most four candidates

Fix the left abscissae, their actual cubic values, and the
left split model in the preceding chart. Rescale the fourth
to absorb \(\gamma\ne0\), and put \(s=\delta/\gamma\).
If \(G=-(X-a)(X-k)h\) is the pure model of \(U\), its
relation to the pure model \(p\) of the rescaled fourth is
\[
                      G=(X-y)p+sJp,\qquad y=c_7\ne0 .
\]
Write \(G=\sum_{j=1}^5 g_j X^j\) and
\(p=\sum_{j=1}^4 p_j X^j\). From the low coefficients
one obtains, with \(p_0=0\),
\[
 y p_j=(1+s/j)p_{j-1}-g_j\quad(1\le j\le4),
                 \qquad (1+s/5)p_4=g_5 .
\]
The last equation is equivalent to
\[
       y^4g_5+\sum_{j=1}^4 y^{j-1}g_j
                         \prod_{i=j+1}^5(1+s/i)=0 .
\]
This is a nonzero polynomial in \(s\): the term for the
first nonzero \(g_j\) has strictly larger degree than
all subsequent terms (if only \(g_5\) is nonzero, the
equation is a nonzero constant). Thus at most four
values of \(s\) can occur. No division by \(1+s/j\) is
needed, so no exceptional values of that form are lost.

For each value, the recurrence fixes \(p\). Since \(v\)
vanishes before 7, any two distinct abscissae of its
earlier active zero reads fix the affine cubic multiplier
of \(v\): at each it is \(-p(c_i)/d_i\). If \(s\ne0\),
the cubic multiplier of \(Av\) then follows from the
same relation \(U=(C-yI)v+sAv\). If \(s=0\), comparing
the cubic multipliers instead gives
\((X-y)q=(X-a)(X-k)\), so \(y\) must be one of the two
complete labels. The primitive multiplier in this branch
can be recovered directly by interpolation on three
distinct active zero reads through 7. This is a finite
test at fixed stage data, not finiteness of the allowed
stage data or an order-fourteen exclusion.

### An exact ninth-row compatibility test for the misplaced-origin chart

Use the same normalization \(U=(C-yI)v+sZ\), \(Z=Av\),
with \(y=c_7\), \(x=c_8\), and \(a=c_9\). Write
\(D=A_{88}=(x-y)/(1-s)\). In particular \(1-s\ne0\).
The column \(LZ\in F_7\) vanishes through row 7.
The \(F_7\) subspace with these zeros has dimension one:
it is detected by its eighth read (the subspace vanishing
through 8 is zero), and \(LZ\) supplies the nonzero read
\(-D^2 Z_8\). Therefore its ninth read, denoted by \(f_9\),
is determined by the fixed cubic values and abscissae
before any choice of the ninth matrix row.

Since \(Lv=0\),
\[
             AU=(C-yI)Z+(s-1)AZ.
\]
The left side vanishes through 9. Put
\(t=(a-y)/(1-s)\), \(e=A_{99}\), and \(b=A_{98}\).
The ninth row of this identity and the ninth component of
\(LZ\) give
\[
          b Z_8+e Z_9=t Z_9,\qquad
          f_9=(a-x-D)b Z_8-e t Z_9 .
\]
In the second equation the diagonal commutator is zero,
the off-diagonal commutator contributes \((a-x)bZ_8\),
and \((A^2 Z)_9=D b Z_8+e t Z_9\).
This exact pair of equations tests the ninth row even
when one coefficient is zero.

If \(Z_9\ne0\), eliminate \(b\):
\[
 \frac{f_9}{Z_9}=(a-x-D)t
                    -e\,\frac{(a-x)(2-s)}{1-s}.
\]
Also \(a\ne x\) in the remaining chronologies. Otherwise
row 8 is the first \(a\) and through 7 lie the four splits
and the complete \(k\). If \(k\) completes at 7, that
chronology was already excluded. If \(k\) completes
earlier, the strict fourth prefix contains three splits
and the complete \(k\). Then \(p+hq=0\) by those four
roots and zero, contradicting the nonzero fourth read
at row 7, which would be split.
Consequently this fixes the ninth diagonal and then the
strict tap unless \(s=2\), in which case require the
displayed compatibility rather than dividing.
If \(Z_9=0\), the original two
equations require \(b=f_9=0\). For the earlier-completion
chronology \(s=0\) and \(y=a\), the formula recovers the
previous expression for the ninth diagonal. This is
a necessary exact test, not a new exclusion.

### The ninth read of the fourth primitive cannot vanish

In the preceding misplaced-origin chart, suppose \(Z_9=0\),
where \(Z=Av\). The ninth-row compatibility then gives
\(A_{98}=0\) and \((LZ)_9=0\).
The first copy of \(a\) is at or before row 7, as just
proved. If \(k\) is already complete by row 7, the zero
reads of \(LZ\) through 7 and at 9 include both copies of
\(a,k\) and three split sites. In its representation
\(d(T(C)\mathbf1+D(C)d)\in F_7\) the two pairs force
\(D(a)=D(k)=0\), so \(D=0\); the five distinct abscissae
then force \(T=0\). This contradicts \((LZ)_8\ne0\).
Thus \(k\) completes at 8.

Let \(y=c_7\). It cannot be \(k\) by the already proved
contrast \(c_7\ne c_8\). If \(y\) is split, the first copy of
\(a\) is strictly before 7. The relation \(U=(C-yI)v+sZ\)
at row 9 yields \(v_9=0\) because \(a\ne y\).
The two copies of \(a\) then force \(p(a)=q(a)=0\)
for \(v=p(C)\mathbf1+q(C)d\).
The strict prefix contains three split sites. The polynomial
\((p+hq)/(X-a)\) has degree at most three and vanishes
there and at zero. Thus \(p+hq=0\), contradicting \(v_7\ne0\)
at the split \(y\).

The only remaining possibility is that row 7 is the first
\(a\). The strict prefix now contains all four split sites
and the first \(k\). Write \(Z=(Jp)(C)\mathbf1+r(C)d\).
The four splits and zero force \(p+hq=0\). The two zero
reads of \(Z\) on \(a\) give \(r(a)=Jp(a)=0\), and the
four splits, \(a\), and zero give \(Jp+hr=0\).
Since \(h(0)=0\), anchored primitive divisibility gives
\(r(0)=0\), so \(r\) is a nonzero multiple of \(X(X-a)\).
In particular \(r(k)\ne0\). The first \(k\)-read of \(Z\)
then forces its cubic value to be \(h(k)\).
It follows that all five proper reads in rows 2–6 have
cubic values given by \(h\). But the anchored third
starting at row 5 is \(d-\widetilde h(C)\mathbf1\)
after normalization: the pure case would require an
earlier active origin. Its zero reads at rows 2–4 and
the literal origin force \(\widetilde h=h\), by degree
three and the distinctness of those clocks. Its fifth
read would therefore also be zero, a contradiction.

Thus \(Z_9\ne0\) throughout the remaining chart. Only the
exceptional value \(s=2\) in the preceding compatibility
can still leave the ninth diagonal undetermined by that
test. This does not close the other chronologies.

### The exceptional ninth-row value has a central test and cannot occur when row 7 is the first copy of \(a\)

Keep the same chart and suppose \(s=2\) in
\(U=(C-yI)v+sZ\), \(Z=Av\).
Writing \(M=C-yI\), the identity \(AU=MZ+AZ\) yields
the exact column relation
\[
                         LZ=-M^2 Z+(M-A)AU.
\]
Indeed \(LZ=M AZ-A MZ-A^2Z\), and substitution cancels
the two mixed terms. The anchored fifth \(U\) starts
at 10, with zero diagonals at 10 and 11, so \(AU\)
vanishes through 10 and \(A^2U\) through 11.
The \(F_7\) column \(LZ\), determined at fixed stage data
by its vanishing prefix through 7 and its eighth read,
therefore has the additional fixed-data tests
\[
 \begin{aligned}
    (LZ)_i &= -(c_i-y)^2 Z_i &&(i=8,9,10),\\
    (LZ)_{11}&=-(\xi-y)^2 Z_{11}+(\xi-y)(AU)_{11}.
 \end{aligned}
\]
The last two equations do not contain the free ninth
diagonal. They use the actual primitive \(AU\) with
its corrected scalar part when zero is misplaced.

If \(y=a\), the ninth read of \(LZ\) is zero.
If \(k\) completed by row 7, these zeros through 7
and at 9 include both complete pairs and three splits.
As in the ninth-read argument above, they would force
\(LZ=0\), contrary to the eighth read. Hence \(k\)
completes at 8. The strict prefix of \(v\) then contains
the four splits and the first copy of \(k\).
Write \(LZ=d(T(C)\mathbf1+D(C)d)\). Its two zero
reads at \(a\) give \(T(a)=D(a)=0\); the four split
zeros and \(a\) give \(T+hD=0\).
Since \(LZ\ne0\), the affine \(D\) is a nonzero
multiple of \(X-a\). The first \(k\)-read, also zero,
now forces \(d_i=h(k)\) there.
All five earlier proper reads thus agree with the split
cubic. The anchored third would agree with \(h\) at the
three distinct earlier abscissae and at zero, and hence
also have zero fifth read. This is impossible.
Thus \(s=2\) cannot occur with \(y=a\). The other
exceptional chronologies remain open.

### Central calibration does not require correctly placed endpoints

The central calibration and mixed pairing equations above
extend to the remaining endpoint assignments by distinguishing
the scalar models from the reduced active coefficients.
Use \(F=JG,\ K=J^\ast H\) as before, but put
\(R=F-\alpha\Pi,\ S=K-\beta\Pi\). The actual active reads
of the two primitives are \(R+dp\ell,\ S+dqm\), and their
primitive identities are \(R/p+h\ell=\lambda Q\) and
\(S/q+h^\ast m=\mu Q\).
At the central abscissa the calibration becomes
\[
 \frac{\lambda}{\ell}+\frac{\mu}{m}=0,\qquad
 \frac R p+\frac S q=0,\qquad
 \frac{RS}{pq\ell m}=\Pi,\qquad
 \frac{b_{11}}{b_{10}}=\frac m\ell .
\]
The proof is unchanged at the two active sites: their
zero primitive reads give \(d_{10}=-R/(p\ell)\) and
\(d_{11}=-S/(qm)\); the complementary reads and the
nonzero central tap give \(\ell m\ne0\) and the weight
ratio. Their sum, product and zero weighted mean give
the other three identities.

The mixed moments, however, still use the unreduced
scalar models on the integral side. If \(w_\xi=b_{10}+b_{11}\),
the two unmarked mixed moments are
\[
 \int_0^1 GH=w_\xi pq(hh^\ast-\Pi),\qquad
 \int_0^1 FH=w_\xi q R\frac{\lambda Q}{\ell},
\]
where the right sides are evaluated at \(\xi\).
The first is unchanged, and the second follows from
the same one-row overlap and zero weighted cubic mean,
now with \(R=-p\ell d_{10}\). In particular substituting
\(R\) for \(F\) inside the integral is not valid.

Thus these six previously separate tests can be applied
to crossed or central endpoint assignments without
enlarging the stage-matrix reconstruction. In particular
once the split hull and the two cubic models up to scale
are fixed, the first equation again fixes their relative
scale and the product equation is invariant under this
normalization. This is a common necessary screening
test, not a further exclusion.

### A univariate reconstruction for every incorrectly placed endpoint

Fix the abscissae in the four-split chart with zero not
complete left. In the normalized primitive equation
\(F-\ell F'=S\), let
\(S=pQ-p(0)Q(0)\Pi/\Pi(0)\), a known polynomial of degree
at most six. The two roots of \(p\), say \(a,k\), are
distinct and nonzero. The pure model satisfies
\(F'=-ph\) with \(h(0)=0\). Thus write
\[
        M=Xp,\qquad F'=M B,\qquad W=\ell B,\qquad
        \deg B\le2,\quad \deg W\le3 .
\]
Differentiation of the primitive equation eliminates
the affine multiplier:
\[
                        S'=M B-M'W-MW'.
\]
At each root \(t=0,a,k\) of the squarefree \(M\), this
specifies \(W(t)=-S'(t)/M'(t)\).
Let \(W_0\) be the degree-at-most-two interpolant of
these three values. Every possible pair is therefore of
the form
\[
 \begin{aligned}
      W&=W_0+uM,\\
      B&=B_0+2u M',\qquad
      B_0=(S'+M'W_0)/M+W_0'.
 \end{aligned}
\]
Here \(B_0\) is polynomial of degree at most two.
It remains only to require \(B\ne0\) and \(W/B\) affine.
Conversely these conditions determine \(F=J(MB)\) and
\(\ell=W/B\), and the differentiated equation implies
the original one since both sides vanish at zero.

There are in fact at most two such pairs, with no
leading-coefficient exception. Identify each polynomial
of degree at most three with its four coefficients and form
the \(4\times3\) matrix
\[
                T(u)=[B,\ XB,\ W].
\]
When \(B\ne0\), its first two columns are independent,
so the single condition \(\operatorname{rank}T(u)=2\) is
equivalent to \(W/B\) being affine. Its four maximal minors
are cubic polynomials in \(u\). Their leading coefficients
are the minors of \([2M',2XM',M]\), a rank-three matrix
because \(M\) is squarefree and \(M'\nmid M\).

For the sharper count, consider the vector of signed minors,
or equivalently the exterior product \(D(u)=B\wedge XB\wedge W\).
If its four coefficients have a common cubic factor, then
\(D(u)=f(u)D_3\), where \(D_3\ne0\) is its constant leading
coefficient. Every column of \(T(u)\) lies in the fixed
hyperplane spanned by \(M',XM',M\). In particular,
\(B_0,XB_0\) lie there. A functional defining this hyperplane is
\[
             L(P)=\sum_{M(t)=0}\frac{P(t)}{M'(t)^2}.
\]
Indeed, \(L(M)=L(M')=L(XM')=0\), by the leading coefficients
in Lagrange interpolation of \(1\) and \(X\). Its three
evaluation weights are nonzero. Thus the two equations
\(L(B_0)=L(XB_0)=0\) constrain the three values \(B_0(t)\)
to a line, generated by the values \(M'(t)\).
Consequently \(B_0\) is proportional to \(M'\).
In this case, for every \(u\) with \(B\ne0\), the condition
is merely \(M'\mid W_0+uM\), which holds for at most one
\(u\) since \(M'\nmid M\).

Otherwise the gcd of all four minors has degree at most
two. This gives a uniform candidate generator: take the
real roots of that gcd and reject any root with \(B=0\).
In the proportional case solve the linear remainder
equations instead. The test is invariant under a change
of polynomial coefficient basis, and naturally includes
linear and constant \(B\). It avoids both slope resonances
and pseudo-division leading-coefficient exceptions.

The two-candidate cap is sharp for the abstract primitive
equation (not necessarily for the RK label hull):
\(M=X(X-1)(X-2),\ B_0=-6X,\ W_0=-4X/3\) gives
admissible \(u=0,1\), with multipliers \(2/9,X/6\),
respectively. The exact coefficient-based implementation
and replay are in
[check-dirk14-fixed-label-primitives.py](../tools/check-dirk14-fixed-label-primitives.py).
For each fixed admissible RK label set this reduces the
two incorrect orientations to at most two candidates
each before split-product and central calibration tests.
It does not enumerate the label sets themselves or give
a new unrestricted stage bound.

### The remaining misplaced-endpoint hulls lie on a proper algebraic subset

The fixed-label rank condition also gives a nontrivial restriction on
the two *continuous* hull parameters. In the remaining four-split
case neither endpoint is correctly placed. Write the nine-label
hull as
\[
 X(X-1)T,\qquad T=(X-\tau)D_6-\kappa D_5.
\]
Let its seven nonendpoint roots be \(z_1,\ldots,z_7\).
There are only two possibilities for the forward complete-pair
hull \(p\) and the split hull \(Q\):

* \(p=(X-1)(X-z_i)\), and \(Q\) is any four of the other
  six nonendpoint roots (105 choices).
* \(p=(X-z_i)(X-z_j)\), with numerical endpoint \(1\) at the center and
  \(Q\) any four of the other five nonendpoint roots (105 choices).

The endpoint zero is
never split or complete left. These 210 choices exhaust
the forward primitive inputs, without specifying the order
of the stages on either side.

For each choice form its four maximal minors \(d_1,\ldots,d_4\)
of the coefficient pencil above, in lexicographic row-subset order.
Set
\[
 f=-5d_1+8d_2+3d_3+4d_4,\qquad
 g=7d_1+7d_2+9d_3+9d_4.
\]
Every viable primitive must make the degree-three homogeneous
Sylvester resultant of these two cubics vanish. This remains
necessary if either cubic drops in degree: a finite common
root still makes the fixed-size Sylvester matrix singular.

Clear denominators before forming the minors, by multiplying
all three columns of the pencil by \(\operatorname{disc}(M)\).
Indeed the interpolation of \(W_0\) is inversion of
multiplication by \(M'\) in the monic quotient by \(M\),
whose determinant is the resultant of \(M,M'\), up to sign
the discriminant. The subsequent division by the monic \(M\)
introduces no additional denominator in \(B_0\).
The only remaining denominators are rational constants from
the monic Jacobi polynomial and its nonzero value at zero.
They are all invertible modulo 1009.

Take the product of the 210 cleared Sylvester determinants.
It is a polynomial symmetric in the seven nonendpoint roots,
hence a polynomial \(\mathcal R(\tau,\kappa)\) by the elementary
symmetric functions of the monic \(T\). Every tableau in
this remaining chart must satisfy \(\mathcal R(\tau,\kappa)=0\).
No expansion of this large product is needed to prove it is
nonzero. In \(\mathbb F_{1009}\) take
\[
 \tau=505=1/2,\quad \kappa=219,\quad
 \{z_i\}=\{56,113,135,505,875,897,954\}.
\]
The exact checker verifies the Jacobi hull factorization,
nine distinct labels, and nonvanishing of \(D_6\) at each.
For every one of the 210 selections the two cubic combinations
have degree three and are coprime modulo 1009; the discriminant
clearing multiplies them by units. Thus all 210 resultant factors
are nonzero at this single specialization, and so is their product.

Consequently the remaining real hulls are confined to a proper
algebraic subset of the two-parameter hull family. In particular,
the symmetric slice \(\tau=1/2\) admits only finitely many
candidate values of \(\kappa\), since the same modular witness
proves \(\mathcal R(1/2,\kappa)\) is not the zero polynomial.
This is an exact nonvanishing certificate and a necessary
algebraic restriction, not an enumeration of the exceptional
hulls or a proof that the real subset is empty. The checker
is the same fixed-label script linked above.

### The reflected complete-pair layout at a symmetric center is excluded

There is no four-split tableau in this chart with both endpoints
on the wrong sides, central abscissa \(\xi=1/2\), and complete
pairs related by reflection:
\[
        p=(X-1)(X-a),\qquad q=X(X-1+a).
\]
No reflection symmetry of the tableau or of its individual
weights is assumed. The hypothesis concerns only the complete
abscissae. In particular \(a\ne0,1,1/2\).
Since the central abscissa is a root of \(T\),
\(\tau=1/2\). The root \(a\) determines
\[
 \kappa=\frac{(a-1/2)D_6(a)}{D_5(a)},\qquad
 Q=\frac{(X-1/2)D_6-\kappa D_5}
          {(X-a)(X-1+a)(X-1/2)} .
\]
Here \(D_5(a)\ne0\): if it vanished, the hull equation
and \(a\ne1/2\) would give the forbidden \(D_6(a)=0\).
Also \(Q(0)\ne0\) by distinctness of the split abscissae.
All the input polynomials of the forward pencil are now
rational functions of the single variable \(a\).

First, take the six pairwise resultants of its four maximal
minors, after denominator clearing and removing content in
\(a\). The exact calculation in the fixed-label checker
verifies that every removed denominator or content factor
has its zeros among
\[
 a(a-1)(2a-1)D_5(a)\operatorname{num}(Q(0))=0,
\]
which is excluded. The greatest common divisor of the six
resultants, after removing the same forbidden factors, is
an irreducible polynomial \(P\) of degree 48 over
\(\mathbb Q\). Thus any remaining \(a\) is a root of \(P\).

Second, the two normalized primitives must have the same
coefficient parameter \(u\) when written in their respective
coordinates \(X\) and \(1-X\). To prove this, work in
\(\mathbb Q[a]/(P)\). A witness modulo 1009 at
\(a=912\) (a root of the reduction of \(P\)) gives the
gcd of the first two unscaled pencil minors as a linear
polynomial with root \(u=410\). Both minors are cubic there.
Consequently the six coefficient rows of their multiples
by \(1,u,u^2\), regarded as rows in degrees zero through five,
have a nonzero five-row minor in columns one through five.
The checker verifies this modulo 1009. The same minor is
nonzero in the number field: all denominators are invertible
at this specialization, and \(P\) is irreducible.
At an actual solution the evaluation column
\((1,u,\ldots,u^5)^\mathsf T\) must be annihilated by all
six rows. The nonzero minor determines its last five
entries uniquely in the number field, and the determined
\(u\) specializes to 410. The reflected orientation has
exactly the same normalized equation (the split hull is
invariant under reflection), so its parameter is the same.

Finally, let \(h=-XB\) for this unique normalized parameter.
The actual opposite cubic is proportional to \(h(1-X)\).
The split-product relation requires the two remainders
\[
       h(X)h(1-X)\bmod Q,\qquad D_6\bmod Q
\]
to be proportional. However the minor of these two
coefficient columns on degrees zero and one is 706 at the
same specialization modulo 1009. This proves that the
minor is nonzero in the number field, and hence under every
embedding corresponding to a root of \(P\). It contradicts
proportionality. This excludes the stated layout over the
reals without isolating the roots of the degree-48 polynomial.
The modular calculation certifies nonvanishing in a
characteristic-zero number field; it is not a claim that a
finite-field exclusion by itself lifts to the reals.

This eliminates a symmetric-abscissa **subcase** of the
remaining four-split chart. Other central abscissae and
nonreflected complete-pair choices are not eliminated by
this argument. No unrestricted stage bound or Lean
certificate is asserted.

### No reflection-invariant split hull remains in the four-split chart

The preceding exclusion extends to every layout whose four split
abscissae are invariant under \(X\mapsto1-X\), including the
layouts with a numerical endpoint at the center. In fact,
reflection invariance of the split hull implies \(\tau=1/2\).
Choose any distinct reflected pair of split roots \(x,1-x\);
the even and odd parities of \(D_6,D_5\) about \(1/2\), and
\(D_6(x)\ne0\), give
\[
 x=\tau+\kappa D_5(x)/D_6(x),\qquad
 1-x=\tau-\kappa D_5(x)/D_6(x).
\]
Adding gives the asserted value of \(\tau\).
The four split roots consist of two reflected pairs, since
\(1/2\) is the only fixed point of reflection and their
number is even. The seven nonendpoint roots of \(T\)
are reflection invariant, so the three nonsplit ones
are \(1/2,a,1-a\). Thus \(\kappa,Q\) have exactly the
one-parameter expressions of the preceding calculation.

Neither endpoint can be correctly placed, by the earlier
chronological exclusions. If the central clock is a
nonendpoint, the two complete pairs must each contain
one endpoint, on its wrong side. If the central clock
is an endpoint, reflect if necessary to make it 1;
the right complete pair contains zero and the left
contains two nonendpoints. Up to reflection and exchanging
\(a,1-a\), the possible normalized forward and reflected
complete hulls are exhausted by
\[
\begin{array}{c|cc}
\text{central clock} &p(X)&q(1-X)\\ \hline
1/2&(X-1)(X-a)&(X-1)(X-a)\\
a&(X-1)(X-1/2)&(X-1)(X-a)\\
1&(X-a)(X-1+a)&(X-1)(X-1/2)\\
1&(X-a)(X-1/2)&(X-1)(X-a).
\end{array}
\]
The first row is excluded above. For the remaining rows,
the same denominator and content checks and six pairwise
resultants of maximal minors give the following degrees of
the necessary saturated factors:
\[
\begin{array}{c|r}
p&\deg R_p(a)\\ \hline
(X-1)(X-a)&48\\
(X-1)(X-1/2)&12\\
(X-a)(X-1+a)&76\\
(X-a)(X-1/2)&42 .
\end{array}
\]
These are computed over \(\mathbb Q\), removing only the
forbidden factors listed in the preceding proof. Both
normalized primitive equations must hold at the same
parameter \(a\). The three corresponding joint gcds,
of factors of respective degrees \((12,48)\), \((76,12)\),
and \((42,48)\), are all constant. The shared exact
checker verifies these identities, including all content
and denominator guards. This excludes all three rows
without the modular split-product test needed for the
first row.

Hence no remaining four-split layout has a
reflection-invariant split hull. Asymmetric split choices
inside a symmetric nine-clock hull are not excluded by
this result, nor are general nonsymmetric hulls.

### A central abscissa of \(1/2\) is impossible even with asymmetric splits

It remains to remove the assumption of reflection-invariant
splits when the central clock is \(1/2\). As before, this
central value forces \(\tau=1/2\), and incorrect endpoint
placement gives
\[
       p=(X-1)(X-a),\qquad q=X(X-b).
\]
If \(b=1-a\), the split hull is invariant under reflection
and has already been excluded. Otherwise, the distinct
nonendpoint roots \(1/2,a,1-a\) can be removed from \(T\).
Write
\[
       D=\frac{T}{(X-1/2)(X-a)(X-1+a)},\qquad
       Q=\frac{(X-1+a)D}{X-b}.
\]
Here \(D\) is a monic quartic depending on \(a\) only,
\(D(b)=0\), and \(a\) determines \(\kappa\) as in the
previous calculation. The quotient expression for \(Q\)
is exact at any such \(b\). In particular \(D(0)\ne0\).
No assumption about the individual tableau weights or
the relative stage chronology is made.

Form the same four forward pencil minors. Let
\(r_1,\ldots,r_6\) denote their six pairwise resultants
in the pencil parameter \(u\), after clearing denominators
and removing content. As verified by the exact checker,
every removed factor is supported on the forbidden zeros
of \(a(a-1)(2a-1)D_5(a)D(0)\).
A necessary condition on \(a\) is that all six
\(\operatorname{Res}_b(r_j,\operatorname{num}(D(b)))\)
vanish. Taking their greatest common divisor over
\(\mathbb Q\) and removing the same forbidden factors
leaves a single irreducible factor \(P\) of degree 180.

Work now in \(\mathbb Q[a]/(P)\). Reduce each \(r_j\)
and its first three multiples by powers of \(b\) modulo
\(D\). This gives rows of degree at most three in \(b\).
A possible column \((1,b,b^2,b^3)^\mathsf T\) must
annihilate all these rows, since \(D(b)=r_j(a,b)=0\).
At the specialization modulo 1009 with \(a=891\),
the checker verifies \(P(a)=0\), nonvanishing of the
forbidden-factor product, and that \(D\) retains degree
four. All six resultant remainders vanish at \(b=901\),
and a three-row minor on the columns of degrees one,
two and three is nonzero. The latter minor is therefore
nonzero in the characteristic-zero number field.
As in the degree-48 proof, Cramer's rule uniquely
determines \(b\) in that field and its specialization is
901. In this way, the reduction to a single number
field requires no isolation of degree-180 algebraic
numbers.

Finally, the opposite normalized primitive has complete
hull \((X-1)(X-1+b)\) and split hull \(Q(1-X)\).
At the same specialization the first two maximal minors of
its pencil are cubic with resultant 460 modulo 1009.
Their resultant is consequently nonzero in
\(\mathbb Q[a]/(P)\). This contradicts the existence
of any opposite primitive for the uniquely determined
\(b\), under every embedding of the field.

Thus the entire central-clock-\(1/2\) case in the
remaining four-split chart is excluded, including
nonreflected complete pairs and asymmetric split hulls.
The exact calculations are reproduced by
`python ai-generated/tools/check-dirk14-fixed-label-primitives.py --asymmetric-center`
with SymPy and python-flint. The modular values prove
nonvanishing in a specified characteristic-zero number
field, rather than relying on an invalid direct lift
from finite-field infeasibility. Other central values,
including a numerical endpoint at the center with
asymmetric splits, remain open.

### In a symmetric Jacobi hull, the abscissa \(1/2\) must be split

More generally, let \(\tau=1/2\), and suppose \(1/2\)
is one of the three nonsplit proper labels. If the other
two are reflected about \(1/2\), the split hull is
reflection invariant and has already been ruled out.
Otherwise, denote the nonsplit proper labels by
\(1/2,a,b\), with \(b\ne1-a\). The same quartic
\(D\) and split hull \(Q\) of the preceding case apply.

Up to reflection and exchanging the names of \(a,b\),
the following are the possible pairs of complete hulls
in their respective oriented coordinates:
\[
\begin{array}{c|cc}
\text{central clock} &p(X)&q(1-X)\\ \hline
1/2&(X-1)(X-a)&(X-1)(X-1+b)\\
b&(X-1)(X-a)&(X-1)(X-1/2)\\
0&(X-1)(X-a)&(X-1/2)(X-1+b)\\
0&(X-1)(X-1/2)&(X-1+a)(X-1+b).
\end{array}
\]
The first two rows have both endpoints on incorrect
complete sides. The last two have one at the center;
reflect to make that endpoint zero. This exhausts the
assignments of the three nonsplit proper labels.

The first three rows have the same forward pencil.
Consequently the preceding degree-180 restriction and
the uniquely determined \(b\) in \(\mathbb Q[a]/(P)\)
apply to all three. At the previously verified
specialization \((a,b)=(891,901)\) modulo 1009,
the first two opposite maximal minors have respective
nonzero cubic resultants 460, 541 and 50 in the three
rows. Thus every one of those opposite primitive equations
is impossible in the characteristic-zero number field.

In the fourth row use the same six forward pairwise
resultants and their norms modulo the quartic \(D\),
now with \(p=(X-1)(X-1/2)\). Removing the same
forbidden factors gives one irreducible degree-48
polynomial in \(a\). At \(a=20\) modulo 1013 this
factor vanishes, the forbidden factors are nonzero,
and the quartic retains its degree. The six resultant
remainders at \(b=352\) vanish and the positive-power
three-column rank test is again nonzero. Thus \(b\)
is uniquely determined in this degree-48 number field
and specializes to 352. At this specialization the
first two maximal minors of the opposite pencil have
degree three and resultant 205 modulo 1013, excluding
the fourth row by the same nonvanishing argument.

The shared optional exact checker uses the same
forward norm calculation, denominator guards and
residue-field rank test for both factors. This proves
that every remaining tableau in this chart with
\(\tau=1/2\) must have \(1/2\) among its four split
labels; it does not exclude the symmetric hull when
the midpoint is split.

### The nonsplit triple cannot contain a reflected pair in a symmetric hull

The remaining symmetric hulls have the midpoint split. If two
nonsplit proper labels are reflected about \(1/2\), their
triple has the form \(a,1-a,b\), where \(b\) is a
root of the same quartic \(D\) as above. Only the split
hull changes:
\[
                    Q=\frac{(X-1/2)D}{X-b}.
\]
Of the two complete pairs, at least one contains an
incorrect endpoint. Reflect to make that endpoint one.
Up to exchanging \(a,1-a\), the possible layouts now are
\[
\begin{array}{c|cc}
\text{central clock}&p(X)&q(1-X)\\ \hline
b &(X-1)(X-a)&(X-1)(X-a)\\
1-a &(X-1)(X-a)&(X-1)(X-1+b)\\
0 &(X-1)(X-a)&(X-a)(X-1+b)\\
0 &(X-1)(X-b)&(X-a)(X-1+a).
\end{array}
\]
In the second row, reflection is used if necessary to put
the nonsplit member of the reflected pair on the left.
For the endpoint center case, both proper complete
labels on the right are the two other nonsplit labels.

The preceding forward-norm and residue-field argument
can be applied with this new split hull. In the
first three rows the saturation leaves one irreducible
degree-180 factor in \(a\); its root modulo 1009
at \(a=25\) gives \(b=497\) by the same three-column
nonzero-minor test. The first two opposite maximal
minors are cubic, with resultants respectively
761, 408 and 929 modulo 1009. This rules out all
three layouts under every embedding of the number
field.

The last row has forward hull \((X-1)(X-b)\).
The only additional possible denominator/content zeros
are \(b=0,1\), which are forbidden by distinctness.
The saturated forward norm factor is irreducible of
degree 168. At its root \(a=228\) modulo 1009,
the rank test uniquely determines \(b\) in the
number field with specialization 124. The first two
opposite cubic minors have resultant 959 modulo
1009. All four modular tests prove nonvanishing
of characteristic-zero quantities as before, with
no direct inference of real infeasibility from finite
field infeasibility.

This excludes the entire nonsplit triple containing a
reflected pair. The remaining symmetric hull must
therefore split the midpoint and have exactly one
nonsplit label from each of the three reflected pairs.
The opposite members of those pairs are then the
other three split labels. The shared optional checker
verifies all the norm, guard, irreducibility and
residue-field tests above.

### The symmetric Jacobi hull is completely excluded

In the last symmetric layout, the three nonsplit proper clocks
\(a,b,c\) lie in distinct reflected pairs. The midpoint and
\(1-a,1-b,1-c\) are the four split clocks. By reflection
if necessary make endpoint \(1\) a complete left clock, and name its
other label \(a\). The forward complete hull is then
\(p=(X-1)(X-a)\). The remaining normalized opposite hull is
either \((X-1)(X-1+b)\) (with the other nonsplit clock
central), or \((X-1+b)(X-1+c)\) (with zero central).
The first choice also allows exchanging \(b,c\).

The same quartic \(D\) associated to \(a\) now satisfies
\[
 D=(X^2-X+b(1-b))(X^2-X+c(1-c)).
\]
Set \(d=b+c\), \(e=bc\), and let \(r\) denote the
coefficient of \(X^2\) in \(D\) minus one. Then
\[
 e=(r-d+d^2)/2,\qquad
 e(1-d+e)=D(0),\qquad
 Q=(X-1/2)(X-1+a)\bigl(X^2-(2-d)X+1-d+e\bigr).
\]
Thus the forward primitive still depends on only two
parameters \(a,d\), with a quartic relation in \(d\);
there is no need for a further elimination variable.
In particular no clock-distinctness restriction
on the numerical sum \(d\) is imposed.

Apply the shared exact forward norm calculation using this
quartic instead of the earlier \(D(b)\). After saturation
by the forbidden factors in \(a\) only, it leaves
one irreducible degree-168 polynomial \(P(a)\).
At its root \(a=728\) modulo 1019, the quartic in
\(d\) retains degree four, the forbidden factors
are nonzero, and the residue-field rank test determines
\(d\) in the number field \(\mathbb Q[a]/(P)\),
with specialization 945. The product \(e\) is
then also determined and specializes to 314. The
quadratic for the two other nonsplit labels specializes to
\[
             Z^2-945 Z+314=(Z-976)(Z-988)
                       \quad\text{in }\mathbb F_{1019}.
\]
Both modular roots are distinct and neither is an endpoint.

If zero is central, the opposite complete hull is determined
by \(d,e\). The first two maximal minors of its
pencil have cubic resultant 16 modulo 1019, so that
resultant is nonzero in the number field.

If a proper clock is central, the other nonsplit proper
label \(Z\) may be either root of \(Z^2-dZ+e\).
The same opposite resultant, with normalized complete
hull \((X-1)(X-1+Z)\), is a rational function of
\(Z\) over the number field. Its only possible
variable denominators are from inversion of
\(M'\) modulo \(M=X(X-1)(X-1+Z)\) and thus have
zeros at endpoint collisions. Those denominators are
nonzero at both modular roots. The two cubic resultants
specialize to 972 and 895 respectively, both nonzero.
The norm of the resultant over the monic quadratic
is therefore nonzero modulo 1019, hence nonzero
in the number field. Neither root in characteristic
zero can give a vanishing opposite resultant.

Both alternatives are impossible. This closes the last
symmetric layout and proves that the entire remaining
four-split chart requires \(\tau\ne1/2\).
The shared optional checker verifies the degree-168
factor, rank, quadratic factorization, and all three
opposite resultant values exactly. This is a scoped
exclusion of all reflection-invariant nine-abscissa hulls
in the four-split misplaced-endpoint case, not an
unrestricted DIRK stage-count improvement.

### Reconstructing the hull from the forward primitive, without split labels

An alternative to eliminating over all choices of the four
split labels is to use the primitive itself as the parameter.
This reduction applies throughout the remaining
misplaced-endpoint chart, without symmetry assumptions.
Reflect if necessary so that endpoint \(1\) is complete
left, with the other complete label \(a\ne0,1\).
Write \(p=(X-1)(X-a)\).

In the forward primitive identity
\(F-\ell F'=\lambda pQ+\alpha\Pi\), the last term
is a nonzero scalar multiple of \(D_6\), because
\(p(0)Q(0)\ne0\) and \(F(0)=F'(0)=0\).
Normalize by that scalar, retaining the name \(F\)
for the normalized primitive:
\[
 F-\ell F'=\lambda pQ+D_6,\qquad
 F'=XpB,\qquad F(0)=0,
 \qquad \deg B\le2.
\]
In particular \(F(a)=D_6(a)\) and \(F(1)=D_6(1)\).
These two conditions on the three coefficients of \(B\)
are independent: the determinant of the columns for
its constant and linear coefficients is
\[
 \det\begin{pmatrix}
 \int_0^a Xp\,dX&\int_0^a X^2p\,dX\\
 \int_0^1 Xp\,dX&\int_0^1 X^2p\,dX
 \end{pmatrix}=\frac{a^3(a-1)^3}{120}\ne0 .
\]
Thus, at fixed \(a\), the whole normalized primitive is
determined by the quadratic coefficient \(z\) of \(B\).

Define
\[
 H=XB,\qquad U=(F-D_6)/p,\qquad
 P_a=\frac{D_5-D_5(a)D_6/D_6(a)}{X-a}.
\]
The first two polynomials are well defined, and the last
is polynomial of degree at most five. The Jacobi hull
equation at \(a\) gives
\[
       \frac{T}{X-a}=D_6-\kappa P_a
          =(U-\ell H)R,
\]
where \(R\) is a quadratic incorporating the nonzero
normalization \(\lambda\), and its two roots are the
other nonsplit proper labels. In particular
\(U-\ell H=\lambda Q\).
At all split labels \(H\ne0\), by the nonzero cubic
pair product. Hence \(\gcd(U,H)=1\).
This gives the linear congruence
\[
             R\equiv U^{-1}(D_6-\kappa P_a)\pmod H.
\]

If \(z\ne0\), then \(H\) has degree three, so
the quadratic \(R=R_0+\kappa R_1\) is uniquely
determined by this congruence. Its coefficients are
affine in \(\kappa\). Define also the cubic
\[
              W=(UR-D_6+\kappa P_a)/H .
\]
It is polynomial by the congruence, with coefficients affine
in \(\kappa\). Equivalently, the map
\[
 (R,W)\longmapsto UR-HW,qquad
                R\in\mathcal P_2,\ W\in\mathcal P_3
\]
is an isomorphism onto \(\mathcal P_6\). Its kernel is zero
because \(\gcd(U,H)=1\) and \(\deg R<\deg H\); both spaces
have dimension seven. Thus both polynomials are reconstructed
by the same seven-dimensional linear solve.

The hull identity holds precisely when \(W/R\) is affine,
with \(R\) of degree two. This is exactly the rank test
already used for fixed-label primitives: form the four
maximal minors of \([R,XR,W]\) in the coefficient space
of cubics. They are polynomials of degree at most three
in \(\kappa\). At least one is nonzero unless the leading
quadratic coefficient of \(R\) is identically zero (in
which case there are no permitted candidates). Otherwise
vanishing of all four as polynomials implies \(W/R\)
is affine over \(\mathbb R(\kappa)\), and the quadratic
\(R\) divides \(D_6-\kappa P_a\) over that field.
The latter degree-six polynomial is irreducible:
\(D_6,P_a\) are coprime by the coprimality of consecutive
Jacobi polynomials and \(D_6(a)\ne0\). Their linear
combination is primitive and irreducible as a polynomial
linear in \(\kappa\) over \(\mathbb R[X]\); its leading
coefficient in \(X\) is one, so irreducibility is preserved
on passing to \(\mathbb R(\kappa)[X]\).

The bound of three can be sharpened to **two**.
If \(R_0,R_1\) share a root \(r\), every candidate must
satisfy \(D_6(r)-\kappa P_a(r)=0\), which permits at
most one \(\kappa\) since \(D_6,P_a\) are coprime.
Otherwise the four polynomials
\[
                R_0,\ XR_0,\ R_1,\ XR_1
\]
are a basis of \(\mathcal P_3\): a relation would
be an affine-polynomial syzygy between coprime \(R_0,R_1\),
one of which has degree two. Decompose \(W_0+\kappa W_1\)
in this basis, with its four affine coefficients
\(s_0,s_1,s_2,s_3\) in \(\kappa\).
The affine quotient condition is then exactly
\[
                    s_2=\kappa s_0,\qquad
                    s_3=\kappa s_1 .
\]
These are two quadratic equations in \(\kappa\).
At least one is nonzero by the same irreducibility
argument. Thus at fixed \((a,z)\) with \(z\ne0\)
at most two values of \(\kappa\) can survive, improving
the earlier six-candidate pseudodivision test.
Any candidate at which \(R\) drops below degree two
is discarded. Each candidate gives \(\ell=W/R\), the
monic \(Q\) from \(U-\ell H\), and all the remaining
labels without any a priori split-label selection.
The additional opposite and central tests can then be applied.

### The forward primitive parameters lie on a proper algebraic curve

The four maximal minors have rational-function coefficients
in \(a,z\). The fixed-degree Sylvester resultant of the
first two cubics is not identically zero: at \(a=1/3,z=1\)
modulo 1009 (so \(a=673\)), the checker verifies
the endpoint normalization, coprimality of \(U,H\),
and two cubic minors with resultant 369. All denominators
are defined at this specialization. Thus any viable \((a,z)\)
with \(z\ne0\) lies on the zero set of a nonzero polynomial
in these two parameters, obtained by clearing denominators
in the resultant. Outside a finite exceptional set of \(a\),
there are only finitely many possible forward primitives
and hulls at each \(a\). The earlier degree-six
pseudoremainder check (resultant 778 at the same data)
is retained in the exact checker for comparison, but the
cubic rank test gives the simpler elimination.

### Lower-degree forward primitives: finite hulls or impossibility

If \(z=0\), the endpoint equations uniquely determine
the now affine \(B\) at each \(a\). Also \(\deg F\le5\).
It follows that the leading coefficient of
\(U-\ell H=(F-D_6)/p-\ell H\) is \(-1\), so that
the leading coefficient of the quadratic \(R\) in the
hull identity is also \(-1\).

When \(\deg H=2\), the linear congruence modulo \(H\)
therefore still determines \(R\) completely: choose the
degree-at-most-one remainder of
\(U^{-1}(D_6-\kappa P_a)\), and subtract \(H\) divided
by its leading coefficient. Again \(R\) is affine in
\(\kappa\). Dividing the monic sextic \(D_6-\kappa P_a\)
by this quadratic yields two remainder coefficients of
degree at most five in \(\kappa\). Indeed the first
division multiplier is constant, and the next four
steps increase degree by at most one each.
Their fixed-degree resultant is nonzero as a rational
function of \(a\): at \(a=1/3\) modulo 1009 the
two coefficients are quintic and their resultant is 87.
Consequently this lower-degree branch has only finitely
many possible \(a\), and at most five possible
\(\kappa\) at each allowed \(a\).

When \(\deg H=1\), equivalently \(B\) is constant,
the two anchor requirements imply
\[
 (2a-1)D_6(a)-a^3(2-a)D_6(1)=0 .
\]
After removing \(a-1\), the remaining polynomial \(E\)
has degree six and is irreducible over \(\mathbb Q\),
as verified by exact factorization. In \(\mathbb Q[a]/(E)\),
the quadratic \(R\) is again uniquely determined:
its leading coefficient is \(-1\), its constant term
is \((D_6-\kappa P_a)(0)/U(0)\), and its linear
coefficient is minus the coefficient of \(X^5\) in
\(D_6-\kappa P_a\) minus the coefficient of \(X^3\)
in \(U\). The latter equality follows by comparing
degree five in the hull identity: \(\ell H\) has degree
at most two.

The first two division multipliers of the sextic by
this quadratic are constant in \(\kappa\) by construction,
so the remainder coefficients have degree at most four
in \(\kappa\). At \(a=457\) modulo 1009, a root of
the reduction of \(E\), all anchor and inverse
denominators are nonzero. The two quartic remainder
coefficients have nonzero resultant 648. The fixed-degree
resultant is therefore nonzero in \(\mathbb Q[a]/(E)\),
hence under every embedding corresponding to a root of
\(E\). No \(\kappa\) can satisfy the necessary
divisibility. The constant-\(B\) branch is excluded.

Together, these results provide a forward primitive
algebraic curve, with the lower-degree affine-\(B\) branch
confined to finitely many hulls and the constant case
excluded. The remaining opposite, central and chronological
conditions still have to be applied to the surviving
higher-degree curve and finite lower-degree candidates.
All three modular nonvanishing results and the degree-six
factorization are reproduced by the shared fixed-label checker;
no unrestricted stage bound is claimed.

### Excluding all affine forward models

The finite affine-\(B\) branch (\(z=0\), \(\deg H=2\))
can now be closed without isolating large algebraic roots.
Use its uniquely determined quadratic
\[
 R=\operatorname{rem}\bigl(U^{-1}(D_6-\kappa P_a),H\bigr)
                -H/\operatorname{lc}(H).
\]
The two coefficients of the sextic remainder modulo \(R\)
must vanish. Clear denominators and form their resultant
in \(\kappa\). All denominator and content factors removed
by the checker are supported on the explicitly forbidden
zeros of
\[
 a(a-1)D_6(a)\operatorname{lc}(H)
                    \operatorname{Res}_X(U,H).
\]
Indeed the last two factors are nonzero in this branch
by \(\deg H=2\) and \(\gcd(U,H)=1\).
The exact checker verifies that the common denominators
and the cleared leading coefficient of \(R\) introduce
no other guards.

After removing these factors, the degree-860 resultant
has six irreducible factors over \(\mathbb Q\), identified
uniquely by degree and multiplicity:
\[
                    (35,1),(140,1),(145,1),(210,1),
                             (30,4),(35,6).
\]
For each factor \(P\), work in \(\mathbb Q[a]/(P)\).
The exact degrees of the two remainder coefficients
as polynomials in \(\kappa\) are \((5,5)\) for the
first four factors, \((4,4)\) for the degree-30 factor,
and \((3,3)\) for the last degree-35 factor. In
particular the latter two degree drops are identities
in the number field, not artifacts of specialization.

The following are exact finite-field nonvanishing
witnesses in those number fields:
\[
\begin{array}{c|r|r|l}
(\deg P,\text{mult.})&\text{prime}&a&\text{obstruction}\\ \hline
(35,1)&1009&197&61X+501\\
(140,1)&1009&873&468X+704\\
(145,1)&1019&828&1013X\\
(210,1)&1009&735&695,274,486\\
(30,4)&1009&592&729\\
(35,6)&1021&56&953
\end{array}
\]
At every witness the relevant factor vanishes and
all denominators are nonzero.

For the first four factors, the two quintic remainder
coefficients have a common linear factor at the indicated
specialization. The checker verifies a nonzero nine-row
minor of their ten Sylvester rows on the positive-power
columns. As in the earlier number-field argument, any
common root in characteristic zero is therefore uniquely
determined in \(\mathbb Q[a]/(P)\), by solving for its
nine positive powers. Its specialization is respectively
346, 458, 852 and 152.

Substitute this uniquely determined \(\kappa\) into the
sextic and recover \(Q_0=(D_6-\kappa P_a)/R\) by
division. The required affine multiplier must satisfy
\(U-Q_0=\ell H\). At the first three witnesses, the
remainders of \(U-Q_0\) modulo \(H\) are exactly
the first three displayed nonzero polynomials.
This rules out each entire number-field factor,
not just the displayed specialization.

For the degree-210 factor the last two nonsplit proper
labels, the roots of \(R\), specialize to 506 and 750,
distinct nonendpoint numbers. The three possible
opposite complete hulls in their reflected coordinate
are the hulls of \(1,1-b\), of \(1,1-c\), or of
\(1-b,1-c\), where \(b,c\) are the two roots of \(R\).
The first two opposite pencil minors are cubic with
resultants respectively 695, 274 and 486 at this
specialization. The first two numbers give a nonzero
norm over the monic quadratic of nonsplit labels, and
the third gives the nonzero resultant for the
endpoint-center placement. Thus no choice of the
opposite primitive is possible in the number field
or its quadratic extension.

For the final two factors, the fixed-degree resultants
of the lower-degree remainder coefficients themselves
are respectively 729 and 953 at the displayed primes.
Their degrees are preserved there, so both resultants
are nonzero in the characteristic-zero number fields.
Neither factor can yield \(\kappa\).

This exhausts the affine nonconstant \(B\) branch.
Together with the preceding exclusion of constant \(B\),
every remaining four-split tableau has \(\deg B=2\)
in the normalized wrong-endpoint orientation.
The computations are reproduced by the same optional
FLINT-enabled fixed-label checker and preserve all
denominator and degree-drop cases; they do not change
the unrestricted stage bound.

### Exact quadratic reconstruction curves

For \(z\ne0\), compute the common-scaled polynomials \(R,W\)
using the linear congruence above. The common denominator for
\(B,U\), and that for \(D_6,P_a\), have factors supported only at
\(a=0,1\) or \(D_6(a)=0\).
Evaluation at zero determines the constant coefficient of \(R\)
since \(U(0)\ne0\); after subtraction and division by \(X\),
a two-dimensional solve modulo \(B\) gives the other coefficients.
Its determinant is nonzero by \(\gcd(U,H)=1\) and \(z\ne0\).
The leading-coefficient factors in its pseudoremainders are powers
of the nonzero leading coefficient of \(B\).

If \(R_0,R_1\) are coprime, Cramer's rule in the four-column basis
\(R_0,XR_0,R_1,XR_1\) gives the two quadratics
\(s_2-\kappa s_0=s_3-\kappa s_1=0\) after clearing denominators.
Saturating their resultant by all the nonzero reconstruction guards
and the basis determinant gives a single irreducible polynomial
\(P(a,z)\) of bidegree \((210,30)\).
If the basis determinant is zero, saturate that determinant itself
by the reconstruction guards alone; its sole remaining factor is
an irreducible polynomial \(P_c(a,z)\) of bidegree \((65,10)\).
All factorization here is over \(\mathbb Q\), using the optional
FLINT checker. A modular rank witness on each curve gave a first
finiteness argument in the historical revisions; the following
smaller opposite endpoint equation now eliminates the curves.

### The opposite endpoint identity excludes the remaining quadratic branch

The previous reconstruction curves can be intersected with a much
smaller obstruction than the complete opposite primitive pencil.
In the present normalization both endpoints are incorrectly placed,
so the opposite cubic vanishes at \(1\). The split-product condition,
after rescaling that cubic by a nonzero scalar, says that a polynomial
\(H^\ast\) of degree at most three must satisfy
\[
 H^\ast(1)=0,\qquad D_6-HH^\ast=(U-\ell H)K_0,
 \qquad \deg K_0\le2 .
\]
Here \(U-\ell H=\lambda Q\), and the degree bound on \(K_0\) follows
from \(\deg D_6=6\) and \(\deg Q=4\).
Reduction modulo \(H\) forces \(K_0=R_0\), since
\(\gcd(U,H)=1\) and \(R_0\) is the unique quadratic
representative of \(U^{-1}D_6\).
Consequently the opposite cubic is already determined by the
forward primitive:
\[
                    H^\ast=\ell R_0-W_0.
\]
In particular \(\ell(1)R_0(1)=W_0(1)\). The forward equation
\(W_0+\kappa W_1=\ell(R_0+\kappa R_1)\) and \(\kappa\ne0\)
then give \(\ell(1)R_1(1)=W_1(1)\). Hence
\[
        R_0(1)W_1(1)-R_1(1)W_0(1)=0.                 \tag{*}
\]
No division by any endpoint read has been used. The equation
\(\ell(1)R_0(1)=W_0(1)\) itself is stronger than (*) when
\(R_0+\kappa R_1\) vanishes at 1.

Clear the common denominators in the reconstruction and remove
only factors supported on its previously specified nonzero guards.
The shared exact checker obtains from (*) a single polynomial
\(E(a,z)\) of bidegree \((30,5)\).
In the coprime branch the two Cramer quadratics give
the irreducible curve \(P(a,z)=0\) of bidegree \((210,30)\);
in the common-root branch the basis determinant gives
\(P_c(a,z)=0\) of bidegree \((65,10)\).
The two exact univariate resultants in \(z\) now have only
five potentially viable irreducible factors:
\[
\begin{array}{c|c|c}
\text{resultant}&\text{total degree in }a&
 \text{non-forbidden factor degrees}\\ \hline
\operatorname{Res}_z(E,P_c)&584&60,120,160\\
\operatorname{Res}_z(E,P)&1830&240,960 .
\end{array}
\]
All five occur with multiplicity one; every other factor divides
\(a(a-1)D_6(a)\), whose vanishing is forbidden.
In particular no exceptional degree-drop locus has been discarded:
the fixed-degree resultant must vanish for every finite common
root, even if a specialized polynomial drops in degree.

For each of these irreducible univariate factors \(T\), work in
the number field \(\mathbb Q[a]/(T)\). The following exact modular
witnesses show that \(E\) and the corresponding curve have their
full degrees in \(z\) and a greatest common divisor of degree one.
As in the earlier number-field arguments, the Sylvester row rank
therefore forces a unique \(z\) in the number field, with the
displayed specialization. This identifies the root at every
embedding, not just at the modular point.
\[
\begin{array}{r|r|r|r|l}
 \deg T&\text{prime}&a&z&\text{further obstruction}\\ \hline
60&1009&815&206&d=0\\
120&1031&529&26&430X+601\\
160&1009&673&885&869X+236\\
240&1009&1003&632&816\\
960&1013&623&801&532,\ 885,\ 690
\end{array}
\]
Here \(d\) in the first row denotes the determinant of the
two-dimensional reconstruction solve, not the actual cubic
defect vector.

For the degree-60 factor, its unique \(z\) is forbidden.
Let \(d_0\) be that determinant after removing factors supported
on the other reconstruction guards. It has bidegree \((30,6)\).
The exact resultant \(\operatorname{Res}_z(E,d_0)\) is divisible
by the degree-60 factor. Thus \(E\) has a common root with each
of \(P_c,d_0\) over the number field. At the displayed modular
point the three degrees are \(5,10,6\), and
\(\gcd(E,P_cd_0)\) has degree one. Its Sylvester rank implies that
the two characteristic-zero common roots must coincide.
Therefore \(d_0=0\) at the only feasible \(z\), contrary to the
nonzero reconstruction determinant. This is an exact equality
in the number field, not an inference of equality from modular zeros.

For the degree-120 and degree-160 factors, the reconstruction
guards are nonzero at the witnesses. Both quadratics \(R_0,R_1\)
retain degree two and have a unique common linear root
specializing to \(1,117\), respectively. Thus their common root
in the number field is uniquely determined. At it,
\(W_0+\kappa W_1=0\), and \(W_1\ne0\) at both witnesses.
This determines \(\kappa\), specializing respectively to
135 and 99. The resulting \(R\) is quadratic at each witness,
but the remainders of \(W\) modulo \(R\), in the checker’s
common scaling, are the two nonzero polynomials in the table.
Neither number-field factor admits an affine quotient.

For the degree-240 and degree-960 factors, the coprime
reconstruction guards are nonzero, and the two Cramer quadratics
in \(\kappa\) retain degree two with a common linear factor.
They determine \(\kappa\) uniquely, specializing to 590 and 502.
In the degree-240 case the reconstructed \(R\) has degree two,
and the endpoint equation \(R_0(1)\ell(1)-W_0(1)=0\) fails:
its left side is 816 modulo 1009 in the common scaling.
It is not necessary to infer an exact clock collision from the
modular collision at 1.

For the degree-960 factor the nonsplit-label quadratic has
distinct roots \(846,38\) modulo 1013. As before, if zero is
central, the reflected opposite complete hull is
\((X-1+846)(X-1+38)\) at this specialization.
If a proper label is central, it is one of
\((X-1)(X-1+846)\) and \((X-1)(X-1+38)\).
The first two opposite coefficient minors retain degree three,
and their resultants in the latter two and the former case
are \(532,885,690\), respectively. The product of the first
two is the nonzero norm over the quadratic of nonsplit labels.
Together with the third nonzero resultant it excludes all
possible reflected opposite complete hulls in characteristic
zero. The checker verifies the degrees and denominators at
each specialization.

This excludes all five factors and completes the exclusion of
the remaining quadratic branch. The argument did not assume
nonsymmetry. Combined with the affine, constant and correctly
placed endpoint exclusions, the common-center
four-split configuration is impossible in the stated nine-clock
square-leak, eight-zero-diagonal, rank-zero interior Schur chart.
No general width-twenty DIRK14 exclusion follows: other split
counts, other Schur ranks and other clock configurations are
separate. This is a written exact-arithmetic result, reproduced
by the shared checker, not a new Lean certificate.

### Two splits with both endpoints complete are impossible

In the common-center chart, suppose exactly two labels are split.
As above, the three complete pairs on each side force the fifths
to be pure scalar models: \(u=G(C)\mathbf 1\) and
\(w=H(C)\mathbf 1\), with \(G,H\) nonzero quintics.
Suppose zero is a complete left label and one a complete right label.
Let \(p,q\) be the monic cubic hulls of the three complete left
and right labels, respectively.

The forward sixth \(Au\) vanishes on both active rows at each complete
left label. Its reduced active scalar part is \(F-\alpha\Pi\),
where \(F=JG\). At zero, this gives \(\alpha=0\), since
\(F(0)=0\) and \(\Pi(0)\ne0\).
Consequently \(F\) vanishes at all three complete left labels.
Its derivative \(G\) vanishes there too, so \(p^2\mid F\).
As \(F\) is a nonzero sextic, \(F=kp^2\) for a nonzero constant \(k\).
Reflection similarly gives \(K=J^\ast H=lq^2\), with \(l\ne0\).

But the disjoint supports of \(Au,Nw\) give the already
established grade-twelve scalar pairing
\[
              0=\int_0^1 F K=kl\int_0^1 p^2q^2 .
\]
The integral of the squared nonzero polynomial \(pq\) is strictly
positive, a contradiction.

Thus in the two-split case at least one endpoint must itself be
split. This argument uses no algebraic elimination, and works
over any ordered field by positivity of the rational moment Gram.
It excludes only the stated endpoint placement, not the remaining
two-split layouts or the unrestricted DIRK14 bound.

### A single complete endpoint is also impossible with two splits

By reflection, suppose zero is a complete left label and one is
split. Let \(s\) be the other split label, distinct from 0 and 1.
As before \(F=kp^2\), where \(p\) is the monic cubic of the complete
left labels and \(k\ne0\). Its derivative vanishes at both split
labels, hence \(p'=3(X-1)(X-s)\). Since \(p(0)=0\),
\[
           p=X^3-\tfrac32(1+s)X^2+3sX.
\]
The three proper labels on this side therefore have monic hull
\(M=(X-s)p/X\), which must divide the Jacobi septic
\(T=(X-\tau)D_6-\kappa D_5\).

Reduce \(D_6,D_5,XD_6\) modulo \(M\). The three columns of their
coefficient matrix (in the quadratic coefficient space) must be
dependent, since the third is \(\tau\) times the first plus
\(\kappa\) times the second. Its exact determinant has, up to a
nonzero rational scalar, one irreducible degree-ten factor
\(P(s)\). The shared checker computes this determinant directly.
In the number field \(\mathbb Q[s]/(P)\) the first two rows of
the first two columns have nonzero determinant, as seen at
\(s=512\) modulo 1279. Thus \(\tau,\kappa\) are uniquely
determined in that field and specialize respectively to 1264,938.

The remaining four proper labels have monic quartic hull
\(V=T/M\). One label \(\xi\) is central and the other three
give the complete right hull \(q=V/(X-\xi)\). The pure opposite
fifth is, up to a nonzero scalar, \(H=q(X)(X-1)(X-s)\).
At each complete right label both active reads of \(Nw\)
vanish, so \(K-\beta\Pi\) vanishes there, where \(K=J^\ast H\).
Equivalently the two quadratic remainders \(K\bmod q\) and
\(D_6\bmod q\) must be proportional.

At the same modular point the quartic \(V\) has four distinct
roots \(1255,1219,372,337\). For these four choices of \(\xi\),
the constant-and-linear coefficient minor of those two
remainders is respectively \(143,805,202,873\).
All four are nonzero. Their product is the specialization of the
norm over the monic quartic \(V\), so the norm is nonzero in the
number field. No choice of central label can satisfy the necessary
opposite primitive equation in characteristic zero.

Thus if exactly two labels are split, both endpoints must be split.
The result is a written exact proof in the common-center chart;
it does not exclude the both-split endpoint layout.

### Both split endpoints are impossible in the two-split case

It remains to treat the placement in which the two split labels
are exactly 0 and 1. The three complete left labels now have
monic cubic hull \(p=X^3+aX^2+bX+c\); the complete right hull is
another monic cubic \(q\). All their labels and the central label
\(\xi\) are proper, so the Jacobi septic is
\(T=(X-\xi)pq\).

The pure forward fifth is, after a nonzero scaling,
\(G=X(X-1)p\), and \(F=JG\). At the three complete left
labels the two active reads of \(Au\) vanish, so
\(F-\alpha\Pi\) vanishes there. Thus the quadratic
remainders \(F\bmod p,D_6\bmod p\) are proportional.
Further, \(p\mid T=(X-\tau)D_6-\kappa D_5\), so the
three quadratic remainders of \(D_6,D_5,XD_6\) modulo \(p\)
are linearly dependent. These give four polynomial equations
in \(a,b,c\): the three \(2\times2\) minors of the first
pair of coefficient columns and the determinant of the
second triple. Each polynomial has total degree at most five.

The finite-dimensional quotient by these four equations permits
a small exact number-field reduction without eliminating every
root of \(T\) separately. The shared checker computes its
characteristic-zero Gröbner basis in graded reverse lexicographic
order. There are 75 standard monomials. In this basis the matrix
of multiplication by \(c\) has characteristic polynomial with
four irreducible factors, of degrees and multiplicities
\[
                     (3,1),\ (8,2),\ (12,2),\ (32,1).
\]
The powers \(1,c,\ldots,c^{74}\) are another basis: the
checker solves the nonsingular change-of-basis system exactly
over \(\mathbb Q\). In particular \(a,b\) are polynomials
in \(c\) in this quotient. Thus every candidate occurs over
one of these four number fields; multiplicities cause no
additional candidate, since an evaluation in a field takes
\(c\) to a root of its characteristic polynomial.

For the degree-eight and degree-twelve factors, substitute the
computed coordinate polynomials for \(a,b\) and reduce their
coefficients modulo the corresponding irreducible factor.
The exact remainder of \(D_6\) modulo the resulting monic \(p\)
is zero. This is forbidden, since none of the proper labels
may be a root of \(D_6\).

For the degree-three and degree-thirty-two factors work in the
corresponding number field. The first two rows of the coefficient
matrix of \(D_6\bmod p,D_5\bmod p\) have nonzero determinant
at the residue fields described below. Thus the necessary
equation \(p\mid (X-\tau)D_6-\kappa D_5\) uniquely determines
\(\tau,\kappa\), and the remaining quartic
\(V=T/p=(X-\xi)q\) is determined.

For the opposite primitive, take the monic
\(H=X(X-1)q\) and \(K=J^\ast H\); exactly as in the
single-complete-endpoint case the two quadratic remainders
\(K\bmod q,D_6\bmod q\) must be proportional.
Use synthetic division to express \(q=V/(X-\xi)\) in the
quartic algebra of the possible central label, namely the
polynomial algebra in \(\xi\) modulo \(V(\xi)\).
The constant-and-linear coefficient minor of the two remainders
is an element of this quartic algebra.

For both remaining characteristic-zero factors, reduce at
prime 1009. The degree-three factor has the linear residue
factor \(c+872\); the degree-thirty-two factor has a unique
irreducible residue factor of degree 31. In each residue field
the first two rows used to solve for \(\tau,\kappa\) are
nonsingular, all denominators of the coordinate polynomials
are defined, and \(V\) remains monic quartic.
The exact checker computes the above minor in the quartic
algebra and finds that its greatest common divisor with \(V\)
is 1 in both residue fields. Thus its norm is nonzero, and
the characteristic-zero norm in each number field is nonzero.
No root of \(V\) at any embedding can yield a vanishing
opposite minor. This excludes both irreducible factors.

Together with the preceding endpoint placements, this rules out
the entire two-split common-center configuration in the stated
nine-clock cubic-square-leak, eight-zero-diagonal, rank-zero
Schur chart. The previous four-split exclusion therefore leaves
only six or eight splits in the common-center chart.
This is an exact computational exclusion of these cases, not
a Lean verification or an unrestricted DIRK14 stage bound.

### A sixth at the next stage must separate the two central sites

In the common-center chart, let \(z\) be the actual forward sixth
starting at \(r_4=11\), furnished by the matched pivot flag.
Write its reduced active reads as \(R+dS\), with
\(\deg R\le6,\deg S\le3\). The forward fifth \(u=G+dp\)
starts at 10, and both vanish on the first eight active rows.
In particular
\[
 z_{10}=0,\qquad u_{10}\ne0,\qquad z_{11}\ne0.
\]
The two central rows have the same clock \(\xi\).

If the polynomial \(GS-pR\) is identically zero, then at
\(\xi\) the actual equation \(R(\xi)+d_{10}S(\xi)=0\)
gives
\[
 (G(\xi)+d_{10}p(\xi))S(\xi)=0.
\]
Hence \(S(\xi)=R(\xi)=0\) and consequently \(z_{11}=0\),
a contradiction. This is the two-site separation test.
It does not use the value of the actual primitive \(Au\),
the central tap, or an endpoint calibration.

### Eight splits force proportional fifth coefficients

Suppose all eight noncentral labels are split. The fifth
coefficients \(p,q\) are nonzero. At least one of the two
literal endpoint clocks belongs to the split labels (both do
if \(\xi\ne0,1\)). If zero is split, the left zero read and
\(G(0)=0\) force \(p(0)=0\); if one is split, the right
zero read and \(H(1)=0\) force \(q(1)=0\).

We claim that \(p,q\) must be proportional.

First suppose they are coprime. The polynomial identity
\(Gq+Hp+\Sigma pq=0\) gives \(p\mid G,q\mid H\).
Put \(h=-G/p,h^\ast=-H/q\), so \(h+h^\ast=\Sigma\).
At least one coefficient is nonconstant by the endpoint
observation, and therefore both \(h,h^\ast\) have degree
at most four.

At every split label at least one of \(p,q\) is nonzero.
That side's zero fifth read identifies its corresponding
cubic value with \(h\) or \(h^\ast\). The pair sum
identifies the other; in particular the left cubic is \(h\)
at all eight labels. Thus \(R+hS\) has eight distinct roots,
yet degree at most seven. It vanishes identically, which
gives \(GS-pR=0\) and contradicts the separation test.

Now suppose \(p,q\) are not proportional but have a common
factor. Their degrees are at most two, so their monic gcd
\(g\) is linear and at least one is quadratic. Write
\[
 p=gp_1,\quad q=gq_1,\quad G=-p_1 f,\quad H=-q_1 f^\ast,
 \qquad f+f^\ast=\Sigma g.
\]
The last three equations follow from the previous identity
and coprimality of \(p_1,q_1\). At least one of the latter
is linear, so both \(f,f^\ast\) have degree at most four.

If the root of \(g\) is not a split label, the same
identification by at least one nonzero coefficient shows
that the left cubic equals \(f/g\) at all eight split
labels. The polynomial \(gR+fS\), of degree at most seven,
therefore vanishes identically. Multiplication by \(-p_1\)
gives \(GS-pR=0\), even if the common root is central.

If the root of \(g\) is a split label, both \(G,H\) vanish
there because both fifth coefficients vanish there, and
at least one of \(p_1,q_1\) is nonzero. Thus one of
\(f,f^\ast\) vanishes there, and their sum forces the
other to vanish too. Now \(h=f/g,h^\ast=f^\ast/g\)
are polynomials of degree at most three. At the other
seven split labels the same identification gives
\(R+hS=0\). Its degree is at most six, so it is identically
zero and again gives the separation contradiction.

These cases exhaust nonproportional coefficients.
In particular, when the central clock is proper, both
endpoint clocks are split, so proportionality forces
\(p,q\) to be nonzero multiples of \(X(X-1)\).
When the central clock is 0 or 1, proportional linear
coefficients or other proportional quadratic factors are
not yet ruled out. This reduction uses the actual next
sixth rather than the primitive divisibility argument.

### Six splits with coprime coefficients require two linears

Suppose exactly six noncentral labels are split, with
one complete left clock \(a\) and one complete right clock
\(b\). The same two fifths satisfy \(p(a)=G(a)=0\) and
\(q(b)=H(b)=0\), by unequal cubic values at the complete
pairs. Neither coefficient is zero: otherwise the common
identity forces both to vanish, which would give a pure
fifth with seven distinct zero labels in degree at most five.

If \(p,q\) are coprime and one is quadratic, the same
division gives \(G=-ph,H=-qh^\ast\), and
\(h+h^\ast=\Sigma\) now implies both degrees are at most
three. The six split clocks give six roots of \(R+hS\).
The complete left clock gives another root because the
two distinct actual zero reads of \(z\) there give
\(R(a)=S(a)=0\). The degree is at most six, so
\(R+hS=0\) identically, contradicting two-site separation.

The proportional case is impossible too. Normalize \(p=q\)
by rescaling the opposite fifth. Then \(p\) has distinct
roots \(a,b\), and the identity becomes
\(G+H+\Sigma p=0\). Since \(G(a)=H(b)=0\), it also
gives \(H(a)=G(b)=0\). Thus \(p\) divides both
\(G,H\), giving polynomial \(h,h^\ast\) of degree
at most three. Neither coefficient vanishes at any split
label, so the same six split roots and the complete left
root of \(R+hS\) yield the separation contradiction.

Consequently the six-split case requires either two
coprime linear coefficients or nonproportional coefficients
sharing a linear factor. These conclusions are written
degree arguments in the stated common-center chart, not
a Lean certificate or an unrestricted stage-count
improvement.

### The complete degree-eight determinant constraint

The same separation can be stated without dividing by any
fifth coefficient. Let \(M\) be the monic polynomial whose
roots are the first eight active clocks, with multiplicity
equal to their number of actual occurrences on those rows.
For every actual sixth \(R+dS\) vanishing on those eight
rows,
\[
                         GS-pR=\lambda M
\]
for some scalar \(\lambda\). Each distinct clock gives a
root by the two zero row equations for that fifth and
sixth. A complete pair gives a double root because all
four coefficient polynomials vanish at the clock. There
are eight roots counted with multiplicity, and the
determinant has degree at most eight. For the matched
sixth starting at 11, \(\lambda\ne0\) by the two-site
separation test.

In particular every common polynomial factor of \(G,p\)
divides this actual chronology hull, with multiplicity.
If a proposed fifth factor divides the determinant but has
a root outside the actual left cut, or has multiplicity
greater than the actual occurrences there, that proposed
fifth is impossible. The reflected statement holds for
\(H,q\) and the last eight active clocks. This constraint
does not depend on primitive identities or the placement
of the literal endpoint clocks.

For six splits this gives a further placement restriction on
the remaining common-linear-factor case. Write
\(p=gp_1,q=gq_1,G=-p_1f,H=-q_1f^\ast\) as above.
If the root of \(g\) is the complete right clock \(b\),
a simple root of \(q\) there would give \(q_1(b)\ne0\)
and hence \(f^\ast(b)=0\) from \(H(b)=0\). The sum
identity then gives \(f(b)=0\), forcing \(p(b)=G(b)=0\).
This is forbidden by the forward determinant constraint,
since \(b\) does not occur in the first eight rows.
Thus \(q\) must be proportional to \((X-b)^2\),
and \(p\) to \((X-a)(X-b)\).
Reflection gives the double-root condition on \(p\)
when the shared clock is the complete left clock \(a\).

Finally, in the coprime linear case \(p\) has its only
root at \(a\) and \(q\) at \(b\). Neither endpoint
can be split, since a split zero requires \(p(0)=0\)
and a split one requires \(q(1)=0\). Both endpoints
therefore belong to \(\{a,b,\xi\}\). These are further
necessary placements, not exclusions of the remaining
configurations.

### A basis for all columns vanishing on the left cut

The determinant constraint also gives the entire polynomial
module of pairs vanishing on the first eight active rows.
Write \(U=(G,p)\) for the fifth and \(Z=(R_z,S_z)\)
for the matched sixth starting at 11. Their determinant is
\(\lambda M\) with \(\lambda\ne0\).
The [saturated polynomial module lemma](POLYNOMIAL-READ-MODULE.md),
with shifts \(0,3\), column grades \(5,6\) and determinant degree
eight, gives the unique representation \(Y=aU+bZ\) for every
reduced pair vanishing on the eight actual rows. Grade at most
\(j\) is equivalent to \(\deg a\le j-5,\deg b\le j-6\).
Thus the space of reduced fifths has basis \(U\), and that of
reduced sixths has basis \(U,XU,Z\). No paired-root factorization
or primitive calibration is needed.

In the actual forward sixth space, impose also the literal
origin read zero. The reduced-pair representation is then
injective: a difference supported only on the literal rows
would have to be a multiple of the terminal axis, which is
not in \(E_6\) by the earlier endpoint argument.
Consequently the actual anchored sixths vanishing on the
eight-row cut have basis \(u,Cu,z\). The reflected basis
statement holds with its literal anchor at row 20.

### The middle tap is nonzero in every common-center configuration

Apply the basis to the genuine primitive \(Au\).
Triangularity and the zero diagonal at 10 show that it
vanishes through that row. Since \(u_{10}\ne0\) and
\(z_{10}=0\), evaluation at stage 10 forces the affine
coefficient of \(u\) to vanish at \(\xi\). Hence
\[
 Au=\alpha(C-\xi I)u+\gamma z
\]
for real scalars \(\alpha,\gamma\). Evaluating at 11,
where \(c_{11}=\xi\) and \(z_{11}\ne0\), gives
\[
             A_{11,10}u_{10}=\gamma z_{11}.
\]
Thus the middle tap vanishes exactly when \(\gamma=0\).

Suppose it vanishes. The primitive identity then has
scalar model
\[
                       JG=\alpha(X-\xi)G .
\]
Here \(G\ne0\): otherwise the actual nonzero cubic
values on at least four distinct left-cut clocks would
force the quadratic-or-lower coefficient \(p\) to vanish
identically too. Also \(G(0)=0\) by the anchor, and
\(\alpha\ne0\) by injectivity of the anchored primitive.
The least nonzero power of \(X\) on the left is one more
than that of \(G\). Equality therefore requires
\(\xi=0\) (and then coefficient comparison makes
\(G\) a monomial).

In the opposite orientation vanishing of the same tap
means vanishing of the reflected tap
\(N_{10,11}=(b_{11}/b_{10})A_{11,10}\).
The reflected basis and the primitive anchored at one
give precisely the opposite necessary condition
\(\xi=1\). This is impossible. Thus
\[
                         A_{11,10}\ne0
\]
in the entire adjacent common-center chart, including
either literal endpoint as the shared numerical clock.
In particular \(\gamma\ne0\), and the actual forward
sixth basis can equivalently be taken to be \(u,Cu,Au\);
the reflected one can likewise use \(Nw\).

This proves the earlier four-split central-tap condition
by a common interpolation argument, and extends it to
the remaining six- and eight-split cases without any
additional arithmetic. The unrestricted width-twenty
case remains open.

### A central endpoint forces a binomial scalar model

Suppose the adjacent common numerical clock is the literal
origin, \(\xi=0\). The reflected argument handles \(\xi=1\).
The cut basis above makes this case much more rigid than a
general common center.

Indeed, \(A^2u\) vanishes through stage 11 by the zero
diagonals, and is a genuine seventh. The polynomial module
basis \((U,W)\), with \(W\) the reduced pair of \(Au\),
gives its reduced pair as \(aU+bW\), where
\(\deg a\le2,\deg b\le1\). Evaluation at the two
central stages forces \(a(0)=b(0)=0\), since
\(u_{10}\ne0\), \((Au)_{10}=0\) and \((Au)_{11}\ne0\).
The difference of the full seventh vectors is supported
only at the literal endpoints; the forward anchor
removes the initial axis. The terminal axis has scalar
model a nonzero multiple of \(XD_6\), as established
above. Thus with \(F=JG\) there are constants
\(r_0,r_1,s,k\) such that
\[
 JF=X\big[(r_0+r_1X)G+sF+kD_6\big].
\]
Since \(G(0)=0\), \(F=JG\), and \(D_6(0)\ne0\),
comparison of the degree-one coefficient gives \(k=0\).
Comparison of the least nonzero power then gives \(r_0=0\).
We obtain
\[
                         JF=r_1X^2F'+sXF .
\]
For every nonzero monomial coefficient of \(F\) of
exponent \(j\), this identity requires
\[
                         \frac1{j+1}=r_1j+s .
\]
A quadratic equation in \(j\) has at most two roots
(the constant term of the rearranged equation precludes
an identity). Hence \(G\) is a monomial or a binomial.
Whenever it has a nonzero root \(a\), it is necessarily
a binomial, which after scaling has the form
\[
                G=X^m(X^d-a^d),\qquad
                m,d\ge1,\quad m+d\le5 .
\]
There are only ten pairs \((m,d)\). This conclusion uses
the true second primitive and the entire cut basis;
it does not approximate the clock values.

### Six splits: exclude a central endpoint for coprime linears

In the remaining coprime-linear six-split case, the
complete left clock \(a\) and complete right clock \(b\)
give \(p\propto X-a,q\propto X-b\).
Neither literal endpoint can be split. With \(\xi=0\)
one of \(a,b\) must therefore equal 1.
Since \(a\ne0\) and \(G(a)=0\), the preceding
binomial restriction applies.

Use monic \(D_5,D_6\) for the shifted Jacobi polynomials
and absorb their scaling in the various scalar coefficients.
Let \(Q\) be the six-split hull. The complete left pair
forces both reduced primitive polynomials to vanish at
\(a\), so its multiplier has form \(S=(X-a)\ell\)
with \(\deg\ell\le2\). The nonzero cut determinant
for \(u,Au\), after dividing by the common factor
\(X-a\) and absorbing the normalization of \(p\),
gives
\[
                  F-\alpha D_6-\ell G=\lambda(X-a)Q,
                  \qquad \lambda\ne0 .
\]
The seven-proper-clock hull \(T\) belongs to
\(\mathcal T=\operatorname{span}(XD_6,D_6,D_5)\)
by the scalar quadrature (the two literal endpoint clocks
supply the factor \(X(X-1)\)).

* When \(b=1\), we have \(T=(X-a)Q\).
  Necessarily \(F-\ell G\in\mathcal T\).
* When \(a=1\), we have \(T=(X-b)Q\) and
  \(\alpha=F(1)/D_6(1)\) from the complete left pair.
  Necessarily
  \[
   (X-b)\left(\frac{F-\alpha D_6}{X-1}
                     -\ell\frac{G}{X-1}\right)\in\mathcal T.
  \]

Both conditions become small linear systems in the three
coefficients of \(\ell\) after quotienting by
\(\mathcal T\). Use the five coefficient coordinates
of degrees 0 through 4, obtained by eliminating the
monic leading terms of \(XD_6,D_6,D_5\).
For each of the ten binomials, the augmented matrix
has five rows and four columns. Its maximal minors
must vanish at the unknown nonzero complete proper clock.
In the first placement their monic polynomial gcd in
\(a\) is \(a^{\max(2,d)}\); in the second placement
their gcd in \(b\) is 1. These are checked exactly
over the rationals in
`check_end_center_binomials` of the shared
`tools/check-dirk14-fixed-label-primitives.py`.
Neither permits the required proper clock.
Reflection excludes the center 1 too.

Thus six splits with coprime coefficients require a
proper central clock and the two complete clocks 0 and 1.
The remaining shared-linear-factor six-split cases
are not covered by this exclusion.

### Eight splits: both central endpoints are impossible

Suppose all eight noncentral clocks are split and
\(\xi=0\). By the earlier reduction the fifth
coefficients are proportional. The split clock 1 forces
a common root at 1 and \(G(1)=0\). The binomial
reduction therefore permits only the ten fixed polynomials
\[
                         G=X^m(X^d-1).
\]
Scale the fifth and, if necessary, the nonzero cubic
coordinate by a scalar to make the coefficient
monic. This changes only the scalar normalizations
of \(\Sigma,\Pi\), not their degree or root conditions.
Rescale the opposite fifth to write
\[
 p=q=(X-1)g,quad
 g=1\ \text{or}\ g=X-r,\quad r\ne0,
 \qquad f=G/(X-1).
\]
The cutoff at 10 requires \(p(0)\ne0\), so the
second root cannot be 0. The cut hull now equals
\((X-1)T\), where \(T\in\mathcal T\) is the
seven-proper-clock hull. Dividing the nonzero
primitive determinant by \(X-1\) gives (with
\(F=JG\))
\[
            gF-fS-\alpha gD_6=\lambda T,
            \qquad \deg S\le3,\quad\lambda\ne0 .
\]
In particular \(gF-fS\in\mathcal T\).
The same five quotient coordinates as above give a
five-by-four matrix for \(S\), of rank four for every
one of the ten fixed binomials.

If \(d=1\), then \(gF/f\) is a polynomial of
degree at most three, for either choice of \(g\).
Uniqueness of the projected solution forces
\(S=gF/f\). This would make \(T\) a multiple of
\(gD_6\), forbidden because no actual clock can be
a root of \(D_6\). The same argument covers \(d=2\)
when \(g=X+1\).

For every \(d>1\), the augmented determinant is
nonzero when \(g=1\); when \(g=X-r\) it is
affine nonconstant in \(r\). Its unique zero is
\(r=-1\) for \(d=2\), already excluded. The only
remaining binomial/root pairs are
\[
 (m,d,r)=
 (1,3,-1099/622),\quad
 (1,4,-856048/151879),\quad
 (2,3,-206/133).
\]
For each, solve the rank-four projected system for
the unique \(S\) and put \(B=gF-fS\).
The true hull is proportional to
\(T_\ast=B-\alpha gD_6\).

These three candidates have \(r\notin\{0,1\}\)
and \(f(r)\ne0\), so \(r\) is not a split clock
(at a split root of the common fifth coefficient,
both scalar fifths would vanish). At all seven
proper split clocks the actual two cubic values are
\(-f/g\) and \(-f^\ast/g\), where
\(f^\ast=H/(X-1)=-f-\Sigma g\).
The pair-product relation \(\Pi=\pi D_6\) thus gives
\[
             -f^2-f\Sigma g-\pi D_6g^2
                  =(vX+w)T_\ast
\]
for real scalars \(v,w\), since the left polynomial
has degree at most eight. This is a nine-coefficient
linear system for the four coefficients of \(\Sigma\),
\(\pi,v,w\), with parameter \(\alpha\).
For each of the three fixed triples the gcd of its
eight-by-eight augmented minors in \(\alpha\) is
exactly 1. The same shared checker reproduces the
rank tests, the three rational candidates and these
gcds over the rationals. Therefore none can satisfy
the pair-product identity.

This excludes the entire eight-split endpoint case,
including center 1 by reflection. The only surviving
eight-split common-center configuration has proper
\(\xi\) and proportional fifth coefficients
\(p,q\propto X(X-1)\). The six-split exclusions
above and this result use the same binomial lemma and
small polynomial quotients. All are scoped to the
nine-clock square-leak, eight-zero-diagonal, rank-zero
Schur chart; there is no unrestricted DIRK14 bound
improvement or new Lean certificate.

### Six splits: the remaining shared factor also excludes a central endpoint

It remains to close the shared-linear-factor cases with
\(\xi=0\). Write the complete left and right clocks as
\(a,b\). Both fifth coefficients must be quadratic:
if one were linear, its shared factor would be its
complete clock, which was already shown to require a
double root of that coefficient. After a common cubic
coordinate rescaling and rescaling the fifths, write
\[
 p=(X-a)g,\quad q=(X-b)g,\quad g=X-r .
\]
The condition \(u_{10}\ne0\) gives \(r\ne0\).
The scalar model is again the binomial
\(G=X^m(X^d-a^d)\) up to nonzero scale. The nonzero
primitive determinant with \(S=(X-a)\ell\),
\(\deg\ell\le2\), reduces to
\[
 g(F-\alpha D_6)-G\ell=\lambda(X-a)Q,qquad
 \lambda\ne0 ,
\]
where \(Q\) is the six-split hull and
\(\alpha=F(a)/D_6(a)\) by the complete left pair.

If 1 is split, \(q(1)=0\) forces \(r=1\);
then \(G(1)=0\) as well, since \(p(1)=0\).
The real binomial has two distinct nonzero roots 1
and \(a\), forcing \(a=-1\) and even \(d\).
The proper hull is \(T=(X+1)(X-b)Q/(X-1)\).
Divide the primitive equation by \(X-1\) and
multiply by \(X-b\); it gives the necessary condition
\[
 (X-b)\left(F-\alpha D_6-\ell G/(X-1)\right)
       \in\mathcal T .
\]
For the four even-\(d\) binomials the maximal-minor
gcds in \(b\) of the five-by-four projected systems
are all 1. Hence 1 cannot be split.

There are two remaining endpoint placements. If the
complete right clock is 1, \(T=(X-a)Q\) and the
necessary primitive condition is
\[
                          gF-G\ell\in\mathcal T .
\]
If the complete left clock is 1, \(T=(X-b)Q\),
\(G=X^m(X^d-1)\), and the necessary condition is
\[
 (X-b)\left(g\frac{F-\alpha D_6}{X-1}
                    -\ell\frac{G}{X-1}\right)\in\mathcal T .
\]
For either placement use the same five projected
coordinates. The three columns for \(\ell\) do
not depend on \(r\); the fourth column is affine in
\(r\). Thus the five maximal minors are affine
polynomials in \(r\).

For \(d=1\) one minor forces \(r=a\) in the
complete-right-1 placement and \(r=1\) in the
complete-left-1 placement. Respectively it is a
nonzero constant times \(a^2(r-a)\) or
\(b^{4-m}(b-1)(r-1)\). The three-column coefficient
matrix has rank three for all admissible clocks.
Its unique projected solution is
\(\ell=F/X^m\) in either placement (a polynomial
of degree two). Substituting it into the full
primitive identity forces \(T\) to have \(D_6\)
as a factor, again forbidden.

For \(d>1\) eliminate \(r\) by taking all two-by-two
minors of the constants and slopes of the five
affine maximal minors. Their gcd in the proper
complete clock, discarding powers of the forbidden
zero, gives the following census. In the complete
right-1 case only three factors survive:
\[
 (m,d)=(1,3):165a^3-1,\quad
 (1,4):165a^4-1,\quad (2,3):110a^3-1 .
\]
In the complete-left-1 case each of the six remaining
binomials gives one irreducible quintic in \(b\).
The shared checker constructs and factors these
polynomials exactly; no approximate roots are used.

For each remaining factor, work in its number field.
One nonzero slope fixes \(r\) rationally in the proper
complete clock, and the rank-three coefficient matrix
fixes \(\ell\) uniquely. The primitive identity then
gives a nonzero multiple of the six-split hull \(Q\).
The following residue certificates verify these ranks
and reconstruction denominators. In each row the
reconstructed \(Q(r)\ne0\) modulo the prime, hence
it is nonzero in the number field. Thus the shared
root is not a split clock at any embedding.

Set \(f=G/(X-a)\), \(f^\ast=H/(X-b)\). The common
polynomial identity gives \(f^\ast=-f-\Sigma g\).
At all six split clocks the actual cubic product
requires
\[
              -f^2-f\Sigma g-\pi D_6g^2
                   =(v_2X^2+v_1X+v_0)Q .
\]
This is a linear system with eight unknowns and nine
coefficients. In the following table, the last column
is the nonzero augmented determinant in a residue
field of the corresponding exact irreducible factor.
The proper clock column refers to \(a\) when 1 is
complete right and \(b\) when 1 is complete left.

| \((m,d)\) | Complete endpoint 1 | Prime | Proper clock | Shared clock | Determinant |
|---|---|---:|---:|---:|---:|
| (1,2) | left | 1009 | 868 | 322 | 566 |
| (1,3) | right | 1013 | 689 | 879 | 477 |
| (1,3) | left | 1009 | 232 | 74 | 283 |
| (1,4) | right | 1013 | 350 | 964 | 681 |
| (1,4) | left | 1013 | 973 | 151 | 600 |
| (2,2) | left | 1019 | 31 | 636 | 467 |
| (2,3) | right | 1009 | 195 | 123 | 401 |
| (2,3) | left | 1009 | 853 | 350 | 496 |
| (3,2) | left | 1013 | 104 | 650 | 777 |

All checks, including the four split-1 cases and the
rank-three guards, are part of
`check_end_center_binomials`. Nonzero reduction
proves that the determinant is a nonzero element of
the characteristic-zero number field, hence nonzero
under every embedding. It is not a claim that a
modular zero or a numerical approximation excludes
a real candidate.

This completes the exclusion of center zero, and by
reflection center one, for **every six-split
configuration**. Together with the eight-split
exclusion, any surviving adjacent common-center
configuration must now have a proper central clock.
This does not exclude the proper-center configuration
or the other width-twenty masks.

### Proper centers require the literal terminal axis in the second primitive

The same two-site argument used at an endpoint applies at
an arbitrary central clock \(\xi\). The reduced seventh
pair of \(A^2u\) is a polynomial combination of those
of \(u,Au\). Both coefficient polynomials vanish at
\(\xi\), by their zero reads at stages 10 and 11.
The remaining actual vector is a multiple of the literal
terminal axis. Its scalar model therefore gives
\[
 JF=(X-\xi)\big[(r_0+r_1X)G+sF\big]+kXD_6,
 \qquad F=JG .
\tag{*}
\]
The following necessary condition for proper centers
follows from the same small Jacobi quotient used above:
\(k\ne0\) for every six-split configuration with
coprime coefficients. The proper eight-split case is
excluded independently by the joint-moment argument below.
In either orientation this also requires a nonzero
linear coefficient of the scalar fifth at its literal
anchor. This is a restriction on the second primitive,
not an assumption that a terminal pure is absent.
The six-split shared-factor cases are not asserted here.

Suppose \(k=0\), with \(\xi\ne0,1\).
Let \(j_0\ge2\) and \(N\le6\) be the least
and greatest exponents of nonzero monomials of \(F\).
The least-power comparison in (*) first forces
\(r_0=0\), then \(s=-j_0r_1\). It follows that
\[
 JF=r_1(X-\xi)(XF'-j_0F).
\]
The monomial case \(N=j_0\) is impossible.
Highest-power comparison gives
\(r_1^{-1}=(N+1)(N-j_0)\).
After normalization, the entire scalar primitive
is determined by the center and the two exponents:
\[
 F=\sum_{j=j_0}^{N} c_j\xi^{N-j}X^j,\qquad
 c_{j_0}=1,\qquad
 c_j=\frac{j-1-j_0-(N+1)(N-j_0)/j}{j-j_0}c_{j-1}.
\]
In particular there are only ten such one-parameter
models. The factor \(\xi^{N-j}\) clears denominators
without changing a candidate at \(\xi\ne0\).

For six splits with coprime linear coefficients and
complete left 0, complete right 1, the genuine primitive
determinant requires
\[
             (X-\xi)(F-\ell G)/X\in\mathcal T,
                  \qquad\deg\ell\le2 .
\]
Here the complete left 0 forces the scalar correction of
the primitive to vanish, and \(T=(X-\xi)Q\).
The five-by-four projected augmented matrix has
monic maximal-minor gcd \(\xi^2\) for all ten models.
The crossed placement is excluded outright by the
double-anchor moment argument below.

The exact gcds are reproduced in
`check_proper_center_zero_axis` of the shared fixed-label
primitive checker, using the polynomial projection and
maximal-minor gcd infrastructure.

The earlier separate proper eight-split zero-axis screen,
retained in revision `60da9c3bd75a26572bf79d4b0fcbb7368a683813`,
is superseded by the full joint-moment exclusion below.

Finally return to (*) without assuming \(k=0\).
If the linear coefficient of \(G\) were zero, then
\(G\) would vanish to order at least two at 0 and
\(F\) to order at least three. Comparison of the
degree-one coefficient would force \(kD_6(0)=0\),
hence \(k=0\), already excluded. Reflection gives the
nonzero first power of \(X-1\) in the opposite
scalar model. Also, the degree-seven term of
\(kXD_6\) could not cancel in (*) if \(\deg G\le4\).
Thus both scalar fifths have degree exactly five;
the coprime-linear six-split quotients have degree four
in both orientations.
These are necessary conditions in the stated
proper-center charts; no full chart closure or
unrestricted stage-bound improvement is claimed.

### The zero-axis exclusion extends to six splits with both endpoints complete

For the shared-linear-factor six-split case, suppose
the two complete clocks are 0 and 1, and suppose
\(k=0\) in (*). The same ten primitive templates apply.
Use \(g=X-r\), \(p=(X-a)g,q=(X-b)g\).
As above the true primitive determinant yields
\[
 g(F-\alpha D_6)-G\ell=\lambda(X-a)Q,
 \qquad\lambda\ne0,
 \quad\deg\ell\le2 .
\]

The crossed endpoint placement is excluded by the
double-anchor obstruction below. It suffices to
establish the zero-axis guard in the correct placement.

If the complete left endpoint is 0, the correction
\(\alpha=0\), so the six-split hull is proportional to
\((gF-G\ell)/X\). Its degree is six, forcing \(N=6\);
its constant term is nonzero, forcing \(j_0=2\).
There is consequently only one template to test.
The necessary projected equation is
\[
                (X-\xi)(gF-G\ell)/X\in\mathcal T .
\]
Eliminate \(r\) from the five affine maximal minors
as before. Apart from powers of \(\xi\) and
\(\xi-1\), the gcd has a single irreducible
degree-twelve factor. In the corresponding number
field one affine slope is nonzero and the three
coefficient columns have full rank, giving \(r,\ell\)
rationally in \(\xi\).

Use \(f=G/X\) and the computed \(Q\) up to its
nonzero scale. The product of the two actual
cubic values at every split clock requires
\[
 -f^2-f\Sigma g-\pi D_6g^2=(v_2X^2+v_1X+v_0)Q.
\]
This equation also holds if the common root of \(g\)
is a split clock: then both scalar fifths vanish
there, and since neither complete factor vanishes
there, so do \(f,f^\ast\). Thus the left polynomial
vanishes there without any division by \(g\).

In the residue field given by prime 1009 and
\(\xi=500\), the affine reconstruction gives
\(r=344\), the degree-six hull is genuine, and
the nine-by-nine augmented product determinant is
147, nonzero. The rank guards and the factor
degree are reproduced by the same exact checker.
This excludes the entire degree-twelve factor
over characteristic zero, not merely this
residue field.

This proves \(k\ne0\) also in both complete-endpoint
shared-factor placements. By reflection the
opposite second primitive requires its literal
endpoint axis as well. Thus the two scalar fifths
have degree exactly five and nonzero linear
coefficients at their respective anchors by
the same first- and last-power argument following (*).
Six shared-factor configurations with one literal
endpoint among the split clocks remain outside
this zero-axis result.

The remaining split-endpoint zero-axis proof in revision
60da9c3bd75a26572bf79d4b0fcbb7368a683813 is superseded
by the full split-endpoint exclusion below.

### Nine joint scalar moments exclude double-anchored fifths

**Result.** In the adjacent common-center chart, the two
nonzero scalar fifth models cannot both vanish at both
literal endpoint clocks. The proof uses nine genuine
descendant pairings and homogeneous coefficient matrices,
rather than the cubic pair-product relation or either
second primitive. This is a common scalar obstruction
that excludes several of the remaining configurations
at once.

Write \(G=Ph,H=Ph^\ast\), \(P=X(X-1)\),
where the nonzero quotients \(h,h^\ast\) have degree at
most three. Put \(D=X-\xi\); use \(J,J^\ast\) for the
primitives anchored at 0 and 1.

The actual vector \((C-\xi I)u\) vanishes through
stage 11, including both copies of the central clock.
Every reflected descendant of \(w\) ends at or before
11 by causality. Hence their products with this shifted
vector vanish. The following six scalar pairings are
paid by the order conditions:
\[
 \int_0^1 DG\,V=0,\qquad
 V\in\{H,XH,J^\ast H,X^2H,XJ^\ast H,J^\ast(XH)\}.
\]
The highest total grade is \(6+7=13\).
Likewise the shifted reflected vector \((C-\xi I)w\)
vanishes at and after 10. Its reflected primitive
descendants have the same zero suffix, while \(u\)
starts at 10. The three further paid pairings are
\[
 \int_0^1 GJ^\ast(DH)=0,\qquad
 \int_0^1 GXJ^\ast(DH)=0,\qquad
 \int_0^1 GJ^\ast(XDH)=0 .
\]
The last two total grade 13. These are scalar models
of particular genuine descendants: no unique scalar
representative of the entire eighth space is needed.

#### A homogeneous coefficient certificate

The nine displayed integrals are bilinear in the
four coefficients of \(h\) and the four coefficients
of \(h^\ast\); their coefficients are affine in \(\xi\).
Clear denominators independently in each equation.
For integers \(r,s\ge1\), multiply each resulting
equation by every monomial of bidegree \((r-1,s-1)\)
in the two groups of coefficients. The coefficient
matrix of the resulting equations has
\[
 9\binom{r+2}{3}\binom{s+2}{3}\ \text{rows},
 \qquad
 \binom{r+3}{3}\binom{s+3}{3}\ \text{columns}.
\]
Every entry is affine in \(\xi\). If the original
equations had a solution with both coefficient groups
nonzero, the vector of all monomials of bidegree
\((r,s)\) evaluated at that pair would be a nonzero
null vector. Thus all full-column minors would vanish
at the same \(\xi\). No degree pair or monic
normalization needs to be enumerated.

The exact checker constructs the above matrices and
selects four full-column minors \(F_i\in\mathbb Z[X]\).
The selection uses fixed row permutations and ordinary
modular elimination; the following is the full
certificate census, with reductions at prime 1009.

| Bidegree | Minor size | Degree upper bound | Reduced degree | Cumulative reduced gcd degree |
|---|---:|---:|---:|---:|
| (2,2) | 100 | 79 | 68 | 68 |
| (2,2) | 100 | 76 | 70 | 45 |
| (2,2) | 100 | 80 | 74 | 45 |
| (3,2) | 200 | 163 | 158 | 0 |

For a square pencil \(A+XB\), the determinant degree
is at most \(\operatorname{rank}B\) by multilinearity.
These bounds are computed over the rationals, and each
reduced determinant polynomial is interpolated exactly
in the residue field using that bound.

For the degree-preservation check, consider a general
regular square pencil \(U+sV\) of size \(n\). Let
\(\nu_k(U,V)\) be the nullity over the rationals of
multiplication by \(U+sV\) on vectors modulo \(s^k\).
Its matrix has \(k\) diagonal blocks \(U\) and
subdiagonal blocks \(V\). By the Smith form over
the formal power series ring, if the invariant
factor valuations are \(e_i\), this nullity is
\(\sum_i\min(k,e_i)\), at most the determinant
valuation \(\sum_i e_i\). Thus
\[
 \operatorname{ord}_{s=0}\det(U+sV)\ge\nu_k(U,V),
 \qquad
 \deg\det(A+XB)\le n-\nu_k(B,A).
\]
The first selected minor has
\(\nu_2(B,A)=32\) exactly. This limits its degree
over characteristic zero to \(100-32=68\),
matching the reduced degree. Its reduction
therefore preserves the full exact degree.

If there were any common finite zero of the four
determinants in characteristic zero, they would
share a primitive nonconstant integer polynomial
factor. Since the first determinant retains its exact
degree modulo 1009, that factor must retain its degree
too: its leading coefficient divides the leading
coefficient of the first determinant. Its reduction
would then divide all four reduced determinants,
contradicting their gcd 1. This proves the homogeneous
obstruction exactly, not by interpreting modular
inconsistency as an exclusion over the reals.

The shared fixed-label checker reconstructs the
coefficient pencils and all four selected minors in
check_double_anchored_joint_moments; run with
--joint-moments and python-flint. No expanded
determinant or large coefficient certificate needs
to be stored. The previous ten-moment, sixteen-degree
Macaulay proof is preserved in revision
e1a3cd35f6f3d629c60f19a46024cb612a0164ab;
this stronger result replaces its separate active
replay by a single homogeneous argument.

#### Consequences for the remaining configurations

* Eight splits with a proper center have proportional
  fifth coefficients with roots 0 and 1, so both
  scalar models vanish at both endpoints. Together
  with the earlier endpoint-center exclusion this
  closes every eight-split configuration.
* Six splits with complete left clock 1 and complete
  right clock 0 have \(G(1)=H(0)=0\) from the
  two complete pairs, in addition to the respective
  literal-anchor zeros. This excludes both the
  coprime-linear and shared-factor crossed placements.
* Six splits with split endpoint zero and complete
  left endpoint one also give \(G(1)=H(0)=0\):
  the latter follows from the vanishing reflected
  coefficient at split zero and its actual zero read
  there. Reflection excludes split one with complete
  right zero.

This leaves six-split proper-center configurations
with the complete endpoints on their correct sides:
either both 0 and 1 are complete, or exactly one is
split while the other is complete on its own anchored
side. The latter placements are excluded next.
This conclusion is independent of the scalar degrees
and requires no endpoint-axis calibration.

All exclusions are scoped to the stated adjacent
common-center chart. They are not a Lean verification
or a new unrestricted DIRK14 stage-count bound.


### One further Jacobi moment excludes either split endpoint

It remains to examine the split-zero case with complete
right clock 1; reflection handles the split-one case
with complete left clock 0. The six-split shared-factor
coefficients have the form
\[
                  p\propto X(X-a),\qquad q\propto P ,
                 \qquad a\ne0,1,\xi ,
\]
where \(a\) is the complete left clock. The split-zero
left read and \(G(0)=0\) force \(p(0)=0\); since
\(a\ne0\), the common factor must be \(X\). Both \(p,q\) are quadratic by the previous
shared-factor restriction.

The scalar models now have the form
\[
             G=Xh,\quad H=Ph^\ast,\quad
       0\ne h\in\mathcal P_4,\quad 0\ne h^\ast\in\mathcal P_3 .
\]
Indeed \(H(0)=0\) from the split zero and \(H(1)=0\)
by its literal anchor. Also \(G(a)=0\) by the complete
left pair, so \(h=(X-a)\widetilde h\) for a polynomial
of degree at most three.

The same nine genuine descendant pairings hold
without alteration. An additional bilinear scalar
condition follows from the five proper split clocks.
At each of them the actual cubic values are
proportional (with fixed nonzero normalizations)
to \(\widetilde h\) and \(h^\ast\). Hence
\[
                  \widetilde h h^\ast-\eta D_6=L_1Q_5
\]
for some \(\eta\ne0\), an affine-or-lower polynomial
\(L_1\), and the monic five-proper-split hull \(Q_5\).
The seven-proper-clock hull is
\(T=(X-\xi)(X-a)Q_5\). Multiplying the identity by
\((X-\xi)(X-a)\), and using the Jacobi orthogonality
of \(D_6\) and \(T\) against \(P\), gives in particular
\[
                         \int_0^1 P D h h^\ast=0 .
\]
This is the tenth equation; the other three moments
of the same calculation, with powers \(X,X^2,X^3\),
are already among the genuine descendant pairings.
No division at a zero actual cubic value is needed.

Use the same homogeneous pencil certificate with
five coefficients of \(h\), four of \(h^\ast\),
and bidegree \((3,2)\).
There are 600 rows and 350 columns; take the two
selected full-column minors. At prime 1009 the
certificate is as follows.

| Minor size | Degree upper bound | Reduced degree |
|---|---:|---:|
| 350 | 288 | 274 |
| 350 | 293 | 286 |

The two reduced determinant polynomials have gcd
\((X-1)^{20}\) up to nonzero scalar.
At the first minor the exact reversed-pencil
nullity is \(\nu_2(B,A)=76\), so its degree
over the integers is at most \(350-76=274\).
It therefore preserves its full degree under
reduction, just as before. At the exceptional
clock one, the same first pencil has
\(\nu_5(A+B,B)=20\); it follows that its
integer determinant is divisible by \((X-1)^{20}\).
Divide that first determinant by this exact
factor. Its reduced polynomial is nonzero at 1,
retains its full degree 254, and is coprime to
the second reduced determinant. The characteristic-zero
gcd argument now proves there is no common finite
zero other than the already forbidden center 1.
The exact ranks and reduced gcd are verified
by check_one_split_endpoint_joint_moments under
the shared --joint-moments replay.

Thus both split-endpoint placements are excluded
at a proper adjacent center. Together with the
double-anchor obstruction this leaves **only
six splits with complete left clock 0 and
complete right clock 1** in the whole adjacent
common-center chart. Both coprime-linear and
shared-factor coefficient cases within that
last placement are still open. These are
written and exact computational exclusions;
the unrestricted real DIRK14 stage interval
remains 20--21.

### A common central calibration without dividing by a fifth coefficient

Only the correct complete endpoints now remain:
\(a=0,b=1\). Normalize \(p=Xg,q=(X-1)g\),
where \(g=1\) in the coprime case and is linear in
the shared-factor case. This normalization uses only
nonzero rescalings of the two fifths. In either case
the central primitive models satisfy
\[
                    \frac{F(\xi)}{\xi}
                    +\frac{K(\xi)}{\xi-1}=0,
                 \qquad F=JG,\quad K=J^\ast H .
\tag{**}
\]
In particular this is also valid when \(g(\xi)=0\).
No division at that root, or at a zero fifth coefficient,
is needed.

Indeed both reduced scalar corrections of the first
primitives vanish because there is a complete pair
at their own literal anchor. Write the active reads
of \(Au,Nw\) as \(F+dS,K+dS^\ast\), respectively.
Put \(\Delta=d_{11}-d_{10}\ne0\).
The two zero reads are
\[
 F(\xi)+d_{10}S(\xi)=0,\qquad
 K(\xi)+d_{11}S^\ast(\xi)=0 .
\]
The nonzero central tap makes the complementary reads
\(\Delta S(\xi)\) and \(-\Delta S^\ast(\xi)\) nonzero.
Writing \(v=A_{11,10}\), the exact actual equations are
\[
 vu_{10}=\Delta S(\xi),\qquad
 (b_{11}/b_{10})vw_{11}=-\Delta S^\ast(\xi).
\]
With the zero first cubic pool at \(\xi\), these give
\(F(\xi)w_{11}=K(\xi)u_{10}\).
Meanwhile divide the polynomial identity
\(Gq+Hp+\Sigma pq=0\) by the polynomial \(g\).
At \(\xi\) use \(d_{10}+d_{11}=\Sigma(\xi)\) to obtain
\[
                     (\xi-1)u_{10}+\xi w_{11}=0.
\]
Both matched leading reads are nonzero and the
center is proper. The last two equations imply (**).

### The correct coprime-linear configuration is entirely excluded

For coprime linears write \(G=Xh,H=(X-1)h^\ast\),
with the now-pinned degrees \(\deg h=\deg h^\ast=4\).
Their leading coefficients \(h_4,h_4^\ast\) are
opposite because \(h+h^\ast=-\Sigma\) has degree at
most three. Consequently (**) gives a homogeneous
bilinear calibration valid after arbitrary independent
rescaling of the scalar polynomials:
\[
         h^\ast_4\,F(\xi)/\xi
                        -h_4\,K(\xi)/(\xi-1)=0 .
\]
Both quotients appearing here are polynomials
of degree at most five in \(\xi\), linear in the
respective coefficient group. This calibration
is specific to the coprime normalization; no
opposite-leading-coefficient condition is assumed
for the shared-factor case.

Combine the nine physical descendant equations with
this tenth bilinear equation. Add the forward primitive
compatibility already used in the endpoint screens:
\[
                   (X-\xi)(F-\ell G)/X\in\mathcal T ,
                       \qquad\deg\ell\le2 .
\]
The projected five-by-four matrix is linear in
the coefficients of \(h\) and affine in \(\xi\).
Its five augmented maximal minors must vanish.
Each is homogeneous of degree four in that left
coefficient group and of degree at most four in \(\xi\).

There are two useful homogeneous coefficient matrices,
with five coefficient variables on each side:

* At bidegree \((5,1)\), use just the ten bilinear
  equations. Multiplication by the left monomials of
  degree four gives 700 rows and 630 columns.
  Select a full-column minor \(S\) at the modular
  specialization \(\xi=2\) (prime 1009).
  Its row-degree bound is 910.
* At bidegree \((4,2)\), multiply the ten bilinear
  equations by all monomials of bidegree \((3,1)\),
  and the five primitive minors by all monomials of
  bidegree \((0,2)\). This gives 1,825 rows and 1,050
  columns. At the same specialization select a
  full-column minor \(B\), with 980 physical rows,
  55 calibration rows and 15 primitive rows of
  center degrees at most 1, 5 and 4. Its bound is
  \(980+55\cdot5+15\cdot4=1315\).

The latter specialization alone gives a quick
finite-center certificate (at most 1,315 algebraic
centers); bidegree \((4,3)\) also has full rank 2,450
at the midpoint residue modulo 1009, excluding
that rational center. Both quick checks remain
available under `--joint-moments`.
The stronger argument below eliminates the entire
configuration.

Every proper candidate center is a common zero of
\(S(\xi),B(\xi),B(1-\xi)\). The reflected determinant
condition is valid because reflecting such a tableau
gives another configuration with the same correct
endpoint assignments in reversed coordinates.

#### Exact removal of the endpoint factors

The determinant polynomials \(S,B\) are reconstructed
modulo 65521 by exact interpolation up to their
stated row-degree bounds. Their reduced degrees
are 660 and 906, respectively. For \(S\) we now
prove over the integers that its degree is at most
660 and that it contains both endpoint factors
\(X^{148}(X-1)^{148}\).

The following local row operation provides these
valuation bounds without expanding the determinant.
For a square polynomial matrix in a local parameter
\(s\), take a basis of the rows of its constant-term
matrix. Subtract from each other polynomial row
the constant linear combination of basis rows that
cancels its constant term. Divide each of these
nonbasis rows by \(s\). The subtraction does not
change the determinant, and this division accounts
for one factor of \(s\) per divided row.
Repeat as needed. The constant-term dependencies
are checked exactly over the rationals. Nonzero
constant row scalings used to normalize the
intermediate integer rows affect neither the
valuation nor the zero set.

At infinity reverse each row by its degree bound
\(d_i\), using \(s^{d_i}M_i(1/s)\).
The determinant of this reversed matrix is
\(s^{910}S(1/s)\). At the two finite endpoints
use \(X=s\) and \(X=1+s\), respectively.
The exact numbers of divided rows in successive
rounds are:

| Location | Numbers of divided rows | Valuation lower bound |
|---|---|---:|
| Infinity (row reversal) | 140, 70, 20, 12, 6, 2 | 250 |
| Zero | 38, 31, 24, 20, 15, 10, 5, 3, 2 | 148 |
| One | 43, 33, 27, 18, 13, 7, 4, 2, 1 | 148 |

Thus \(\deg S\le910-250=660\), matching its
modular degree, and the two claimed powers divide
\(S\) exactly. Put
\[
                         \widehat S(X)
              =S(X)/[X^{148}(X-1)^{148}] .
\]
This is an integer polynomial (the removed factor
is monic), and it retains its full degree 364
under reduction at 65521.

#### Final residue rank

The modular gcd of the three polynomials
\(\widehat S(X),B(X),B(1-X)\) is
\[
                         (X-1/2)^{16}
                         \quad\text{over }\mathbb F_{65521}.
\]
The residue \(1/2\) here is 32761, not an
approximation. At that residue use the bidegree
\((4,3)\) matrix including the primitive minors.
It has 2,450 columns and full column rank in
the **same residue field**.

For clarity, this argument does not infer a
characteristic-zero center from the modular gcd.
If a proper center existed in characteristic
zero, its primitive minimal polynomial would
divide \(\widehat S\) and both \(B\)'s. Because
\(\widehat S\) retains its full degree, that
common factor would retain its positive degree
on reduction. The gcd computation forces its
reduction to have root \(1/2\). The same factor
would divide every full-column minor of the
\((4,3)\) matrix, contradicting the verified
full rank at 32761. Thus no proper center exists.

The shared checker reconstructs the two minors,
uses exact row dependencies for the three
valuation guards, interpolates the two finite-field
determinants, and verifies the residue rank in
check_correct_coprime_center_exclusion. Run with
--coprime-center and python-flint. It involves no
expanded integer determinant and no rational
reconstruction of a modular zero. The previous
finite-center certificate remains a useful quick
check but is no longer needed for the exclusion.

Consequently **only the shared-linear-factor
six-split case with the correct complete endpoints
remains** in the adjacent common-center chart.
This exact characteristic-zero proof is still
scoped to that chart's width-twenty hypotheses.
No Lean verification or unrestricted DIRK14
stage-count improvement is claimed.

### The shared factor cannot vanish at an endpoint or at the center

It remains to consider the shared linear factor
\(g=X-r\), with \(p=Xg\) and \(q=(X-1)g\).
We retain \(h=G/X\) and \(h^\ast=H/(X-1)\).
The product-coefficient identity implies
\[
                       h+h^\ast=-\Sigma g .
\]
Hence \(h(r)+h^\ast(r)=0\). The central
calibration (**) from the preceding argument is
valid also when \(g(\xi)=0\): its derivation did
not divide by that value. Consequently the
following homogeneous bilinear equation is
necessary, even if both evaluations at \(r\) vanish:
\[
 \frac{F(\xi)}{\xi}h^\ast(r)
       -\frac{K(\xi)}{\xi-1}h(r)=0 .
\]
The forward primitive compatibility here is
\[
       (X-\xi)(gF-G\ell)/X
                  \in\operatorname{span}(XD_6,D_6,D_5),
                   \qquad \deg\ell\le2 .
\]
Its five projected augmented minors are homogeneous
of degree four in the coefficients of \(h\).
The reflected compatibility provides five analogous
minors in the coefficients of \(h^\ast\).

We now apply the same exact determinant method
to the two special placements \(r=0\) and
\(r=\xi\). Reflection also covers \(r=1\).
There is no need to divide by either scalar
model at the shared root.

For each placement use the ten bilinear equations
(the nine physical moments and the above
calibration) at bidegree \((5,1)\) to obtain
a selected 630-column minor \(S\).
At bidegree \((4,2)\), include the forward
primitive minors to obtain a selected 1,050-column
minor \(B\). The same deterministic row selection
at 2 modulo 1009 is used. For \(r=0\) also
take a 1,050-column minor \(B_\ast\) at
bidegree \((2,4)\) with the reflected primitive
minors (substitute \(h^\ast(1-X)\) in the forward
formula, using center \(1-\xi\) and root \(1-r\)).
For \(r=\xi\), direct reflection preserves this
placement, so \(B(1-\xi)\) is the third determinant.

The exact and modular computations are summarized
below. As before, all reductions and interpolations
are at 65521. The valuation guards are over the
integers, obtained by exact local row divisions.

| Shared root | Row-degree bound for S | Reduced degree of S | Infinity valuation guard | Zero valuation guard | One valuation guard |
|---|---:|---:|---:|---:|---:|
| 0 | 910 | 684 | 226 | 193 | 50 |
| center | 1190 | 940 | 250 | 185 | 185 |

Thus both determinants retain their full degrees
after reduction, even after division by the two
monic endpoint factors of the indicated valuations.
Write \(\widehat S\) for this exact quotient.
Its degree is 441 for root zero and 570
for the center; neither reduction vanishes at
either endpoint.

For root zero the selected forward and reflected
primitive determinant degrees are 930 and 1013
modulo 65521 (both row-degree bounds 1315).
The reduced gcd
\(\gcd(\widehat S,B,B_\ast)=1\).
For the center, the forward determinant has
reduced degree 1141 (row-degree bound 1550).
The reduced gcd
\(\gcd(\widehat S,B(X),B(1-X))=(X-1/2)^{16}\),
and the bidegree \((4,3)\) forward matrix
with 2,450 columns has full rank at that same
residue. The degree-preservation argument above
therefore excludes every characteristic-zero
proper center in both placements.

The shared checker uses the same polynomial
matrix construction, local determinant-order
guards and modular interpolation routine as the
coprime case. Run with `--shared-special-centers`.
The same determinant exclusion routine now handles
the coprime and both special shared-root cases.

**The remaining adjacent common-center chart is
six proper splits with the correct complete
endpoints, a shared linear factor, and a shared
root different from 0, 1 and the center.**
This is a scoped exclusion, not a new unrestricted
DIRK14 lower bound or Lean certificate.

### The remaining shared-root configuration has a finite center set

Homogenize the shared root as \((r:s)\), so that
\(g=sX-r\). The nine physical moments are bilinear
in the two nonzero quartics and affine in the center.
The five first-primitive maximal minors in either
orientation are homogeneous quartics in the respective
model and linear in the shared-root coordinates.

The second-primitive identities (*) give additional
necessary equations. After division by the literal
anchor factor,
\[
 JF/X\in\operatorname{span}\bigl(
     (X-\xi)h,(X-\xi)Xh,(X-\xi)F/X,D_6\bigr),
\]
and likewise after reflection. Projecting away \(D_6\)
in degree at most six gives an augmented six-by-four
matrix. Its fifteen maximal minors are homogeneous
quartics in the corresponding model with center degree
at most three.

#### A common calculation of the physical nullspace

At bidegree \((1,1)\) the physical moment nullspace
has dimension 17 at both tested residue centers
\(2,1/2\) modulo 1009. To increase either degree,
consider the five slices of the new monomial array
obtained by multiplication by each coefficient of
that model. Each slice must lie in the previous
nullspace. Conversely, this implies every multiplied
physical equation at the new degree, because its
multiplier can be factored by such a coefficient.
The slices need only agree at their common monomials.
Select one slice for each monomial and compose with
the nullspace of these overlap equations.

Alternating the groups gives dimensions
\[
                      17,35,53,65,69,70,70
\]
at successive bidegrees ending at \((4,4)\).
The largest overlap matrix has only 350 columns;
the final physical matrix has 4,900 columns and
nullity 70. The replay explicitly aligns the
degree-one monomials with the physical coefficient
indices and independently checks every multiplied
physical equation on the resulting basis.

#### Finite center and midpoint certificates

At tridegree \((4,4,1)\) there are 9,800 monomials.
Restrict the remaining equations to two copies of
the 70-dimensional physical nullspace. The 700
first-primitive rows alone have projected ranks
110 and 108 at the two tested centers. The two
second-primitive families, multiplied by each
shared-root coordinate, add 4,200 rows.
At center 2 modulo 1009, the resulting
4,900-by-140 projected matrix has full column rank.

Hence a selected 9,800-column minor, using 9,660
physical and 140 primitive pivots, gives a nonzero
characteristic-zero polynomial of center degree
at most
\[
                         9660+4\cdot140=10220.
\]
Every genuine center is a zero, since its homogeneous
monomial evaluation vector is nonzero. There are
therefore at most 10,220 distinct centers, all
algebraic of degree at most 10,220.

The central calibration (**) provides the separate
midpoint exclusion. Its homogeneous degree in
\((r:s)\) is four. At tridegree \((4,4,4)\),
the five copies of the physical nullspace leave
350 dimensions from the 24,500 monomials.
The 1,225 calibration rows and 2,800 first-primitive
rows (multiplied by each cubic shared-root monomial)
have projected rank 350 at both tested residues.
This gives the earlier, weaker, degree bound
\(24150+5\cdot350=25900\) and excludes the exact
rational center \(1/2\) even without the second
primitives. Both rank certificates are reproduced by
`--shared-generic-center` in the same checker.

#### Finiteness of the shared-root and center pair

The root-zero exclusion gives a further consequence
without another elimination. For any proper center
at least one of the three selected root-zero
determinants is nonzero: their normalized
characteristic-zero gcd is constant after the
proved endpoint factors are removed.

Before specializing the shared root to zero,
the same row selections define determinants
in the two variables (center, shared root).
The physical rows are independent of the shared
root, the calibration rows have degree at most
four in it, and the primitive-minor rows have
degree at most one. The three selected minors
have row counts, in those three categories,
(560,70,0), (980,55,15), and (980,55,15).
Their degrees in the shared root are therefore
at most 280, 235, and 235.

For each eligible proper center at least one of
these determinant polynomials in the shared root
is not identically zero, because its value at
root zero is nonzero. Every genuine shared root
must vanish on it. Consequently there are at
most 280 shared-root values for each center,
algebraic of degree at most 280 over the field
generated by that center. Together with the
stronger center certificate, there are at most
2,861,600 candidate algebraic pairs (the earlier
25900 bound alone gave 7,252,000). This is a
finiteness result, not an enumeration or an
exclusion of all these algebraic pairs.
No unconditional stage-count bound changes.

### The shared-root lift problem

The remaining six-split chart can be analysed by
separating the physical moment equations from the
primitive compatibility equations. All computations in
this section use the same nine moments and the first,
second and central-calibration identities above.

Write \(E_{a,b}(h,h^\ast)\) for the column of all
bihomogeneous monomials of bidegree \((a,b)\) in the
coefficients of the two quartics. Every nonzero pair
gives a nonzero column. Denote the physical moment
matrix at this bidegree by \(P_{a,b}(\xi)\).
We use polynomial columns in the kernel of this matrix
over \(\mathbb Q[\xi]\), constructed by the slice
overlap calculation above. In each polynomial-kernel
calculation, take a polynomial column basis in
column Popov form (distinct leading positions with
monic leading entries, with all the other entries
in a pivot row of degree less than its pivot).
The following are the dimensions and column-degree
sums for the exact bases through bidegree \((3,3)\).

| Bidegree | Kernel columns | Maximum degree | Sum of column degrees |
|---|---:|---:|---:|
| (1,1) | 17 | 3 | 5 |
| (2,1) | 35 | 3 | 25 |
| (2,2) | 53 | 6 | 90 |
| (3,2) | 65 | 6 | 200 |
| (3,3) | 69 | 9 | 343 |

For each basis, the square minor on the leading
positions has degree equal to the column-degree sum,
retaining that degree modulo 65521. Its reduced
gcd with the additional minors selected at the
endpoints is constant. Every multiplied original
physical equation annihilates the basis exactly over
the integers after constant denominator clearing.
The following additional rank guards establish
that these are the full physical nullspaces at every
proper characteristic-zero center.

* The initial physical matrix has rank eight.
  An exact degree-five minor retains degree modulo
  65521 and has reduced gcd one with an alternate minor.
* The overlap ranks in the next four growth steps
  are 50, 122, 200 and 256. For ranks 50, 122 and
  200, the degree-preserving minors have degrees
  20, 96 and 360 respectively; the reduced gcds
  with the other selected minors are constant.
* For rank 256 use the two endpoint-selected
  minors. Their degree bounds are 817 and 895,
  their reduced degrees 817 and 883. The exact
  infinity valuation of the latter is 12; the
  exact zero valuation of the former is 13 and
  the exact one valuation of the latter is 12.
  Divide the indicated monic endpoint powers.
  The reduced gcd of these quotients and the
  two additional selected minors is constant.

These rank guards use the same exact local row
division and degree-preserving modular gcd argument
as in the preceding coprime exclusion. Hence the
69-column polynomial basis \(U(\xi)\) at bidegree
\((3,3)\) has full column rank and spans the entire
physical nullspace at all proper centers.

#### A degree-preserving joint slice determinant

Multiply the bidegree \((3,3)\) by a coordinate
from the first or second coefficient group.
For each direction there are five slices in the
69-dimensional coordinate space of \(U\). Require
their overlaps to agree, as above. In the first
direction impose the forward first- and
second-primitive minors; in the second direction
impose their reflected counterparts. Multiply by
all opposite degree-three monomials and by the
complementary root monomials to degree two in
\((r:s)\). There are three copies of each slice
space.

Choose linear forms on the two coefficient groups
with coefficient rows \((1,2,3,5,7)\) and
\((11,13,17,19,23)\). Require the corresponding
linear combinations of the five slices to agree
between the two systems. These equalities are
necessary for a nonzero pair of scaled monomial
evaluation columns. Indeed, multiply the first
evaluation column by the value of the second
linear form and the second by the value of the
first. If both values vanish, the nonzero first
column and the zero second column suffice.
Thus every genuine configuration gives a nonzero
vector in this joint homogeneous linear system.

The system has \(2\cdot5\cdot69\cdot3=2070\)
columns. Reverse each column in the center using
the degree of the corresponding column of \(U\),
and each first- or second-primitive row using
degree four or three, respectively. The overlap
and equality rows have row degree zero.

At infinity (the constant terms of this weighted
reversal), modulo 65521 each overlap matrix has
rank 275. The primitive rows on each of its
70-dimensional kernels, with the three root
monomials, leave dimension 85. The two linear
combination maps from these residual spaces both
have rank 85, and their images have zero intersection.
Consequently the weighted leading matrix has full
column rank 2070. Select 1650 overlap rows and,
after projection, 180 first-primitive, 70
second-primitive and 170 equality rows. Their
full-column determinant has exact degree
\[
                    30\cdot343+180\cdot4+70\cdot3=11220.
\]
It retains that degree modulo 65521. No expansion
of this integer determinant is needed.

As before, the primitive minimal polynomial of
any proper characteristic-zero center must divide
this determinant. Its reduction consequently
retains positive degree.

#### All proper residue centers are excluded

Over \(\mathbb F_{65521}[\xi]\) continue the
physical slice construction to bidegrees
\((4,3)\) and \((4,4)\). The two 70-column
bases have column-degree sums 474 and 600.
Independently check every multiplied physical
equation and use the leading-position minor
and two endpoint-selected minors in each case.
Their reduced gcds are constant.

The overlap ranks are 275 and 280. In the first
case the selected minors of degrees 1372 and
1359 have gcd \(\xi^{113}(\xi-1)^{43}\);
in the second case degrees 2015 and 1906 give
gcd \(\xi^{288}(\xi-1)^{39}\).
Thus the final physical basis spans the entire
physical nullspace at every proper center in the
algebraic closure of this residue field.

At tridegree \((4,4,1)\), project the first-
and second-primitive rows onto the two copies
of this basis. Select four 140-column minors at
centers 2, 3, 4 and 5; their degrees are 1650,
1698, 1700 and 1697. Their reduced gcd has degree
1285 and 36 distinct irreducible factors, including
the two endpoint factors. At the roots of every
one of the 34 other factors, use tridegree
\((4,4,4)\), with both primitive families and
the central calibration. The two selected
350-column row sets, taken together, have rank
350 in every one of the 34 extension fields.
Hence the full physical and primitive/calibration
matrix has full column rank at every proper
residue center, not only at rational residues.

A characteristic-zero candidate's primitive
minimal polynomial must divide every full-column
minor of the corresponding unprojected matrix.
Combining this with the preceding degree-preserving
determinant, its reduction can have roots only at
0 and 1. This is an endpoint-lift reduction, not
by itself an exclusion in characteristic zero.

#### The endpoint-lift guard

At the center zero, choose 275 rows of each overlap
matrix, giving generic full row rank. Perform exact
row subtractions and divisions by the center until
their constant matrices have rank 275 modulo 65521.
The accounted valuations for the two orientations
are 21 and 33. These transformed rows remain
necessary at every nonzero center. Select 275
pivot columns in each constant matrix.

For the local projection, normalize the 70
remaining kernel coordinates by 70 physical
monomial coordinates selected by modular rank.
Equivalently append those 70 monomial rows to
each transformed overlap matrix to obtain a
345-by-345 polynomial matrix \(M(\xi)\) with
unit determinant at zero modulo 65521. Solve
\[
                   M(\xi)B(\xi)=\begin{pmatrix}0\\I\end{pmatrix}
\]
as a Taylor series through degree ten. With
\(M_j,B_j\) the coefficient matrices, this uses
\[
 B_0=M_0^{-1}\begin{pmatrix}0\\I\end{pmatrix},
 \qquad
 B_j=-M_0^{-1}\!\sum_{e=1}^j M_eB_{j-e}.
\]
The normalization is regular at the chosen residue
and avoids the large artificial denominators of
arbitrary overlap coordinates.

Use the two copies of these 70-column local
bases, repeated for the three quadratic root
monomials. Restrict the selected primitive and
linear combination rows to the resulting 420
columns. The selected square local matrix has
reduced rank sequence
\[
 333,342,358,374,395,402,414,416,419,419,420.
\]
Its determinant valuation at zero is therefore
\[
 87+78+62+46+25+18+6+4+1+1=328.
\]
In the exact arithmetic guard, the row
dependencies of each constant-term matrix must
hold over the rationals, not merely modulo the
prime. Every one of those rational dependencies was
checked exactly, using row scalings with
denominators and contents prime to 65521.
The final constant matrix has rank 420 modulo
65521. The exact valuation is consequently 328,
the same as its reduced valuation.

A full-column determinant of the original
joint system with the transformed overlap rows
factors locally into the two overlap pivot
determinants cubed and the projected determinant
(up to a factor regular at zero with nonzero
reduction there, due to the normalization).
The pivot determinants are units at the chosen
residue. Thus this integer determinant divided by
\(\xi^{328}\) has reduction nonzero at zero.
Only this monic center factor is removed, not
the overlap pivot determinants. Every proper
characteristic-zero candidate's minimal
polynomial must still divide the quotient.
Its reduction cannot have root zero. Reflection
gives the same conclusion at one.

The reduction of a proper candidate's minimal
polynomial has positive degree, yet can have no
root in the algebraic closure of the residue
field: the proper residues are excluded by the
global modular rank checks and the two endpoints
by the local guards. This is impossible.

This excludes the remaining shared-root case in
characteristic zero, completing the adjacent
common-center chart under its previously stated
hypotheses. The integrated exact-arithmetic replay is
`python ai-generated/tools/check-dirk14-shared-center.py`
with the dependencies listed in
[the polynomial-kernel README](../tools/polynomial-kernel/README.md).
The physical ranks, degree-preserving infinity minor,
all 34 proper extension-field factors, and exact
endpoint valuation 328 have all passed the integrated
checker using independently verified generated bases.
The exact (3,3) and modular (4,4) bases were also
regenerated from the original physical rows in a
fresh scratch directory, yielding byte-identical
bases to those used for the verified component checks.
The replay generates the large bases in temporary
scratch rather than storing them in Git. Lean formalization remains pending.
This is not an unrestricted exclusion of twenty-stage
DIRK14.

## Adjacent middle pivots with distinct abscissae

**Scope.** Continue in the exact-eight, interior Schur-rank-zero
nine-clock cubic-square-leak chart. Assume the two middle interior
pivots are still at physical rows 10 and 11 but have distinct
abscissae \(x=c_{10}\), \(y=c_{11}\). The preceding exclusion concerned
equal abscissae. The following identities are necessary in the
distinct-abscissa chart; this is not its exclusion.

Let \(u,w\) be the same anchored forward and normalized opposite
fifths, starting at row 10 and ending at row 11, with reduced active
reads \(G+dp\) and \(H+dq\). Put
\[
             E=Gq+Hp+\Sigma pq.
\]
Let \(M\) be the monic hull of the seven labels other than \(x,y\).
Then \(E\) is a scalar multiple of \(M\), including possibly zero.
Indeed, the product of the two fifths vanishes pointwise outside
rows 10 and 11. On every other active pair, reducing its product
modulo \(d^2-\Sigma d+\Pi\) gives two equal zero reads at the two
unequal cubic values. In particular its coefficient of \(d\) is zero
there. Since that coefficient is \(E\) and has degree at most seven,
the claim follows.

In fact either both middle products \(u_{10}w_{10}\) and
\(u_{11}w_{11}\) vanish, or both are nonzero. This uses the paid
cubic-marked pairing
\(\langle w,d\odot u\rangle_B=0\)
of total grade thirteen and the nonzero original weights and
cubic reads at both middle sites. In the former case \(E=0\)
identically. Conversely, if \(E=0\), the reduced product is constant
within each pair, while the other site of each of the two middle
pairs is outside the overlap of the two supports; hence both middle
products vanish.

### Two further product identities with the genuine primitives

The actual zero diagonals at 10 and 11 give
\[
 0=(Lu)_{11}=(y-x)A_{11,10}u_{10},
\]
so \(A_{11,10}=0\). Thus \(Au\) vanishes through row 11,
and by reflection \(Nw\) vanishes from row 10 onward. Write their
reduced active reads as \(R+dS\) and \(K+dT\), where
\[
 R=JG-\alpha\Pi,\qquad K=J^\ast H-\beta\Pi,
 \qquad \deg S,\deg T\le3.
\]
The signs of the scalar constants depend only on the direction of
the square correction and can be absorbed into \(\alpha,\beta\).

The three products \((Au)\odot w\), \(u\odot(Nw)\) and
\((Au)\odot(Nw)\) vanish pointwise before any moment is taken.
Their coefficients of \(d\) after reduction therefore vanish
at all nine numerical abscissae. The first two have degree at
most eight and the third has degree at most nine. Consequently
\[
 \begin{aligned}
 Rq+HS+\Sigma Sq&=0,\\
 GT+Kp+\Sigma pT&=0,\\
 RT+KS+\Sigma ST&=\nu P_\Lambda
 \end{aligned}
\]
for some scalar \(\nu\). Multiplying the last identity by \(pq\)
and substituting the first two gives the polynomial identity
\[
                 pq\,\nu P_\Lambda=-ST E.
\]
This manipulation never divides by a model coefficient.

If \(E=\lambda M\ne0\), cancel \(M\), using
\(P_\Lambda=M(X-x)(X-y)\), to obtain
\[
            ST=-\frac{\nu}{\lambda}pq(X-x)(X-y).
\]
If both fifth cubic coefficients \(p,q\) are nonzero, then
\(S,T\) are also nonzero. For example, \(S=0\) and \(q\ne0\)
give \(R=0\) by the first product identity. Evaluating
\(JG=\alpha\Pi\) at zero forces \(\alpha=0\), since
\(JG(0)=0\) and \(\Pi(0)\ne0\). Hence \(G=0\),
but the eight nonzero cubic reads before row 10 would
then force \(p\) to have at least four distinct roots in
degree two. This is impossible. Reflection gives the
assertion for \(T\). Thus in this subcase \(\nu\ne0\) as well.

Alternatively, if \(E=0\) and \(p,q\ne0\), the first two
identities give
\[
                      pR=GS,\qquad qK=HT.
\]
The genuine primitive pairs are then proportional to their
respective fifth pairs over the scalar rational-function field,
just as in a common-clock proportional-pair argument. Neither
proportionality is an assumption about a stage-deleted method.

### Both fifths cannot be pure

Suppose \(p=q=0\). Since the opposite fifth is pure
and nonzero at row 11, the other active row of its label
\(y\) must occur before row 10: it cannot occur after
row 11, and row 10 has the distinct label \(x\).
Among the eight active rows 2 through 9 there is
therefore at least one incomplete pair, and by parity
at least two. Their set of numerical labels has
at least five elements.

The nonzero pure polynomial \(G\), of degree at most
five, vanishes at all these labels and at zero.
Consequently there are exactly five such labels,
including zero. But \(q=0\) and \(H\ne0\) in
\(Rq+HS+\Sigma Sq=0\) give \(S=0\).
The actual primitive \(Au\) vanishes at the same
five prefix labels, so \(R=JG-\alpha\Pi\)
vanishes there. At zero, this forces \(\alpha=0\).
Hence every one of the five roots of \(G\)
is a double root of \(JG\), which is nonzero
and has degree at most six. This is impossible.

Thus at least one middle fifth has a nonzero cubic
coefficient. In the one-pure case, reflect if needed
so \(p=0\), \(q\ne0\). Then \(E=Gq\ne0\),
both middle products are nonzero and
\[
                   Gq=\lambda M,\qquad
                   \deg G=5,\quad\deg q=2.
\]
The two middle labels have their other active sites
strictly to the right of row 11, because the pure
forward fifth is nonzero at both middle sites.
If \(s\) of the other seven label pairs are split,
the eight left sites comprise \((8-s)/2\) complete
pairs and \(s\) split sites; their distinct-label
count is \(4+s/2\). It is at most five because
\(G\) vanishes there. On the right, the
\((6-s)/2\) complete pairs force that many distinct
roots of \(q\), so \(s\ge2\). Thus exactly two
pairs are split, three are complete on the left,
and two complete on the right. Zero belongs to
the five left labels by the anchor of \(G\).
The roots of \(q\) are exactly the two complete
right labels. In particular \(T=0\) by the second
product identity; the opposite genuine primitive
has a pure reduced scalar model. These are
necessary conditions on the one-pure case,
not yet its exclusion.

### The one-pure case cannot have a complete origin

Use the orientation above, \(p=0,q\ne0\). Write \(P\)
for the monic hull of the three complete left labels,
and \(Q\) for the monic hull of the two split labels;
normalize \(G=PQ\).

First, \(K\ne0\), because \(K=0\) would give
\(J^\ast H=\beta\Pi\), whose value at one forces
\(\beta=0\), hence \(H=0\), contradicting the
distinct zero reads of \(H+dq\) in its suffix.
Since \(T=0\), the polynomial \(K\) vanishes
at all six labels represented in rows 10 through 19:
the two complete right labels, the two split labels,
and \(x,y\). Thus \(K\) is a nonzero multiple of
their degree-six hull. At each complete right label
\(H=0\) and hence \((J^\ast H)'=0\).
If \(\beta=0\), the two complete right labels would
therefore be double roots of \(K\), impossible with
its six distinct roots in degree six. Consequently
\(\beta\ne0\) and \(K(1)=-\beta\Pi(1)\ne0\).
The literal terminal clock is not among those
six labels; it must be complete on the left.

Suppose now that zero is also complete on the left:
\(P=X(X-1)(X-a)\). The actual zero reads of \(Au\)
at the three complete left labels give \(R=S=0\)
there. At zero this forces \(\alpha=0\). Since
\(G=0\) there too, all three roots of \(P\) are
double roots of \(JG\). Hence \(JG\) is a nonzero
multiple of \(P^2\). By differentiation, the two
split labels are the roots of \(P'\).

Put \(F=P^2\), absorbing the nonzero scale of
\(JG\) into the fifth. The genuine seventh
\(A(Cu)\) has reduced scalar model
\(J(XG)-\Pi\ell\) with \(\ell\) affine, since
the seventh scalar model after removing the
square contribution has degree at most seven.
It vanishes at all three complete left labels.
At zero the affine correction vanishes, so
\(\ell=cX\). Integration by parts gives
\(J(XG)=XF-JF\). Evaluating at \(1,a\), where
\(F=0\), now yields
\[
            JF(a)D_6(1)-a JF(1)D_6(a)=0.
\]
Here \(D_6\) is monic; its nonzero scale cancels.
As \(a\notin\{0,1\}\), removing \(a(a-1)\)
and constant content leaves a degree-seven
polynomial in \(a\), namely
\[
3003a^7-9009a^6+11251a^5-7486a^4
+2827a^3-587a^2+59a-2.
\]

The three distinct proper labels \(a\) and the roots
of \(P'\) must belong to the septic Jacobi hull
\((X-\tau)D_6-\kappa D_5\).
Therefore the three coefficient columns of
\(XD_6,D_6,D_5\) reduced modulo
\((X-a)P'\) cannot be independent.
Their determinant, up to a nonzero constant,
is
\[
(2a-1)(2145a^8-8580a^7+14430a^6-13260a^5
+7232a^4-2374a^3+453a^2-46a+2).
\]
The two displayed polynomials are coprime over
\(\mathbb Q\). The exact check
`--distinct-middle` in the shared primitive checker
computes the determinant and the integrated
polynomial directly and verifies gcd one.
Thus the one-pure distinct-middle case must have
zero split, the other split proper, and the
literal terminal label complete on the left.
No claim is made about the remaining one-pure
or the two nonpure fifth cases.

### The remaining one-pure case is impossible

The complete left labels must now be \(1,a,b\) and
the split labels \(0,z\), with all labels distinct.
Put
\[
 \sigma=a+b,\quad \pi=ab,\quad
 P=(X-1)(X^2-\sigma X+\pi),\quad G=PX(X-z).
\]
This normalizes the pure fifth. Both \(a,b\) are
proper nonendpoint labels, so
\(\pi(1-\sigma+\pi)(\sigma^2-4\pi)\ne0\).

Use degree-two remainder columns modulo \(P\).
Denote these columns for
\[
 J(PX^2),\quad J(PX),\quad D_6,\quad
 J(PX^3),\quad XD_6
\]
by \(A_0,B_0,D_0,C_0,D_1\), respectively.
The genuine primitive \(Au\) vanishes at the
three complete left labels, so
\[
             A_0-zB_0-\alpha D_0=0.
\]
Evaluating at the complete label one and using
\(D_6(1)\ne0\) eliminates \(\alpha\).
Write \(\widetilde A,\widetilde B\) for the resulting
columns, each obtained by subtracting the
appropriate multiple of \(D_0\); their entries sum
to zero. Thus the first two entries of
\(\widetilde A-z\widetilde B\) must vanish.

The genuine seventh \(A(Cu)\) also vanishes at
the three complete left labels. Its scalar model
is \(J(XG)\) minus an affine multiple of \(D_6\).
It follows that
\[
          \det(C_0-zA_0,D_0,D_1)=0.
\]
These give three exact affine equations in the
second split label \(z\), with coefficients in
\(\mathbb Q[\sigma,\pi]\). Clear constant
denominators and take the three two-column
minors of their constant and linear coefficients.
Remove factors of
\(\pi(1-\sigma+\pi)(\sigma^2-4\pi)\), which
cannot vanish for the actual distinct proper
labels. The resulting polynomials have degrees
\((5,9,9)\) in \(\pi\).
The greatest common divisor of the resultants
of the first with the other two in \(\pi\)
is, up to a constant, irreducible of degree 51
in \(\sigma\).

Thus any candidate's \(\sigma\) is a zero of
this irreducible polynomial. Work in its
characteristic-zero number field.
Modulo 1019 the value \(\sigma=215\) is a
simple root. Multiply the three polynomials in
\(\pi\) by all powers of \(\pi\) fitting degree
at most eighteen. The coefficient rows on the
positive powers of \(\pi\) have rank eighteen
at this residue. The full rows vanish when
\(\pi=834\). As the positive-power minor is
nonzero in the number field, the actual value
of \(\pi\) must lie in that field and specialize
to 834. The three original affine equations in
\(z\) have a nonzero linear coefficient at this
residue and give \(z=528\). Hence the actual
\(z\) likewise lies in the number field and
specializes to 528; the denominators used to
reconstruct these values are units at the
selected residue.

Finally \(a,b,z\) are three distinct proper
Jacobi-hull labels. The coefficient columns of
\(XD_6,D_6,D_5\) reduced modulo
\((X^2-\sigma X+\pi)(X-z)\) must be dependent.
Their determinant has value 865 modulo 1019 at
\((\sigma,\pi,z)=(215,834,528)\).
It is therefore nonzero in the characteristic-zero
number field, contradicting that necessary
dependence under every embedding.

The exact replay is the second check under
`--distinct-middle` in the shared primitive checker.
The resultant gcd, irreducibility, positive-power
rank, simple root, affine reconstruction and
final nonvanishing are all checked. This completes
the exclusion of **both the both-pure and one-pure
cases of distinct adjacent middle pivots**. The
remaining distinct-adjacent case has two nonzero
cubic coefficients. No unrestricted stage-count
consequence or Lean claim is made.

### The zero mixed-product case is impossible

In the remaining two-nonpure case suppose \(E=0\).
Then \(w_{10}=u_{11}=0\).
The forward fifth \(u\) and its actual primitive
\(Au\) both vanish on the nine active sites
\[
                  \mathcal S=\{2,\ldots,9,11\}.
\]
Although this is not a contiguous prefix, the
middle-tap identity proves the required primitive
zero read at row 11. No causality statement on
an artificial reordered tableau is used.

For any sixth with reduced pair \((R,S)\)
vanishing on \(\mathcal S\), the determinant
\(GS-pR\) is zero at each of these labels, with
a double root when both active sites of a label
belong to \(\mathcal S\). Its degree is at most
eight, so the nine actual reads force it to
vanish identically. As in the tenth-stage
localization, divide \((G,p)\) by its polynomial gcd
and multiply the relatively prime pair by the
minimal product of linear factors needed to vanish
on \(\mathcal S\). Denote the resulting pair by
\((G_*,p_*)\), and set
\[
                 m=\max(\deg G_*,3+\deg p_*).
\]
Every reduced pair of a sixth vanishing on
\(\mathcal S\) is a polynomial multiple of this
minimal pair; the original fifth gives \(m\le5\).

If \(m\le4\), the norm
\(G_*^2+\Sigma G_*p_*+\Pi p_*^2\) has degree
at most eight and nine roots counted with
multiplicity on \(\mathcal S\), so it is zero.
Then \(-G_*/p_*\) is a polynomial \(h\):
a rational root of the monic quadratic
\(h^2-\Sigma h+\Pi=0\) belongs to the polynomial
ring. Both factors have degree three since
\(\Pi=\eta D_6\) has degree six and
\(\deg\Sigma\le3\). In particular \(h\)
has three distinct nonzero roots. The actual
primitive \(Au\) has the same minimal pair,
so \(h\mid JG-\alpha\Pi\), and hence
\(h\mid JG\). Also \(h\mid G\), and
\(G(0)=JG(0)=0\). Therefore the three roots
of \(h\) and zero are double roots of the
nonzero polynomial \(JG\) of degree at most
six, a contradiction.

Thus \(m=5\). The actual sixths vanishing on
\(\mathcal S\) have reduced pairs that are
affine multiples of the actual fifth pair.
For anchored sixths this is also equality of
the full vectors, since both vanish at the
literal origin and the terminal axis is not
in \(E_6^+\). In particular
\(Au=(\alpha+\beta C)u\).
Its zero read at 10 and \(u_{10}\ne0\) imply
\(\alpha=-\beta x\). Its nonzero scalar
primitive implies \(\beta\ne0\). Taking
scalar models gives
\[
                       JG=\beta(X-x)G .
\]
The anchored monomial comparison forces
\(x=0\) and \(G\) a nonzero monomial in
\(X\). The reflected argument, using the
other nine disjoint active sites, forces
\(y=1\) and \(H\) a nonzero monomial
in \(1-X\).

At row 11 we have \(w_{11}\ne0\) and
\(H(1)=0\), hence \(q(1)\ne0\).
The other active site of this label cannot
belong to the nine zero sites of \(w\):
its cubic read is nonzero and its clock is
one. It therefore belongs to \(\mathcal S\),
as does row 11. The two actual zero reads
of \(u\) there have unequal cubic values,
forcing \(G(1)=p(1)=0\). This contradicts
the nonzero monomial \(G\).

This excludes the zero mixed-product case
without a new arithmetic replay. Combining
with the preceding pure-case exclusions,
every remaining adjacent distinct-middle
configuration has \(p,q,E,S,T\ne0\) and
satisfies
\[
                      ST=\gamma pq(X-x)(X-y),
                    \qquad \gamma\ne0.
\]
The scope remains the exact-eight, Schur-rank-zero
nine-clock square-leak chart.

### Common degree reduction for the nonzero mixed-product case

Among the seven labels other than the middle two,
let \(s\) be the number split across the two strict
cuts (rows 2–9 and 12–19), and let \(k\) of the two
partners of the middle sites occur on the left.
Let \(P_L,P_R,Q\) be the monic hulls of the complete
left, complete right and split labels, respectively.
Let \(D_L,D_R\) be the monic hulls of the middle
labels whose partners are on the left and right.
Then
\[
 \deg P_L=(8-s-k)/2,\qquad
 \deg P_R=(6-s+k)/2,\qquad
 D_LD_R=(X-x)(X-y).
\]
Because both cubic coefficients \(p,q\) are nonzero,
each complete-pair count is at most two. Thus the
only possible \((s,k)\) are
\[
       (3,1),(4,0),(4,2),(5,1),(6,0),(6,2),(7,1).
\]

The two actual zero reads of a complete pair give
\[
 \begin{aligned}
 (G,p)&=P_L(g,p_0),&
 (H,q)&=P_R(h,q_0),\\
 (R,S)&=P_LD_L(f,s_0),&
 (K,T)&=P_RD_R(j,t_0).
 \end{aligned}
\]
The additional middle factors in the last line use
the zero tap and the actual partner reads; neither
requires a formal primitive on a reduced tableau.
Canceling these monic hulls in the product identities
gives the common lower-degree system
\[
 \begin{aligned}
 g q_0+h p_0+\Sigma p_0q_0&=\lambda Q,\\
 f q_0+(h+\Sigma q_0)s_0&=0,\\
 j p_0+(g+\Sigma p_0)t_0&=0,\\
 s_0t_0&=\gamma p_0q_0,
 \end{aligned}
\]
with \(\lambda,\gamma\ne0\). In particular the
degree allowances for the four cubic coefficient
quotients are
\[
 \begin{array}{c|c}
 p_0&2-\deg P_L\\
 q_0&2-\deg P_R\\
 s_0&3-\deg P_L-k\\
 t_0&1-\deg P_R+k .
 \end{array}
\]
The combined degree upper bounds on the two
sides of the last equation are equal. The identities
are over the ordinary scalar polynomial ring,
with no coprimality assumption on \(p_0,q_0\).

There is a further useful restriction on shared roots
of the unreduced coefficients \(p,q\).
Every such root is a root of \(E=\lambda P_LP_RQ\),
hence is a real noncentral label. If it were split,
both simultaneous zero reads of the fifths would
force \(G,H\) to vanish there as well, making
\(E\) have a double root. Thus shared roots
are possible only at complete labels. At a complete
left shared root, the simple root of \(E\) forces
\(p\) to have a simple root and \(H\) to be nonzero.
Since \(R\) vanishes there, the identity
\(Rq+(H+\Sigma q)S=0\) then forces the
multiplicity of that root in \(S\) to be at least
one more than its multiplicity in \(q\).
The product identity makes that multiplicity
exact and forces \(T\) to be nonzero at the root.
Reflection gives the corresponding allocation at
a complete right shared root.

For instance, in the three-split case,
\(\deg P_L=\deg P_R=2\) and \(D_L,D_R\)
are linear, so all four coefficient quotients
are nonzero constants. If the literal zero
and one are complete on their correct sides,
the scalar primitives satisfy
\[
 JG=P_L^2 D_L U,qquad J^\ast H=P_R^2 D_R V,
                 \qquad \deg U,\deg V\le1 .
\]
Indeed the complete endpoints kill the two
square corrections, and the complete-pair
roots are double roots of their primitives.
The split hull \(Q\) is then fixed by the
linear-coefficient primitive pencil; for the
first orientation it has the form, up to
a nonzero constant,
\[
 Q=2P_L'D_L U+P_L(U+D_LU')-cP_L U
\]
for some nonzero scalar \(c\).
The opposite orientation is its reflected
counterpart. These reductions isolate the
nonzero mixed-product cases; no exclusion of
them is claimed.

### A common module basis and second primitive

In the nonzero mixed-product case the allocation of
the cubic coefficient factors is in fact rigid.
Use the notation \(U=(G,p)\), \(W=(R,S)\) for the
forward fifth and its genuine primitive. Their
determinant satisfies
\[
                 q\det(U,W)=S E.
\]
This follows by subtracting the identity for the first
primitive product from the coefficient of the
original fifth product. All factors on the right
are nonzero, so \(\det(U,W)\ne0\).

Both columns vanish on the eight strict left active
rows. The determinant therefore has a root for
each represented label, counted twice at a complete
pair. Since its degree is at most eight, it must
be a nonzero multiple of
\[
                      M_L=P_L^2 QD_L .
\]
The same argument applies in the reflected
orientation with \(M_R=P_R^2 QD_R\).
Substituting \(E=\lambda P_LP_RQ\) and the complete
pair factors into \(q\det(U,W)=SE\) proves
\[
                     S=cP_LD_Lq_0,qquad
                     T=c^\ast P_RD_Rp_0
\]
for nonzero constants \(c,c^\ast\). Thus the
two cubic coefficient quotients are not merely
related by a product equation: \(s_0\) is proportional
to \(q_0\), and \(t_0\) to \(p_0\). This uses all
eight actual zero reads without assuming either
model pair is relatively prime.

The same [saturated polynomial module lemma](POLYNOMIAL-READ-MODULE.md)
applied to \(U,W\) and the eight strict left reads gives
\(Y=aU+bW\), uniquely, with \(\deg a\le j-5,\deg b\le j-6\)
at grade \(j\). The literal origin read removes the initial
axis as in the corresponding common-center argument.

Apply this to the actual second primitive
\(A^2u\), a genuine seventh. It vanishes through
both central sites because \(Au\) does.
Its reduced pair has the form
\[
                    aU+bW,\qquad
                    \deg a\le2,\quad\deg b\le1.
\]
At both middle sites the actual \(Au\) read is
zero and the actual \(u\) read is nonzero.
Consequently \(a(x)=a(y)=0\). Since \(x\ne y\),
\(a=a_0(X-x)(X-y)\). The difference between
the full seventh vectors is supported only
on the literal endpoints; the forward anchor
removes the initial axis and the terminal
axis has scalar model proportional to \(XD_6\).
Taking scalar models gives the actual
second-primitive identity
\[
                J^2G=a_0(X-x)(X-y)G
                     +(b_0+b_1X)JG+kXD_6 .
\]
Its reflection holds for \(H\), with the literal
anchor at one. This is the same module method
used in the common-center closure, with two
distinct central roots in the coefficient
of the fifth. It reduces the second primitive
to four scalar parameters independent of the
split inventory.

### Joint scalar moments for the distinct-center reduction

The separated supports of \(Au\) and \(w\)
give six genuine scalar pairings, after taking
the indicated reflected descendants of grade
at most seven:
\[
 \int_0^1 JG\,V=0,qquad
 V\in\{H,XH,J^\ast H,X^2H,XJ^\ast H,J^\ast(XH)\}.
\]
The actual column \((C-xI)(C-yI)u\) also
vanishes through row 11. Its grade is at most
seven, so three further scalar pairings with
the opposite fifth and its sixth descendants
are paid:
\[
 \int_0^1 (X-x)(X-y)G\,V=0,qquad
 V\in\{H,XH,J^\ast H\}.
\]
These give an analogue of the nine common-center
moments. The center parameters occur here only
as the sum and product of the two central labels.
The two second-primitive identities give
corresponding quartic compatibility minors:
after division by the literal anchor factor
and projection away from \(D_6\), the
forward augmented matrix has columns
\[
 (X-x)(X-y)G/X,\qquad JG/X,\qquad JG,\qquad J^2G/X
\]
with the analogous reflected matrix.
These identities use the actual anchored
primitives and the paid word pairings.
They do not assume the common-center
calibration, which would be inappropriate
when the central clocks are distinct.

The rigid coefficient allocation also yields a
common two-primitive reconstruction. Substitution
of \(s_0=c q_0\) and \(t_0=c^\ast p_0\)
in the first-primitive product identities gives
\[
                  f=-c(h+\Sigma q_0),\qquad
                  j=-c^\ast(g+\Sigma p_0).
\]
Consequently
\[
                  fj-cc^\ast gh=cc^\ast\lambda\Sigma Q.
\]
In particular the split hull \(Q\) divides the
difference of these two scalar primitive products,
and the quotient has degree at most three.
This identity removes the individual cubic
coefficient quotients from that divisibility test.
It still uses the actual middle-root factors
\(D_L,D_R\) in the definitions of \(f,j\).

If the distinct middle clocks are the two literal
endpoints, the second primitive takes a simpler
form in each orientation. For the forward one
write \(F=JG\). Since \(G(0)=0\), the first,
second and third terms in the second-primitive
identity other than its terminal-axis term
all vanish to order at least two at zero.
This forces its coefficient \(k=0\), because
\(XD_6\) has a simple root there. Thus
\[
                    JF=aX(X-1)F'+(b_0+b_1X)F .
\]
If \(a=0\), the anchored primitive comparison
makes \(F\) a monomial. Otherwise let
\(m,N\) denote its least and greatest nonzero
exponents (\(2\le m\le N\le6\)), and
normalize \(F_m=1\). Coefficient comparison gives
\(b_0=am\), \(b_1=(N+1)^{-1}-aN\), and
\[
 F_i=\frac{i-1-N+a^{-1}((N+1)^{-1}-i^{-1})}{i-m}
              F_{i-1},\qquad m<i\le N .
\]
The reflected family is identical in the
reflected coordinate. These finite-degree
one-parameter polynomial families can be
inserted directly into the genuine joint
moments, without solving for arbitrary
quartic coefficients first. This is a
reduction of the distinct endpoint case,
not an exclusion.

### Distinct literal endpoints are impossible as the two middle clocks

Assume the set of the two central abscissae is
\(\{0,1\}\), in either chronological order, in
the remaining nonpure nonzero-product case.
Both central products are nonzero. At the
middle site with numerical zero, the nonzero
forward fifth read and \(G(0)=0\) imply
\(p(0)\ne0\). Its active partner cannot occur
on the strict left, where \(u\) vanishes.
Likewise the partner of the middle label one
must occur on the strict left. Thus
\(D_L=X-1\), \(D_R=X\). All seven other labels
are proper.

Write \(F=JG\), \(K=J^\ast H\).
The scalar first primitive corrections are
\[
 \alpha=F(1)/\Pi(1),\qquad \beta=K(0)/\Pi(0),
\]
since \(R\) and \(K-\beta\Pi\) vanish at
the corresponding complete central partner
labels. Define the two scalar polynomials
\[
 L_0=\frac{F-F(1)D_6/D_6(1)}{X-1},\qquad
 L_1=\frac{K-K(0)D_6/D_6(0)}{X}.
\]
Multiplying the scalar primitive product
identity above by \(P_LP_R\) gives
the following additional necessary condition,
**independent of how many of the proper labels
are split**:
\[
            L_0 L_1-\delta GH
                       =\delta\lambda\Sigma T_\Lambda ,
                \qquad \delta=cc^\ast\ne0,
\]
where \(T_\Lambda=(X-\tau)D_6-\kappa D_5\)
is the proper septic hull.

For any polynomial \(Z=L_0L_1-\delta GH\),
define
\[
 W=\operatorname{rem}_{D_6}(D_5^{-1}Z),
 \qquad
 Y=\frac{Z-D_5W}{D_6}.
\]
The inverse is taken in the quotient by
\(D_6\); the Jacobi polynomials are coprime.
The hull identity implies \(\deg W\le3\)
and \(Y\) is an affine multiple of \(W\).
Indeed \(W=-\kappa\delta\lambda\Sigma\)
and \(Y=(X-\tau)\delta\lambda\Sigma\).
Thus the degree-four and degree-five
coefficients of \(W\) vanish and all
three-column minors of the coefficient
matrix of \(W,XW,Y\) vanish.

Use the fifteen scalar model families in
each direction from the preceding recurrence.
For each of the 225 ordered pairs, impose
the nine genuine scalar moments and require
nonzero highest coefficients (and nonzero
reciprocal second-primitive parameter in
each nonmonomial family). These conditions
are polynomial, using an auxiliary inverse
variable for the product of the specified
nonzero factors. Over \(\mathbb Q\), 187 of
the model-family pairs already have the
unit ideal under these constraints.
The remaining 38 all have the unit ideal
after adjoining the two higher-coefficient
and augmented-minor equations for the
Jacobi-hull test above. No nonzero condition
on \(\delta\) is needed for that elimination,
so the test is slightly weaker than the
necessary hull identity.

The exact replay
`check_distinct_middle_literal_endpoints`
under `--distinct-middle` enumerates
these bounded-degree families, constructs
the scalar integrals and polynomial
remainders, and checks the resulting
Groebner bases over \(\mathbb Q\).
This rules out both literal endpoints
as the adjacent distinct middle clocks
in the remaining nonpure case. The
scope is still the exact-eight,
Schur-rank-zero nine-clock square-leak
configuration, not unrestricted DIRK14.

### A one-literal-center monomial screen

Suppose the distinct middle labels are zero and
a proper \(y\) (reflect for a single literal one).
The second primitive again has zero terminal-axis
coefficient on the forward side: \(D=X(X-y)\)
and the other scalar terms all vanish to order
at least two at zero. In the nonmonomial family
the coefficient recurrence above has denominator
\(y(i-m)\) instead of \(i-m\), with
\(b_0=aym\), \(b_1=(N+1)^{-1}-aN\).

The monomial family has a further elementary
restriction. Suppose \(F=JG=X^m\), \(2\le m\le6\),
after scaling. The central label zero has its
other active read on the right: otherwise
the nonzero middle read and the strict zero
at its partner would contradict \(G(0)=0\).
No label can be complete on the left because
\(G=mX^{m-1}\) has no nonzero root. Since
at most one middle partner is on the left,
the split inventory forces \(s=7,k=1\).
Thus every other label is split and the
middle label \(y\) has its partner on the left.

The split label one has \(q(1)=0\), since
\(H(1)=0\) and its right active read of
\(w\) vanishes. In the common module identity
\(R=-c(X-y)(H+\Sigma q)\), this gives
\(R(1)=0\); also \(R(y)=0\) by the
middle partner. Since \(R=F-\alpha\Pi\),
we obtain
\[
                         D_6(y)=D_6(1)y^m .
\]
This restricts the proper middle clock to
the finite set of roots of the degree-six
equation other than zero and one. In
particular, its remaining candidate polynomial
has degree at most five after removal of
\(y-1\). No root isolation or assumption
about the numerical interval of the clocks
is required for this restriction.

### Exclusion of the one-literal-center monomials

In fact the five monomial families just isolated
are impossible. The argument uses the same
Jacobi-hull test as for the two literal endpoints,
together with the reflected second primitive.

In this case all seven other labels are split,
so \(P_L=P_R=1\), \(D_L=X-y\), \(D_R=X\).
The split hull is
\[
                   (X-y)Q=(X-1)T_\Lambda .
\]
Put \(K=J^\ast H\) and define
\[
 L=\frac{F-D_6/D_6(1)}{X-y},\qquad
 R=\frac{K-K(0)D_6/D_6(0)}{X}.
\]
The first quotient uses the monomial normalization
\(F(1)=1\) and the quintic equation for \(y\).
The second uses the zero middle partner and
the scalar primitive correction at zero.
The common primitive product identity now gives
\[
 P=(X-y)(LR-\delta GH)
    =\delta\lambda\Sigma (X-1)T_\Lambda .
\]
Consequently for
\[
 W=\operatorname{rem}_{D_6}(D_5^{-1}P),
 \qquad Y=(P-D_5W)/D_6
\]
we have \(\deg W\le4\), \(W(1)=0\), and
\(Y\) is an affine multiple of \(W\).
These conclusions also hold when the remainder
is zero, in the sense that the three-column
minors of \(W,XW,Y\) vanish.

For each \(m=2,\ldots,6\), the six scalar
moments with \(F=X^m\) give an exact
two-dimensional rational kernel among the
degree-at-most-five polynomials \(H\) with
\(H(1)=0\). Write its coordinates as \((a,b)\).
This pair is nonzero. The reflected second-primitive
matrix, in the reflected variable, gives
homogeneous quartic equations in \((a,b)\).
Homogenize the product identity by replacing
\(P\) with
\[
 d(F-D_6/D_6(1))R-e(X-y)GH ;
\]
its actual parameters are \((d,e)=(1,\delta)\).
The hull constraints are bihomogeneous of
bidegrees \((1,1)\) and \((3,3)\).

Each of the five quintics for \(y\) is irreducible
over \(\mathbb Q\). In its number field, form
the coefficient span of all monomial multiples
of these necessary equations of bidegree
\((4,3)\). Reduction at the following primes
and roots gives full rank:

| \(m\) | Prime | Residue of \(y\) | Rank |
|---:|---:|---:|---:|
| 2 | 1009 | 256 | 20/20 |
| 3 | 1013 | 201 | 20/20 |
| 4 | 1009 | 180 | 20/20 |
| 5 | 1009 | 584 | 20/20 |
| 6 | 1009 | 172 | 20/20 |

All rational coefficient denominators used in
the reduction are units at these primes.
Thus the coefficient span has full rank over
each original number field: a nonzero residue
minor certifies a nonzero minor in that field.
Every monomial of bidegree \((4,3)\) must vanish
on a solution, which is impossible for two
nonzero coordinate pairs. This does not rely on
lifting the nonexistence of finite-field points.

The exact replay is
`check_distinct_middle_single_literal_monomial`
under `--distinct-middle`. It verifies the
rational kernels, quintic irreducibility, residue
roots, denominator guards, and all five ranks.
The reflected literal-one case follows by
reflection. The nonmonomial one-literal-center
models remain separate, and no unrestricted
stage-count change is claimed.

### Exclusion of the short nonmonomial one-literal-center models

Continue with middle labels zero and proper \(y\).
Let \(m<N\) be the first and last nonzero
exponents of \(F=JG\). The recurrence forces
every coefficient between them to be nonzero.
The cases \(N-m=1,2\) admit particularly short
reductions, and both can be excluded.

The six joint scalar moments say that \(H\)
is orthogonal under integration to
\[
 F,\ XF,\ X^2F,\ JF,\ XJF,\ J(XF).
\]
This follows by reversing the integration order
in the three moments with an opposite primitive.

If \(N=m+2\), write
\(F=X^m(a+bX+cX^2)\).
The five polynomials \(F,XF,X^2F,XJF,J(XF)\)
have a coefficient determinant in the basis
\(X^m,\ldots,X^{m+4}\) equal to a nonzero rational
multiple of \(a^3bc\). Thus all five monomials
are orthogonal to \(H\).
Writing \(H=(X-1)h\), \(\deg h\le4\), yields
\[
                 \int_0^1 X^m(1-X)h^2=0,
\]
impossible for a nonzero real polynomial.
Equivalently the rational weighted moment matrix
is nonsingular, so the linear argument works in
any characteristic-zero field. The checker
verifies these three small determinants and
rational Gram matrices for \(m=2,3,4\).

If \(N=m+1\), write \(F=X^m(a+bX)\).
The two polynomials \(XF,JF\) separate
\(X^{m+1},X^{m+2}\); then \(F,X^2F\) also
give \(X^m,X^{m+3}\).
These four moment equations and \(H(1)=0\)
leave a one-dimensional rational space for \(H\).
Its normalized generator has \(K(0)\ne0\),
where \(K=J^\ast H\), for all four
\(m=2,3,4,5\).

There is a useful common hull identity that
does not depend on the split inventory.
The zero middle label has its partner on
the right, so the reflected correction has
\(\beta\Pi=K(0)D_6/D_6(0)\).
Put \(R=(K-K(0)D_6/D_6(0))/X\).
From the common primitive product identity,
multiplying by \(D_LD_R=X(X-y)\), we obtain
\[
 (F-\alpha\Pi)R-\delta(X-y)GH
       =\delta\lambda\Sigma(X-1)T_\Lambda .
\]
Evaluation at one gives \(\alpha\Pi=F(1)D_6/D_6(1)\),
because \(H(1)=0\) and \(R(1)\ne0\).
Hence the left side is precisely the same
polynomial \(P\) used in the monomial hull
test. Again \(\deg W\le4\), \(W(1)=0\),
and the three-column minors of \(W,XW,Y\)
vanish.

Only the location of the partner of \(y\)
remains relevant.

* If it is on the right, \(R(y)=0\). Each
  normalized \(R\) is an irreducible quintic
  over the rationals. Homogenize the hull
  equations in \((a,b)\) and \((d,e)=(1,\delta)\).
  At bidegree \((4,4)\), the respective
  residue ranks are 25/25 at \((1009,101)\),
  \((1009,561)\), \((1009,857)\), and
  \((1013,170)\). The same number-field
  full-span argument excludes all four cases.
* If it is on the left, \(F(y)=F(1)D_6(y)/D_6(1)\).
  Up to nonzero scaling the two coefficients
  are
  \[
  a=\frac{y^{m+1}-D_6(y)/D_6(1)}{y-1},
  \qquad
  b=\frac{D_6(y)/D_6(1)-y^m}{y-1}.
  \]
  The numerators cannot both vanish at a proper
  \(y\). After substitution, the hull equations
  are polynomials in \(y,\delta\). Remove
  factors of \(y(y-1)ab\delta\), known nonzero
  in this chart, and take their pairwise
  resultants in \(\delta\). In each of the
  four cases, two nonzero resultants, with
  the permitted nonzero factors removed,
  already have gcd one.

These computations are checked by
`check_distinct_middle_single_literal_short_models`
under `--distinct-middle`. Thus, after the
monomial, gap-one and gap-two exclusions, only
the three forward single-literal model families
\((m,N)=(2,5),(2,6),(3,6)\) remain.
The result does not assume a location of the
proper clocks relative to the interval of
integration, nor restrict the split inventory.

### Exclusion of the three remaining single-literal model families

The three remaining families are also impossible.
Here a second small number-field calculation
replaces the short-model fixed-kernel argument.

For \((m,N)=(2,5),(3,6),(2,6)\), use
\(u=1/(ay)\), \(v=1/y\) in the forward
second-primitive recurrence (where \(a\) is
its nonzero quadratic coefficient). Then
\[
 F_m=1,\qquad
 F_i=\frac{(i-1-N)v+
       u((N+1)^{-1}-i^{-1})}{i-m}F_{i-1}.
\]
All of \(F_N,u,v,v-1\) are nonzero.
The six joint moments give a 6-by-5 matrix
on the coefficients of \(H=(X-1)h\).
Its first five rows must have zero determinant.
Removing only factors of the above nonzero
guard gives a necessary monic polynomial
\(g(u,v)=0\), of degree respectively 5, 5, 10
in \(u\). Crucially, its leading coefficient in
\(u\) is one over \(\mathbb Q[v]\).

Take the signed maximal-minor vectors of
the four-row submatrices with row sets
\(\{0,1,2,3\}\) and \(\{0,1,2,4\}\), indexing
from zero. Divide out only a common factor
known to be nonzero by the same guard.
Each resulting vector either is zero or
represents a scalar multiple of the true
\(H\). In particular every necessary
homogeneous equation on \(H\) also holds
on each of these vectors, even if its
four-row matrix loses rank.

Write \(H_0,H_1\) for these candidates and
\(K_i=J^\ast H_i\). There are now three cases.

* If the actual \(K(0)\ne0\) and the partner
  of \(y\) is on the left, the forward
  correction is fixed at one as before,
  and \(F(y)-F(1)D_6(y)/D_6(1)=0\).
* If the partner of \(y\) is on the right,
  each \(K_i(y)-K_i(0)D_6(y)/D_6(0)=0\).
* If the actual \(K(0)=0\), each \(K_i(0)=0\).

Clear \(y=1/v\) denominators with \(v^6\)
and take resultants in \(u\) against \(g\).
In the last two cases take the gcd of the
two resultants from the two cofactor vectors.
Apart from the already excluded \(v=0,1\),
each case gives a single nonconstant
irreducible polynomial in \(v\).
Their degrees are:

| \((m,N)\) | Left | Right | Zero \(K(0)\) |
|---|---:|---:|---:|
| \((2,5)\) | 34 | 35 | 10 |
| \((3,6)\) | 34 | 35 | 10 |
| \((2,6)\) | 73 | 70 | 20 |

The right and zero polynomials are coprime
in all three rows. Thus when \(K(0)=0\),
the partner of \(y\) must be on the left.

For each irreducible polynomial \(q(v)\) in
the table, work over the number field
\(L=\mathbb Q[v]/(q)\), and the finite
algebra \(L[u]/(g)\). Let \(l\) be the
corresponding necessary equation, using
the first cofactor when needed. Adjoin the
equation \(l=0\). For the first two cases,
apply the common hull identity with the
first cofactor and binary homogeneous
parameters \((d,e)=(1,\delta)\). For the
zero case, keep the forward correction
unknown, using homogeneous parameters
\((d,e,f)=(1,\delta,\alpha')\), where
\(\alpha' D_6=\alpha\Pi\).
The polynomial for the hull test is then
\[
 v(dF-fD_6)R-e(vX-1)GH_0.
\]
Its coefficients are polynomial in the
parameters; the additional left-partner
condition is \(dF(y)-fD_6(y)=0\).
As before use the degree-four bound, value
at one, and three-column minors of the
Jacobi remainder and quotient.

The following residues certify the full
degree-four homogeneous coefficient span.
All rational denominators are checked for
invertibility before reduction and the
monic degree of \(g\) is preserved. In
each residue, \(\gcd(g,l)\) has degree one.

| \((m,N)\) | Case | Prime | Residue of \(v\) | Rank after \(l\) |
|---|---|---:|---:|---:|
| \((2,5)\) | Left | 1019 | 965 | 5/5 |
| | Right | 1021 | 355 | 5/5 |
| | Zero | 1009 | 493 | 15/15 |
| \((3,6)\) | Left | 1009 | 763 | 5/5 |
| | Right | 1009 | 80 | 5/5 |
| | Zero | 1009 | 991 | 15/15 |
| \((2,6)\) | Left | 1009 | 807 | 5/5 |
| | Right | 1021 | 867 | 5/5 |
| | Zero | 1009 | 861 | 15/15 |

For clarity, the residue argument concerns a
matrix rank over the original number field.
Before reduction, form the span of the
degree-four monomial multiples of the hull
equations, multiplied by the powers of \(u\)
below the degree of \(g\). Include the
multiplication image of \(l\) in every
homogeneous coordinate. Because \(g\) is
monic, this is a matrix in a fixed finite
free basis before and after reduction.
The quotient by the multiplication image
of \(l\) in the residue field is just the
quotient by \(\gcd(g,l)\), of dimension one.
The displayed ranks exhaust that quotient
in each homogeneous coordinate. Thus the
original matrix has a full-rank minor,
and all degree-four homogeneous monomials
vanish on any possible solution.
This contradicts \(d=1\). Neither the
reality of the finite-field roots nor an
assumption that all points lift is used.

The exact replay
`check_distinct_middle_single_literal_long_models`
under `--distinct-middle` constructs the
moment determinants, cofactor vectors,
resultants, irreducible factors, and
residue rank certificates from scratch.
Together with the preceding cases this
**excludes a literal endpoint as either of
the distinct middle labels** in the
nonpure nonzero-product chart. The
both-proper distinct middle clocks, and
the other unrestricted DIRK14 configurations,
remain open.

### Both middle labels proper: exclusion of monomial primitives

It remains to consider two proper distinct middle
labels. In this case write \(D=(X-x)(X-y)\).
The common primitive product identity gives, after
multiplying by \(D_LD_R=D\),
\[
 P=RT-\delta DGH
       =\delta\lambda\Sigma X(X-1)T_\Lambda,
\]
where \(R=F-\alpha\Pi\), \(T=K-\beta\Pi\),
\(F=JG\), \(K=J^\ast H\).
The corresponding Jacobi remainder and quotient
satisfy \(W(0)=W(1)=0\) and the same three-column
rank condition on \(W,XW,Y\). Here \(\deg W\le5\)
and \(\deg Y\le6\).

The [matched-contact sparse-model obstruction](#matched-contacts-recover-the-endpoint-clocks-without-a-gap-assumption)
below now excludes monomial and binomial fifth models
at either proper middle pivot directly, by the
sixth/fifth contact. The earlier, independent monomial
exclusion by finite-algebra coefficient ranks is
preserved in revision
[e1defde](https://github.com/dzhang314/RKResearch/blob/e1defdedd2c8e69d6fb957c042adc71b416cd3e2/ai-generated/research/DIRK14-NINE-ABSCISSAE-CUBIC-SQUARE-POOL.md#both-middle-labels-proper-exclusion-of-monomial-primitives)
and its exact replay
`check_distinct_middle_both_proper_monomial`.
No computation from that exclusion is needed for
the subsequent reduction.

This also fixes their least and greatest
nonzero exponents. Indeed, with both
middle labels proper, \(D(0)\ne0\).
In the forward second-primitive identity
\[
 JF=aDF'+(b_0+b_1X)F+kXD_6,
\]
if \(a=0\), the anchored coefficient
comparison forces \(k=0\) and \(F\) a
monomial. Otherwise, if its least exponent
were at least three, the coefficient of
\(X\) would force \(k=0\) and the
lowest-degree derivative term would be
uncancelled. Thus its least exponent is
two and \(k\ne0\). Finally, if its
highest exponent were at most five, the
degree-seven terminal term would be
uncancelled. Consequently both remaining
polynomial primitives have least exponent
two and highest exponent six in their
respective anchored coordinates.

### A unique center-parameter pencil in each remaining orientation

There is a further reduction that avoids
retaining exceptional deficient linear systems.
For the remaining proper distinct chart,
normalize the forward primitive as
\[
                F=X^2+aX^3+bX^4+cX^5+dX^6,
                \qquad d\ne0 .
\]
Put \(S=x+y\), \(P_0=xy\).
The coefficient of \(X\) in the second-primitive
identity determines its terminal-axis coefficient.
Dividing by the nonzero coefficient of \(DF'\)
in that identity gives
\[
 X^2 F'-S XF'
 +P_0(F'-2XD_6/D_6(0))
 +uF+vXF-rJF=0.
\]
This is a linear system in \(S,P_0,u,v,r\), with
six coefficient rows (powers two through seven).
The three columns for \(u,v,r\), at powers
two, three and seven, have determinant
\(4d/21\). Thus they can be eliminated
unconditionally in this remaining chart.

Multiply the remaining three-row augmented
matrix by \(d\), and call its columns
\(T_S,T_P,T_0\). Two columns have especially
simple entries:
\[
 T_S=d\begin{pmatrix}
 (9a^2-32b)/16\\
 3(ab-10c)/10\\
 (ac-32d)/8
 \end{pmatrix},
 \qquad
 T_0=d\begin{pmatrix}-3a/4\\-4b/5\\-c/2\end{pmatrix}.
\]
The remaining column is obtained by the
same three-row elimination. If the center
parameter columns are dependent, consistency
requires the augmented rank to be at most
one. If \(a=0\), the first two displayed
columns force \(b=c=0\); with these values,
the last row of \(T_S\) and the first row of
\(T_P\) are nonzero while the latter row
of \(T_S\) is zero. This is impossible.

Thus \(a\ne0\) and we must have
\(T_S=\ell T_0\) for some scalar \(\ell\).
Comparing the three entries gives
\[
 b=\frac{a(9a+12\ell)}{32},\qquad
 c=\frac{b(3a+8\ell)}{30},\qquad
 d=\frac{c(a+4\ell)}{32}.
\]
All four coefficients \(a,b,c,d\) are
nonzero. Substitute these into the two
minors of \(T_P,T_0\) involving the first
row. Remove only factors known nonzero
from \(abcd\). The resultant in \(\ell\)
then has, apart from a rational factor and
a power of \(a\), exactly the factors
\[
 3a+28,\quad 3a+32,\quad a+12,\quad
 3a+40,\quad 3a+44 .
\]
At each of their roots the two equations
have gcd \(\ell+1\).

The resulting five exact rational models
are all excluded by the original six
scalar moments. In the first two cases the
kernel among \(H=(X-1)h\), \(\deg h\le4\),
has degree at most two. In the other
three cases every polynomial in the kernel
has at least a double root at one.
But the remaining opposite nonmonomial
primitive has degree six and a double
root at its anchor, so \(H\) must have
degree five and a simple root at one.
Both alternatives are impossible.

Therefore the two center-parameter
columns have rank two, in both the
forward and reflected orientations.
In particular **the scalar polynomial
primitive determines the sum and product
of the two middle labels uniquely**,
as well as the three rescaled parameters
of its second-primitive identity. The
replay `check_distinct_middle_both_proper_primitive_rank`
computes the projection, exact resultant,
five rational models, and moment kernels.
This does not exclude the remaining regular
proper nonmonomial chart.

### The remaining regular chart is determined by four scalar coefficients

The six joint moment equations also have
exactly a one-dimensional kernel in the
opposite coefficient space.
Indeed, retain
\(F=X^2+aX^3+bX^4+cX^5+dX^6\), \(d\ne0\).
If the moment matrix has rank below four,
all of its 4-by-4 minors vanish.
Generate these minors, together with an
inverse variable for \(d\), over the rationals.
The exact zero-dimensional ideal has a
triangular lexicographic basis: its final
polynomial in \(d\), up to multiplication
by a nonzero constant, is
\[
  (d-22)(d-33)^2(3d-143)^3(15d-1001)^4 .
\]
The other coefficient values at its four
roots give exactly the last four of the
five exceptional models in the preceding
section. Their opposite moment kernels
are again incompatible with the degree
and simple-root requirements. This is
checked in
\texttt{check\_distinct\_middle\_both\_proper\_moment\_rank}.
Thus the rank is four, since the actual
nonzero opposite fifth guarantees a kernel.

This gives a compact parametrization of
all remaining necessary scalar data by
\((a,b,c,d)\) alone, up to the already
fixed normalizations. Over the reals
or any ordered field, no pivot case
split is needed for this parametrization.
Write \(U=[T_S,T_P]\) for the now
full-column-rank 3-by-2 matrix of the
preceding section. Then
\[
             \begin{pmatrix}S\\P_0\end{pmatrix}
             =-(U^\top U)^{-1}U^\top T_0 .
\]
Write \(M\) for the 6-by-5 moment matrix
and \(\mathbf h\) for the coefficient vector
of \(H/(X-1)\). Normalize its nonzero
derivative at one to one, so
\(\mathbf 1^\top\mathbf h=1\).
Since \(\ker M\) is one-dimensional and
does not lie in this normalization
hyperplane's parallel subspace,
\(M^\top M+\mathbf1\mathbf1^\top\)
is invertible. Hence
\[
        \mathbf h=(M^\top M+\mathbf1\mathbf1^\top)^{-1}
                   \mathbf1 .
\]
These equations are consequences of the
actual linear systems and not sufficient
conditions for the remaining chart. They
do eliminate the scalar models and center
parameters as independent unknowns.

Only the scalar endpoint corrections and
mixed-product coefficient, together with
the hull and chronology constraints, need
now be imposed on this four-coefficient
regular parametrization. No assertion of
nonexistence for that final regular system
is yet made.

In fact the four normalized coefficients
lie on a two-dimensional algebraic set:
the ideal of the six maximal moment
minors, saturated by the nonzero
coefficient \(d\), has Krull dimension
two. Its rational Groebner basis also
reduces the compatibility determinant
of the six-row second-primitive pencil
to zero. Thus once its rank-five
condition is established, consistency
of that scalar pencil is already a
consequence of the six moments.
Both statements are verified by the
same exact moment-rank replay, using
the initial monomial ideal to compute
the dimension. This is a useful
reduction of the regular algebraic
system, not an exclusion of that
two-dimensional set or its real locus.

### Simultaneously vanishing opposite endpoints

For the remaining regular proper nonmonomial
case let \(F=JG\), \(K=J^\ast H\), and absorb
the nonzero factor in \(\Pi\) into the two
correction constants, so
\[
                  R=F-\alpha D_6,\qquad T=K-\beta D_6.
\]
The hull identity at the two literal endpoints
gives
\[
 \alpha(K(0)-\beta D_6(0))=0,\qquad
 \beta(F(1)-\alpha D_6(1))=0 .
\]
The case \(F(1)=K(0)=0\) is entirely impossible.

Indeed, \(F=X^2+aX^3+bX^4+cX^5+dX^6\).
Adjoin the row for \(\int_0^1 H=0\) to the
six-moment matrix. Its rank is still at most
four. Form the ideal of its maximal minors,
\(F(1)=0\), and an inverse variable for
\(d\ne0\). Its exact lexicographic basis
has a single irreducible polynomial
\(q(d)\) of degree twenty together with
expressions for the other variables
as rational polynomials in \(d\).
Thus all candidates lie in a single
number field.

At the residue \(d=645\) modulo 1009,
the rational coefficient denominators
in these expressions and both scalar
linear systems are units. The forward
primitive pencil has rank five and the
moment matrix rank four at this residue;
hence their unique scalar solutions
(with a nonzero coordinate normalized
in the opposite kernel) are defined
over the localization at this residue.
The sum and product of the middle labels
reduce to 150 and 388.

The two endpoint equations imply
\(\alpha\beta=0\).
In either orientation there is only one
possibly nonzero correction coefficient.
Homogenize the product for the hull test
in three coordinates \((t,e,f)\),
with actual \(t=1\):
\[
   P=tFK-eDG H-fFD_6
   \quad\hbox{or}\quad
   P=tFK-eDG H-fD_6K.
\]
The actual middle partners require \(D\mid RT\),
and therefore \(D\mid P\). Include its two
remainder equations with \(W(0)=W(1)=0\)
and the three-column minors of the
Jacobi remainder and quotient. In both
orientations the degree-four homogeneous
coefficient span at the indicated residue
has rank 15/15. The corresponding number-field
matrices therefore have full rank, forcing
every degree-four monomial, including \(t^4\),
to vanish. This contradicts \(t=1\).

The exact replay
`check_distinct_middle_both_proper_zero_endpoint_values`
constructs the lexicographic basis, verifies
irreducibility, denominator and pivot guards,
and both full ranks. No real-root enumeration
or finite-field point lifting is needed.
This eliminates the simultaneous zero opposite
endpoint case, not the other regular proper
cases or an unrestricted DIRK14 configuration.

### A single vanishing opposite endpoint: three exceptional intersections

By reflection we may assume the single
vanishing opposite endpoint is \(F(1)=0\),
with \(K(0)\ne0\). The endpoint equations
then force \(\alpha=0\), leaving only
the reflected correction \(\beta\).
The forward model is
\[
 F=X^2(X-1)p(X),\qquad
 p(X)=dX^3-(1+a+b)X^2-(1+a)X-1.
\]
Three finite exceptional intersections of
this single-zero moment curve are impossible:

* \(F'(1)=0\);
* \(H(0)=0\);
* \(p\) has a multiple root.

For the first, write
\(F=X^2+aX^3+(d-2a-3)X^4+(2+a-2d)X^5+dX^6\)
and impose the six-moment maximal minors.
For the second, restrict the opposite
moment matrix to the four coefficient
columns with \(H(0)=0\), and impose its
maximal minors. For the third, use the
original six moments and the discriminant
of the displayed cubic \(p\).
Each calculation includes an inverse for
\(d\ne0\).

The resulting exact lexicographic bases
are triangular, in each case with a
single irreducible polynomial in \(d\)
and polynomial expressions over the
rationals for the remaining coefficients.
Their degrees and good residues are:

| Intersection | Degree | Prime | Residue of \(d\) |
|---|---:|---:|---:|
| \(F'(1)=0\) | 15 | 1009 | 767 |
| \(H(0)=0\) | 20 | 1009 | 136 |
| \(p\) has a multiple root | 48 | 1009 | 830 |

At each residue, recover the two center
parameters and opposite model from the
same full-rank primitive and moment
linear systems as in the simultaneous-zero
calculation. The homogeneous polynomial
for the hull is now always
\[
                    P=tFK-eDGH-fFD_6 .
\]
Include the remainder upon division by
\(D\), the two endpoint values of the
Jacobi remainder, and its three-column
minors with the quotient.
Each degree-four coefficient matrix has
rank 15/15. As before, this gives a full
rank number-field matrix and contradicts
\(t=1\).
The exact checker
`check_distinct_middle_both_proper_single_zero_exceptional`
verifies the three triangular bases and
all residue guards and ranks using the
shared scalar recovery and hull routines.

There is a useful consequence for the
actual split inventory. The zero literal
label cannot be split. If it were split,
its left zero read, \(G(0)=0\), and its
nonzero cubic read would give \(p_{\rm cubic}(0)=0\).
The forward primitive also has \(R(0)=0\),
so its left zero read would make its
cubic coefficient zero there. By the
rigid coefficient allocation this gives
\(q_{\rm cubic}(0)=0\), impossible at a
split label. Nor can zero be complete on
the right, since that would require
\(H(0)=0\), just excluded. Therefore
zero is complete on the left.
Every additional proper complete-left
label would be a common root of \(F\)
and \(F'=G\), hence a multiple root
of the proper cubic. The third exclusion
rules these out. Thus **exactly one label
is complete on the left**, namely zero.

The opposite endpoint one cannot be
complete on the left because \(F'(1)\ne0\).
If \(\beta=0\), reflection of the split
argument prohibits it from being split,
so it must be complete on the right.
If \(\beta\ne0\), \(T(1)\ne0\) prohibits a
complete-right label, so one must be split.
In the inventory notation of the common
module reduction, the remaining single-zero
case consequently has \(s+k=6\) and
\(\deg P_R=k\). These are necessary
restrictions only; the generic single-zero
curve is not yet excluded.

### A single vanishing opposite endpoint: both middle partners on the left

In the single-zero case just reduced,
the inventory allows \(k=0,1,2\).
The case \(k=2\) is impossible.

Indeed, both proper middle labels must
then be roots of the forward primitive,
since its correction is zero.
Scale the forward polynomial by the
nonzero product \(P=xy\).
The cubic factor of \(F\) can now be
written in terms of \(D=X^2-SX+P\):
\[
                    F=X^2(X-1)D(qX-1),
           \qquad S=x+y,quad P=xy.
\]
Here \(q\ne0\), and the scaled quadratic
coefficient of \(F\) is \(P\).
This removes the four normalized
coefficients in favor of three parameters
\(q,S,P\).

Use the six scalar moment maximal minors
on this polynomial. Also, at either root
of \(D\), the forward second-primitive
identity becomes
\(JF=k XD_6\), for a common scalar \(k\).
Thus the two remainders of \(JF\) and
\(XD_6\) modulo \(D\) must be proportional;
their 2-by-2 coefficient determinant
vanishes. Finally, the coefficient of
\(X\) fixes the terminal-axis coefficient
in the scaled identity, so the four
columns given by the coefficients of
\[
              F,\quad XF,\quad -JF,
              \quad DF'-2P^2XD_6/D_6(0)
\]
have rank at most three.

These equations involve only \(q,S,P\),
with the nonzero product
\[
             qP(1-S+P)(S^2-4P)
\]
guarding exactly the leading coefficient
and the two proper distinct middle
labels. Remove only factors of this
guard from the maximal minors, and
adjoin an inverse for it. The ideal
over the rationals is the unit ideal.

The replay
`check_distinct_middle_both_proper_single_zero_both_left`
builds the equations and computes
the exact rational standard basis.
It uses Singular when available
(`RK_SINGULAR` can specify its executable),
or the rational SymPy Groebner implementation
otherwise. The Singular exact replay
returns the basis \(\{1\}\).
Thus in the single-zero branch there
are only the two remaining inventories
\(k=0,1\). No finite-field point
enumeration is used for this exclusion.

### A single vanishing opposite endpoint: one middle partner on the left

The inventory \(k=1\) is likewise impossible.
Name the middle label with its partner
on the left \(x\), and the other label
\(y\). Since \(R=F\), we have \(F(x)=0\).
After scaling the normalized model by
\(x\ne0\), write
\[
 F=X^2(X-1)(X-x)(qX^2+rX+1),\qquad q\ne0 .
\]
Its coefficient of \(X^2\) is \(x\).
We retain the six joint scalar moments
and the primitive relation. The latter
uses the coefficient columns of
\[
 F,\quad XF,\quad -JF,\quad
 (X-x)(X-y)F'-2x^2yXD_6/D_6(0).
\]
The first three columns in powers
two, three and seven have determinant
\(4x^2q/21\). Eliminate their coefficients
using this nonsingular matrix.
The three remaining equations are affine
in \(y\), so their two-column coefficient
matrix has rank at most one.

Use the six moment maximal minors
and these three 2-by-2 minors.
Divide out only factors of the nonzero
product \(qx(x-1)\), and adjoin an
inverse for that product.
This gives a rational ideal in the
four variables \((z,q,r,x)\).
The exact quotient is zero-dimensional
of vector-space dimension 150.

For computational efficiency we use
a rational univariate parametrization
in \(x\), but independently verify
that it exhausts the quotient:
its polynomial in \(x\) is irreducible
of degree 150; the denominator of its
coordinate representations is invertible
in that field; and exact substitution,
after clearing that denominator, makes
every original generator vanish.
These facts give a surjection from the
original rational quotient onto the
degree-150 field (the image contains
its generator \(x\)). The independently
computed dimension 150 implies this
surjection is an isomorphism.
Thus the parametrization omits no
algebraic candidate.

The good residue \(x=140\) modulo 1009
then gives normalized scalar data with
\(S=150\), \(P=391\).
Recover the two center parameters and
the opposite primitive from their
full-rank linear systems.
As \(\alpha=0\), the hull polynomial
has three homogeneous coordinates:
\[
             P_{\rm hull}=tFK-eDGH-fFD_6 .
\]
Its degree-four hull and middle-partner
remainder equations have coefficient
rank 15/15 in this residue, hence full
rank in the original number field.
This contradicts \(t=1\).

The replay
`check_distinct_middle_both_proper_single_zero_one_left`
uses Singular for the exact rational
quotient dimension, msolve for fast
generation of the parametrization
(`RK_MSOLVE` can specify its executable),
and FLINT for the independent exact
substitution checks. The checker
can also use a rational Groebner/
FGLM fallback, which is substantially
slower. This is not a conclusion
based on finite-field nonexistence
or on unchecked modular reconstruction.

Only \(k=0\) remains in the single-zero
case: zero complete on the left, no
complete right label, both proper
middle partners on the right.

### Fixed nonsingular pivots on the single-zero regular curve

Two further finite exclusions simplify the
last single-zero inventory's elimination.
In the normalized coefficients
\(F=X^2+aX^3+bX^4+(-1-a-b-d)X^5+dX^6\),
let \(T\) be the three-row projected
primitive pencil used above, and \(M\) the
six-row moment matrix in its fixed row order.

First, the determinant of the first two rows
of the center-parameter columns of \(T\) is
nonzero. To see this, append its zero equation
(with the known nonzero factor \(d\) removed)
to the six-moment maximal minors and the
inverse variable for \(d\).
The resulting exact triangular basis has
two irreducible factors of degrees 14 and 45
in \(d\). At the degree-14 factor, the
good residue \((1009,709)\) gives full
single-correction hull rank 15/15.
At the degree-45 factor, exact reduction
in that number field shows that
**all three** two-row minors of the
center-parameter columns vanish,
contradicting the consistent-pencil rank
requirement already established.
Thus the first two-row pivot is valid
on the whole remaining single-zero curve.

Second, the first four rows and first four
columns of \(M\) give a nonsingular minor.
Appending its vanishing to the moment
equations gives a triangular basis with
four rational values
\(d=12,33/2,22,143/5\), and two
irreducible factors of degrees 10 and 30.
The four rational models have opposite
kernels spanned respectively by
\(X-1,(X-1)^2,(X-1)^3,(X-1)^4\),
incompatible with degree five.
The degree-10 and degree-30 factors
have full hull ranks 15/15 at residues
\((1009,923)\) and \((1013,732)\).
Therefore the first four-row cofactor
vector is nonzero with nonzero highest
coefficient, and suffices to recover
the opposite model throughout the
remaining single-zero chart.

The two exact replays
`check_distinct_middle_both_proper_single_zero_pivot`
and
`check_distinct_middle_both_proper_single_zero_moment_pivot`
verify the triangular bases, all factors,
deficient-center identities and the
three number-field rank certificates.
These results permit a single rational
coordinate chart for the remaining
both-right partner case instead of a
union over pivot possibilities.

### A single vanishing opposite endpoint: the last both-right inventory

The remaining single-zero case has both
middle partners on the right, zero
complete on the left, and no complete
right label. One is split, so
\(\beta\ne0\), although the following
elimination does not need this last
nonzero guard.

The two proper middle labels are roots
of \(T=K-\beta D_6\). Consequently the
two remainders of \(K,D_6\) modulo
\(D=X^2-SX+P\) must be proportional.
We compute this determinant on the
single-zero moment curve, using the
two now-fixed nonsingular pivots.

Specifically, write
\[
 F=X^2+aX^3+bX^4-(1+a+b+d)X^5+dX^6.
\]
The first two projected primitive rows
give \(S=s/\Delta\), \(P=p/\Delta\),
with \(\Delta\ne0\); the opposite model
is the signed cofactor vector of the
first four moment rows. The coefficient
of its highest power is nonzero.
Compute remainders of \(K,D_6\) by
homogeneous Horner recursion, using
\(\Delta X^2=sX-p\), then take their
two-column determinant.
After removing only factors of the
nonzero \(\Delta\), this gives a
necessary polynomial equation
\(E(a,b,d)=0\) of total degree 29.

A direct exact elimination of this
relatively large polynomial is avoidable.
Instead consider the moment ideal
\(I\) over \(\mathbb Q(d)[a,b]\).
Its rational standard basis has
quotient dimension 12. In its
standard-monomial basis, form the
multiplication matrix of \(E\).
The lifts of the basis generators
into the original moment ideal are
verified by exact polynomial
multiplication. Specialization of
these identities and of the
basis divisions is valid when
\[
 d\bigl(2430d^2-130977d+847847\bigr)
  \bigl(2430d^3+2166021d^2+17177160d-716430715\bigr)
 \ne0.
\]
Indeed, the checker verifies that
every nonconstant coefficient
denominator, lift denominator and
leading coefficient needed for
these exact divisions has factors
only among these three polynomials.
In particular this argument does
not assume the specialized
standard-monomial basis remains a
basis of the specialized ideal.

At any actual candidate outside
these guards the monomial
evaluation vector is nonzero
(it includes the constant one).
The multiplication relations of
\(E\), together with \(E=0\),
make it a left kernel vector of
the specialized matrix. Clear its
row denominators and compute the
integer polynomial determinant by
fraction-free elimination. Its
degree is 678, and the irreducible
factor degrees and multiplicities
are
\[
 (1,299),\ (2,12),\ (10,1),\ (14,5),
 \ (30,1),\ (245,1).
\]
The linear factor is \(d\); the
quadratic is the guard above.
The factors of degrees 10 and 30
are exactly the projected
moment-pivot factors, and the
degree-14 factor is exactly the
projected center-pivot factor.
Equality of the normalized
irreducible polynomials, rather
than just their degrees, is
checked.

It remains to exclude the two
nonliteral guard factors and all
four remaining norm factors.
A root of a projected pivot
factor does not by itself imply
that the particular moment model
has that failed pivot. The entire
fiber must be treated.
For each guard, add its equation
directly to the original moment
minors, without using the norm.
The exact lexicographic bases
have irreducible degrees 24
and 36, in \(a\), respectively.
At residues \((1013,999)\) and
\((1019,227)\) their recovered
scalar models give degree-four
homogeneous hull ranks 15/15.
Both are impossible.

For each remaining norm factor, use
the exact lexicographic basis
of the moment ideal over
\(\mathbb Q(d)\), whose lifts
into the original ideal have
denominators supported only at
\(d=0\). It consists of a
degree-twelve polynomial in
\(b\) and a second polynomial
linear in \(a\) with coefficient
depending only on \(d\).
At the good residue
\(d=874\) modulo 1019, both
leading coefficients are nonzero.
Thus in the degree-245 number
field the first polynomial can
be made monic, and the second
eliminates \(a\).

Substitution of that expression
for \(a\) into \(E\) gives a
multiplication map in the finite
free algebra defined by the
monic degree-twelve polynomial.
At the indicated residue, the
gcd has degree one. Therefore
the corresponding multiplication
matrix has rank at least eleven
in the original number field.
An actual solution requires a
nonzero quotient, hence that
quotient has dimension exactly
one. Its normalized evaluation
functional is determined by a
nonzero residue minor, since the
residue gcd is linear. The
possible normalized coefficients
therefore reduce to
\[
                  (a,b,c,d)=(652,938,592,874).
\]
Recover the center parameters
and the opposite polynomial
using the same exact linear
systems as above. At this
residue the hull equations in
\((t,e,f)\), with
\(P_{\rm hull}=tFK-eDGH-fFD_6\),
again have degree-four rank
15/15. The full rank in the
original number field contradicts
\(t=1\).

For degrees 10, 14 and 30,
use respectively the residues
\((1009,923)\), \((1009,709)\),
and \((1013,732)\) in the same
lex basis and multiplication
quotient. The residue gcd degree
is one in each case, and the
recovered models have hull rank
15/15. Thus all fibers, including
any possible models with a
nonzero pivot over those three
projected factors, are excluded.

The exact replay
`check_distinct_middle_both_proper_single_zero_both_right`
constructs the moment-basis lifts,
the norm matrix and polynomial
determinant, verifies its factor
identifications, handles both
guard fields, and checks every remaining
residue quotient and hull rank. It requires Singular
for the exact rational-function
basis calculations, with
`RK_SINGULAR` as the optional
executable override; FLINT is
used for the polynomial
fraction-free determinant.
There is no unchecked rational
parametrization or inference
from an empty finite-field
point set.

Together with the preceding
exclusions, this eliminates
**every single-zero opposite
endpoint configuration** in the
adjacent distinct middle-clock
chart. Simultaneously zero
opposite endpoint values were
also excluded earlier. The
remaining proper nonmonomial
chart therefore has both
\(F(1)\ne0\) and \(K(0)\ne0\).
The unrestricted DIRK14 bound
is not changed by this scoped
result.

### Both opposite endpoint values nonzero: a derivative exception

In the remaining proper nonmonomial
chart, both \(F(1)\) and \(K(0)\)
are nonzero. The two correction
constants are therefore either both
zero, or fixed at
\[
               \alpha=F(1)/D_6(1),\qquad
               \beta=K(0)/D_6(0).
\]
In either case the two opposite
endpoint derivatives cannot both
vanish.

To check the simultaneous condition
\(F'(1)=H(0)=0\), put
\[
 F=X^2+aX^3+bX^4-
       \frac{2+3a+4b+6d}{5}X^5+dX^6.
\]
The second condition removes the
constant coefficient of the opposite
quartic \(H/(X-1)\).
The maximal minors of the
restricted six-row moment matrix,
with an inverse for \(d\),
give a triangular exact rational
basis whose univariate polynomial
in \(d\) is irreducible of degree
twenty.
At the good residue \((1013,634)\)
recover the scalar models and
middle-label parameters as before.
In each of the two correction
choices, the degree-four binary
hull coefficient matrix, including
the middle-label remainder,
has rank 5/5. This contradicts
the nonzero homogeneous leading
coordinate in both cases.

The exact replay
`check_distinct_middle_both_proper_opposite_derivatives`
verifies this finite-field rank
lift from the rational number
field. In particular, when
the corrections are fixed and
nonzero, zero cannot be complete
on the left and one cannot be
complete on the right. If they
were both complete on the
opposite sides, then \(H(0)=0\)
and \(F'(1)=0\), just excluded.
Thus at least one of the two
literal labels must be split in
that correction case.

### Endpoint inventory when neither opposite value vanishes

The zero-correction choice in the
remaining proper nonmonomial chart
also determines the orientation
of both literal labels.
If \(\alpha=\beta=0\), the same
split-read argument used above
prohibits zero from being split.
It cannot be complete on the
right, because \(T(0)=K(0)\ne0\).
Hence zero is complete on the
left. By reflection, one is
complete on the right.
The inventory therefore has
\(\deg P_L\ge1\), \(\deg P_R\ge1\).
Of the earlier seven inventories,
only
\[
                       (s,k)=(3,1),(4,0),(4,2),(5,1)
\]
remain for the zero-correction
choice.

In particular, if both proper
middle partners are on the
same side, the opposite side
has two complete pairs, one
at its literal endpoint and
one proper. Its scalar primitive
has a multiple root at that
proper complete label: both
the primitive and its derivative
vanish there. In the three-split
inventory both scalar primitives
have an additional proper
multiple root. These restrictions
are useful when cutting the
regular moment surface, and do
not invoke a new numerical
assumption.

For the nonzero fixed-correction
choice, the two literal labels
cannot be complete on their
respective anchored sides, as
above. The simultaneous opposite
derivative exclusion shows they
cannot both be complete on the
opposite sides either. Thus at
least one literal label must
be split. No whole nonzero-value
correction choice has yet been
excluded.

### Fixed pivots on the remaining one-derivative-zero curve

The previous endpoint derivative exception
excludes two wrong-side literal complete
pairs when the corrections are fixed.
For a single wrong-side pair, reflection
allows us to take \(F'(1)=0\).
On this curve we can fix the same
two nonsingular pivots as in the
single-zero opposite-value analysis.

Use the normalized polynomial
\[
 F=X^2+aX^3+bX^4-
       \frac{2+3a+4b+6d}{5}X^5+dX^6.
\]
Appending the zero equation for the
first center pivot to the moment
maximal minors and inverse for
\(d\) again yields an exact
triangular basis with irreducible
factors of degrees 14 and 45.
At the degree-14 factor, the good
residue \((1009,531)\) gives
binary hull ranks 5/5 for each
of the two correction choices.
The degree-45 factor makes all
three two-row center minors
vanish identically in its number
field, contradicting the previously
proved consistent-pencil rank.

Similarly, append the first
four-by-four moment pivot's zero
equation. The four rational
factor roots are
\(10,55/4,55/3,143/6\);
their opposite model kernels
are again spanned by respective
powers one through four of
\(X-1\), of insufficient degree.
The other irreducible factors
have degrees 10 and 30, with
good residues \((1009,511)\)
and \((1019,596)\) and binary
hull ranks 5/5 for both correction
choices. Thus neither pivot
vanishes in the remaining
derivative-zero chart.

These are the same pivot
replay functions as for the
single-zero value curve,
with the derivative parametrization
selected. The exact triangular
bases and finite-field rank
lifts have been checked.
This prepares a single coordinate
chart for eliminating the
one-derivative-zero inventory;
it does not yet eliminate that
inventory entirely.


### Exclusion of the one-derivative-zero curve

The two simultaneous remainder equations
give a simpler finite-algebra argument
than a separate root classification in
each correction case. On the normalized
curve above, retain the same two fixed
pivots and abbreviate the complementary
primitives by
\[
 R=F-\alpha D_6,\qquad T=K-\beta D_6.
\]
In the zero-correction case, divide
\(R,T\) by \(X^2,(X-1)^2\), respectively.
For the fixed corrections divide them
by \(X-1,X\), respectively.
Neither division changes the required
vanishing of their product at the two
distinct proper middle labels. Thus
the product of the two quotients is
divisible by \(D\).

For each quotient, calculate its
homogeneous remainder \((U,V)\)
using the recursion
\[
 (U,V,Z)\longmapsto
 (cZ-pV,\ \Delta U+sV,\ \Delta Z)
\]
for successive polynomial coefficients
\(c\), starting at \((0,0,1)\).
This computes the remainder with a
common power of the nonzero \(\Delta\),
where \(S=s/\Delta\), \(P=p/\Delta\).
If \((A_0,A_1)\), \((B_0,B_1)\) denote
the two remainders, the required product
remainder gives both equations
\[
 \begin{aligned}
 E_0&=\Delta A_0B_0-pA_1B_1=0,\\
 E_1&=\Delta(A_0B_1+A_1B_0)+sA_1B_1=0.
 \end{aligned}
\]
No expanded multivariate product or
rational parametrization is necessary:
the same Horner recurrence can be
performed directly in the finite
moment algebra.

As in the single-zero value case,
the moment ideal over \(\mathbb Q(d)\)
has a standard-monomial basis of
dimension 12. The exact lifts,
division coefficients and row
denominators are guarded by
\[
 d(3672d^2-371371d+3006003)
 (2916d^3+3548259d^2+49384335d-1432861430)
 \ne0.
\]
Outside this locus the two integer
determinants of multiplication by
\(E_0,E_1\) must both vanish. Their
degrees are 1096 and 1118 for
zero corrections, or 1320 and
1320 for fixed corrections. Their
gcd has irreducible factor degrees
and multiplicities
\[
 \begin{array}{c|rrrrrr}
 &1&2&10&14&30&45\\ \hline
 \alpha=\beta=0&478&12&1&9&1&2\\
 \alpha\beta\ne0&572&12&1&11&1&2
 \end{array}
\]
with the same degree-one and
degree-two guard factors and the
same four projected pivot factors
of degrees 10, 14, 30 and 45
in both rows. In particular the
two high-degree regular factors
of the separate norms are not
shared, so no high-degree field
construction is required.

The exceptional quadratic and
cubic guard fibers themselves
have exact irreducible triangular
presentations of degrees 24 and
36, respectively. At the good
residues \((1021,671)\) and
\((1009,663)\) in the variable
\(a\), both binary hull ranks
are 5/5.

For every remaining norm factor,
the exact lifted lex relations
give a monic degree-twelve
algebra in \(b\) and express
\(a\) in that algebra. Specialize
at the following good residues
in \(d\):
\[
 \begin{array}{c|rrrr}
 \text{factor degree}&10&14&30&45\\
 \text{prime}&1009&1009&1019&1013\\
 d&511&531&596&832
 \end{array}
\]
In all eight checks (four factors,
two correction choices) the gcd
of the degree-twelve polynomial
and the two remainders has degree
one. The common quotient over
the corresponding number field
has dimension at most one, by
rank at the good residue. Any
actual model would give a nonzero
quotient, hence dimension one.
For degrees 10, 14 and 30 the
recovered models have binary
hull rank 5/5, excluding them.

For degree 45, the exact
triangular basis of the failed
center pivot already supplies a
point with \(\Delta=0\) over
that number field. At that point,
both homogeneous product
remainders necessarily vanish:
after the first two Horner steps
\(U=V=Z=0\) when \(\Delta=0\).
The common quotient has dimension
at most one, so the known
deficient-center point is its
only point. It is excluded by the
consistent-pencil rank condition.
This explicitly accounts for
the entire norm fiber, not only
the branch that originally
produced the degree-45 factor.

The shared exact norm checker
verifies these facts, including
polynomial factor identities,
lifts and all residue ranks.
Thus \(F'(1)=0\) is impossible
in either correction choice in
the remaining adjacent-distinct
proper nonmonomial chart.
Reflection excludes \(H(0)=0\)
as well. In the fixed nonzero
correction case neither literal
label can be a complete pair on
either side, so **both literal
labels must be split**. Their
left and right zero reads imply
\(p_{\rm cubic}(0)=0\) and
\(q_{\rm cubic}(1)=0\), respectively,
because the scalar fifths vanish
at their own anchored endpoints
and the active cubic reads are
nonzero. Neither literal is a
complete label, so the degree
bounds on these nonzero quadratic
coefficients imply
\(\deg P_L,\deg P_R\le1\).
The remaining fixed-correction
inventories are therefore only
\[
                 (s,k)=(5,1),(6,0),(6,2),(7,1).
\]
The unrestricted order-14 DIRK
stage-count interval remains
20--21.

### Zero corrections: proper complete clocks at Jacobi roots

A further restriction on the
zero-correction inventories follows
from the same finite-fiber test.
Suppose a proper label \(z\) is
complete on the left. Then \(F(z)\)
and \(F'(z)\) vanish. Up to a
nonzero normalization,
\[
        F=X^2(X-z)^2(qX^2+rX+1),
        \qquad qz(z-1)\ne0.
\]
The two proper distinct middle
labels are different from \(z\).
Hence the necessary product
divisibility is
\[
                  D\mid(qX^2+rX+1)K/(X-1)^2 .
\]
Here the quotient by \((X-1)^2\)
is polynomial, since the opposite
primitive has a double root at
one. Use the same two homogeneous
remainder equations as on the
derivative-zero curve, with the
center pencil normalized by
\(F_2=z^2\). Clearing the center
denominators introduces only
\(40qz^6\). These equations
remain necessary when the chosen
pivot vanishes (the scaled
remainders then vanish), or the
chosen cofactor vector is zero.

In particular, a proper complete
label cannot be a root of either
of the following shifted Jacobi
polynomials:
\[
                  P_5^{(2,2)}(2z-1),
                  \qquad P_5^{(3,1)}(2z-1).
\]
For the three irreducible factors
of degrees 1, 4 and 5, respectively,
the exact rational moment bases
give triangular fibers of degrees
14, 14 and 13 in \(r\), with
\(q\) recovered linearly. The
three good residues in \(z\) are
\((1009,505)\), \((1019,1015)\)
and \((1009,433)\). In each, the
gcd of the fiber polynomial and
both homogeneous product
remainders has degree **zero**.
This is a full-rank finite-algebra
certificate; it proves the exact
number-field quotient is zero,
not merely the absence of points
over the residue field. Reflection
gives the corresponding right
complete-label exclusions.

The checker
`check_distinct_middle_both_proper_repeated_root_jacobi`
uses the same residue quotient
routine as the two preceding
curve checks. It verifies the
exact membership of the triangular
relations and all three gcds. The generic proper
complete-label curve, and the
unrestricted stage bound, remain
open.

### Zero corrections: the three-split inventory

The zero-correction inventory \((s,k)=(3,1)\)
has precisely one proper complete clock
on the left, and one middle partner on
the left. Use the repeated-root
parametrization above for the complete
clock \(z\). Write \(Q=qX^2+rX+1\).
The middle label on the left differs
from \(0,1,z\), and its zero primitive
value therefore forces \(Q\) to have
a common root with \(D\).

Let \(\Delta,s_0,p_0\) be the cleared
center determinant and Cramer
numerators, so that at a nonzero
pivot \(S=s_0/\Delta\) and
\(P=p_0/\Delta\). Set
\[
  A_0=\Delta-qp_0,\qquad
  B_0=qs_0+r\Delta.
\]
The remainder of \(\Delta Q\) modulo
\(D=X^2-SX+P\) is \(A_0+B_0X\).
The common root forces
\[
 E\coloneqq\Delta A_0^2+s_0A_0B_0+p_0B_0^2=0.
\]
This remains necessary at \(\Delta=0\),
when the two surviving terms cancel
identically. The two homogeneous
product-remainder equations for
\(D\mid QK/(X-1)^2\) are also necessary.

Over \(\mathbb Q(z)\) the moment ideal
in \(q,r\) has standard-monomial
dimension 15. Exact basis lifts and
reverse reduction of the original
generators establish equality with
the moment ideal. All denominators
and leading coefficients needed for
division are guarded by
\[
 z(2z-1)(143z^4-286z^3+187z^2-44z+3)
 (1001z^5-2145z^4+1650z^3-550z^2+75z-3).
\]
The specialization of the basis is
therefore a standard basis outside
these factors: its leading monomials
and the zero reductions of its
S-polynomials persist. The original
ideal has the same specialization by
the two verified inclusions. These
exceptional factors are already
excluded by \(z\ne0\) and the Jacobi
fiber checks above.

Clearing the guarded row denominators
in the multiplication matrix of
\(E\) gives a determinant of degree
2843. Its four guard factors have
degree/multiplicity pairs
\((1,116),(1,220),(4,220),(5,206)\).
For the six other irreducible factors,
the lifted lex relations recover
\(q\) linearly in a degree-15
quotient in \(r\). The following table
gives the good residues and the
degrees of the gcd with the two
product remainders.

| Factor degree | Multiplicity | Prime | Residue of \(z\) | Gcd degree |
|---:|---:|---:|---:|---:|
| 5 | 1 | 1013 | 1006 | 0 |
| 10 | 1 | 1019 | 368 | 0 |
| 10 | 2 | 1009 | 723 | 0 |
| 45 | 3 | 1009 | 1001 | 1 |
| 150 | 1 | 1013 | 891 | 1 |
| 277 | 1 | 1019 | 793 | 0 |

A zero gcd proves the exact
number-field quotient vanishes:
the residue calculation is a
full-rank multiplication-matrix
test. The degree-45 factor has
quotient dimension at most one;
if it has an actual point, that
point specializes to \((q,r)=(473,237)\).
Its binary hull has rank 5/5,
excluding it as well.

The degree-150 factor requires
a different argument, since the
chosen center determinant is
zero at the good residue. The
norm of multiplication by
\(\Delta\) in the same guarded
finite algebra has degree 961 and
shares this very irreducible factor
with the first norm. Thus in the
degree-150 field, multiplication
by \(\Delta\) is singular; in the
specialized, nonzero finite algebra,
there exists a point over the
algebraic closure with \(\Delta=0\).
At such a point both homogeneous
product remainders vanish (their
Horner recurrences become zero
after two steps).

But the quotient with those two
remainder equations has dimension
at most one by the residue gcd.
The existence of the determinant-zero
point implies the quotient has
dimension exactly one, and every
candidate is this point. Its residue
has \((q,r)=(168,765)\) and
\((\Delta,s_0,p_0)=(0,984,64)\).
The nonzero Cramer numerator
proves inconsistency of the first
two center equations at the exact
point with zero determinant, since
a consistent pair would have both
numerators zero.

In fact the argument excludes the scalar
equation \(E=0\) itself on every
remaining zero-correction curve with
a proper complete left clock. Since
\(E=0\) automatically if \(\Delta=0\), the
first center pivot is nonzero throughout
that curve. Also \(D\) and \(Q\) are
coprime. In particular this excludes **the entire
three-split inventory** when both
corrections vanish. The checker
`check_distinct_middle_both_proper_repeated_root_one_left`
uses the same exact finite-algebra
norm and residue routines as the
earlier endpoint curves, with
dimension 15 instead of 12.
The remaining zero-correction
inventories in the present regular
proper chart are \((4,0),(4,2),(5,1)\).
The unrestricted DIRK14 interval
remains 20--21.

### Zero corrections: the two four-split inventories

It remains to test the case of a
proper complete left label and both
middle partners on the right,
\((s,k)=(4,0)\). Reflection gives
\((4,2)\). Use the same repeated-root
moment curve. Now both middle labels
annihilate \(K\), so
\[
                       D\mid K/(X-1)^2 .
\]
In the preceding calculation we
proved that the first center pivot
\(\Delta\) cannot vanish anywhere
on this curve. For the homogeneous
Horner remainder of the quartic
\(K/(X-1)^2\), both coefficients
are divisible by \(\Delta\) as
polynomials. Consequently its first
coefficient divided by \(\Delta\)
is a necessary polynomial equation.
No additional parameter or
specialization guard is needed.

In the same 15-dimensional moment
algebra the norm of this equation
has degree 3591. The factors
outside the four excluded guards
have degrees and multiplicities
\((5,6),(45,3),(132,1),(540,1)\).
The degree-45 factor is the same
one excluded over the entire
fiber by the preceding norm.
For the remaining factors, the
lifted degree-15 lex relation
and linear recovery of \(q\) give
the following residue tests,
using the two remainders of
\(K/(X-1)^2\) alone.

| Factor degree | Prime | Residue of \(z\) | Gcd degree |
|---:|---:|---:|---:|
| 132 | 1009 | 421 | 1 |
| 540 | 1009 | 976 | 0 |
| 5 | 1009 | 858 | 6 |

The degree-540 quotient is zero.
The degree-132 quotient has
dimension at most one, and its
possible point has residue
\((q,r)=(408,923)\). Its binary
hull has rank 5/5, excluding this
fiber.

For degree five, the first
opposite cofactor vector was
constructed from moment rows
\((0,1,2,3)\) (zero-based
indexing). Its vanishing on
some of the moment fiber is
not a contradiction. Construct
a second cofactor vector from
rows \((0,1,3,4)\). The actual
opposite model satisfies the
two remainder equations for
both vectors, including when
one vector is zero. At the same
good residue the gcd of the
two residue quotient polynomials
is 1. Equivalently the combined
multiplication images fill the
whole 15-dimensional fiber
algebra. Thus this entire
degree-five fiber is impossible,
without requiring one particular
cofactor to be nonzero.

The exact replay
`check_distinct_middle_both_proper_repeated_root_both_right`
shares the guarded norm and
triangular residue routines,
and consumes the previously
verified norm to identify the
already excluded fiber factors.
This closes both four-split
inventories by reflection. **Only
\((s,k)=(5,1)\) remains in the
zero-correction adjacent
distinct-middle regular proper
chart.** The fixed-correction
inventories and unrestricted
order-14 DIRK stage interval
are unchanged.

### The middle labels determine the Jacobi hull

There is a simpler form of the
binary hull test in every remaining
chart with distinct proper middle
labels. The proper numerical
clocks are the seven roots of
\[
            T_\Lambda=(X-\tau)D_6-\kappa D_5 .
\]
In particular \(D=(X-x)(X-y)\)
divides this polynomial. The
two active cubic values at
every numerical clock are
nonzero, with product
\(\eta D_6\); hence
\(D_6(x)D_6(y)\ne0\).
The equations at \(x,y\) give
\[
 x-\tau=\kappa D_5(x)/D_6(x),\qquad
 y-\tau=\kappa D_5(y)/D_6(y).
\]
Since \(x\ne y\), the two ratios
are different. Thus \(\tau,\kappa\)
are determined uniquely by \(D\)
without extracting either root.

Explicitly, represent the
remainders of \(D_6,D_5,XD_6\)
modulo \(D\) by their
two-dimensional coefficient
vectors \(a,b,c\). Then
\[
               [a\ b]\binom{\tau}{\kappa}=c
\]
is nonsingular. Cramer's rule
constructs the full clock hull,
up to its nonzero leading coefficient,
as
\[
 X(X-1)\bigl(\det(a,b)XD_6
             -\det(c,b)D_6
             -\det(a,c)D_5\bigr).
\]
The common primitive product
identity requires this degree-nine
polynomial to divide
\(RT-\delta DGH\). Consequently
the two coefficient vectors of
the remainders of \(RT\) and
\(DGH\) must be linearly dependent.
This is a **linear rank test in
the two homogeneous coefficients**
rather than a degree-four span
test of the three-column
Jacobi remainder equations.
It also respects the fact that
the hull parameters must give
the actual middle clocks.

The utility
`proper_scalar_fixed_hull_rank_mod`
implements this test. At the
degree-45 and degree-132
repeated-root residue fields above
it already gives rank two, so the
simpler condition alone suffices
for these two residue exclusions.
The test requires a good residue
of the two-by-two determinant;
a zero determinant at a chosen
prime is not an exclusion.
It applies to either correction
choice and any split inventory
with two distinct proper middle
clocks.

### The endpoint remainder conditions in the zero-correction branch are automatic

The two endpoint conditions in the
Jacobi remainder test do not add
any equations in the zero-correction
branch. For monic \(D_5,D_6\) and
an arbitrary polynomial \(P\) of
degree at most twelve, put
\[
 W\coloneqq\operatorname{rem}_{D_6}(D_5^{-1}P).
\]
The endpoint functionals are exactly
\[
 \begin{aligned}
 W(0)&=396P(0)-22176\int_0^1(1-X)P(X)\,dX,\\
 W(1)&=22176\int_0^1 XP(X)\,dX-396P(1).
 \end{aligned}
\]
In particular, they are ordinary
scalar moment functionals, not
independent nonlinear constraints.
Both identities are linear in
\(P\); the shared checker
`check_proper_hull_endpoint_functionals`
verifies the thirteen basis
monomials over the rationals.

For zero corrections use the two
polynomials \(P=FK\) and \(P=DGH\).
Both vanish at zero and one:
the forward primitive and fifth
vanish at zero, and the reflected
primitive and fifth vanish at one.
The already paid scalar pairings
include \(\int FK=\int XFK=0\)
and \(\int DGH=\int XDGH=0\).
Thus \(W(0)=W(1)=0\) holds for
each basis polynomial separately,
before any choice of the mixed
product coefficient. From
\(P=D_5W+D_6Y\) and nonzero
\(D_6(0),D_6(1)\), the same
is true of \(Y\).

Accordingly one may divide both
remainder and quotient by
\(X(X-1)\), and use degree at
most three and four, respectively,
in the fixed-hull coefficient
test. The earlier endpoint
equations may still be retained
in replay checks, but they
are redundant on this branch.
No assumption on the position
of any proper physical clock
relative to the integration
interval is used.

### Two low-degree linear tests for the five-split inventory

For the remaining zero-correction inventory
\((s,k)=(5,1)\), the literal labels are
complete on their respective sides, and
all five split labels are proper. Let
\(x\) be the middle label whose partner
is on the left. Thus \(F(x)=0\), and
\(D=(X-x)(X-y)\).

It is possible to use the proper
Jacobi hull without recovering its
parameters \(\tau,\kappa\).
Put \(P_0=FK\), \(P_1=-DGH\), and
write \(P_i=D_5 W_i+D_6 Y_i\) as
above. Each \(P_i\) vanishes at \(x\),
so
\[
 Z_i\coloneqq
 \frac{D_6(x)Y_i+D_5(x)W_i}{X-x}
\]
is a polynomial. Since
\(x-\tau=\kappa D_5(x)/D_6(x)\),
the actual primitive product condition
implies
\[
 Z_0+\delta Z_1
 =-\frac{D_6(x)}{\kappa}(W_0+\delta W_1).
\]
Here \(\kappa\ne0\), since the two
distinct proper middle labels have
different Jacobi ratios. The endpoint
functional identities prove that each
\(W_i,Z_i\) vanishes at both literal
endpoints. Consequently the four
degree-at-most-three polynomials
\[
 \frac{W_0}{X(X-1)},\quad
 \frac{W_1}{X(X-1)},\quad
 \frac{Z_0}{X(X-1)},\quad
 \frac{Z_1}{X(X-1)}
\]
are linearly dependent. Their
four-by-four coefficient determinant
is a necessary scalar equation.
Unlike the fixed-hull test, this
condition only uses one middle clock
and does not evaluate the Jacobi
polynomials at the other clock.

There is also a separate test that
uses only the forward primitive and
the chronology of the five split
pairs. Write
\[
 f\coloneqq\frac{F}{X(X-x)},\qquad
 g\coloneqq\frac{G}{X}.
\]
The first quotient is polynomial
since \(x\) is a zero primitive read,
and both have degree at most four.
The genuine left zero reads give
\(Rp-GS=0\) at every proper split
clock. Here
\[
 R=F,\qquad p=Xp_0,\qquad
 S=X(X-x)s_0,\qquad
 \deg p_0,\deg s_0\le1.
\]
Since \(X^2(X-x)\) is nonzero at
these five clocks, their monic
hull \(Q\) divides
\(fp_0-gs_0\). The degree is
at most five, so for some real
constant \(c\),
\[
 Dfp_0-Dgs_0=cT_\Lambda
 \in\operatorname{span}(D_5,D_6,XD_6).
\]
The quotient projection
\(P\mapsto (P\bmod D_6)\bmod D_5\)
has exactly this kernel in degree
at most seven. The four projected
columns from
\[
                    Df,\quad XDf,\quad Dg,\quad XDg
\]
must therefore be dependent in
the five-dimensional coefficient
space. The relation is nonzero
because \(p_0\ne0\).
This rank obstruction only involves
the forward model and the middle
clocks; it does not require any
opposite cofactor reconstruction.

The utilities
`proper_scalar_one_middle_hull_rank_mod`
and `proper_scalar_left_split_rank_mod`
give the two linear tests at a
good residue. These are necessary
conditions, not an exclusion of
the last five-split inventory.

### The split-pencil kernels determine the cubic coefficients

In the same five-split inventory, the
left coefficient pencil has not just
rank at most three, but **exactly three**.
Moreover its kernel and the reflected
kernel must identify the same two
projective coefficient pairs. This gives
a way to reconstruct the individual
cubic coefficients without introducing
them as additional unknowns.

Write the actual left quotient relation
as
[
                    fp_0-gs_0=cQ.
]
Here (c
e0) by the nonzero
determinant of the fifth and sixth
columns. The rigid coefficient allocation
gives (s_0) proportional to the
opposite quotient (q_0). Thus (p_0,s_0)
are nonzero and coprime: a common root
would be a split label, contrary to the
shared-root restriction proved above.
At least one has degree one, since
otherwise the left side would have
degree at most four.

At each of the five split clocks, (f,g)
cannot both vanish. Indeed, the common
left anchor and middle factors are
nonzero at that clock. The two genuine
zero reads, with a nonzero cubic value,
would then give (p_0=s_0=0) there,
which is impossible.

Now take any pair ((p',s')) of
polynomials of degree at most one in
the four-column kernel. The polynomial
(D(fp'-gs')) belongs to the three-dimensional
Jacobi span and is divisible by (D).
The intersection of that span with
multiples of (D) is one-dimensional:
the two distinct proper middle clocks
determine the hull, as proved above.
Consequently (fp'-gs') is also a
multiple of (Q). At each split clock
the two coefficient pairs therefore have
zero determinant, since ((f,g)
e(0,0)).
The polynomial
[
                        p_0s'-s_0p'
]
has degree at most two and five distinct
roots. It is zero. Coprimality, together
with the exact degree-one allowance,
proves that ((p',s')) is a constant
multiple of ((p_0,s_0)). Hence the
kernel dimension is exactly one.

Reflection gives the same result for
the pencil with
[
 j=rac{K}{(X-1)(X-y)},qquad
 h=rac{H}{X-1}
]
in place of (f,g), with its kernel
represented by ((q_0,t_0)).
The rigid allocation (s_0=c_1q_0),
(t_0=c_2p_0), with (c_1,c_2
e0),
now gives two projective matching tests:
the first coefficient block of the left
kernel is proportional to the second
block of the right kernel, and the second
block of the left to the first of the right.
These are two two-by-two determinants
of coefficient vectors. The kernel vectors
can be taken as the signed maximal minors
of any three independent rows of each
pencil.

The utility
`proper_scalar_split_kernel_match_mod`
computes the ranks and these two cross
products at good residues, using the same
linear quotient projection as before.
A rank drop at a residue is not an exact
exclusion on its own. This is an exact
structural necessity for the regular
five-split zero-correction chart, not a
closure of that chart.


### A polynomial-division formulation of the split pencil

The actual scalar polynomials \(f,g\) in
the five-split chart are coprime as well.
A nonconstant common divisor would divide
\(fp_0-gs_0=cQ\), hence would have a
proper split clock as a root, but their
simultaneous vanishing there has just
been excluded. In particular, write
\(F=X^2(X-x)U\) as before,
where \(U\) has degree three. Then
\[
 f=XU,\qquad
 g=(3X-2x)U+X(X-x)U'.
\]
Because \(U(0)\ne0\) and \(x\ne0\),
coprimality implies \(U(x)\ne0\) and
that \(U\) is squarefree. Reflection
gives the same conclusion for the
opposite primitive. Repeated proper
primitive roots are thus excluded
in this inventory, even if they are
not numerical clocks.

The degree-four coprime pair \(f,g\)
also permits a scalar polynomial-division
formulation of the center test. For
\(\deg P\le6\), define
\[
 \ell(P)=[X^3]\operatorname{rem}_g(f^{-1}P),
\]
where the inverse is in the quotient
by \(g\). Then
\[
 P=fa-gb,\quad\deg a,\deg b\le2
 \quad\Longleftrightarrow\quad
 \ell(P)=0.
\]
Indeed the unique possible \(a\) of
degree below four is the indicated
remainder. Its degree is at most two
exactly when \(\ell(P)=0\). In that
case \(b=(fa-P)/g\) has degree at most
two. This is the degree-six version
of the split-pencil condition.

Put
\[
 B_x=\frac{D_6(x)D_5-D_5(x)D_6}{X-x}.
\]
The full proper hull divided by
\(X-x\) is \(D_6-\kappa B_x/D_6(x)\).
The actual split relation, multiplied
by \(X-y\), expresses this polynomial
as \(fa-gb\) with both coefficient
polynomials divisible by \(X-y\).
In particular
\[
 D_6(x)\ell(D_6)-\kappa\ell(B_x)=0.
\]
When \(\ell(B_x)\ne0\), this determines
\(\kappa\) from the forward primitive and
one proper middle clock alone, without
the second-primitive center pencil or
opposite cofactor. With this value,
recover \(a,b\) by the two polynomial
divisions above. Their gcd must have
the other proper middle clock as a
root; in fact that gcd is proportional
to \(X-y\), since the actual
\(p_0,s_0\) are coprime.

If \(\ell(B_x)=0\), necessarily
\(\ell(D_6)=0\); that deficient case
must be retained. No nonzero
division is justified there. The new
criterion is a necessary consequence
of the actual split chronology,
not a completed exclusion.


### The middle-clock equations are bilateral moment conditions

The forward and reflected second-primitive
compatibility conditions are not independent.
In the present nonmonomial regular chart
they are equivalent to three scalar moment
equations. This explains their otherwise
rather intricate common dependence on the
middle clock polynomial.

Let \(J P(X)=\int_0^X P\) and
\(J^\ast P(X)=\int_X^1 P\).
As above \(F=JG\), \(K=J^\ast H\).
Consider the three linear functionals
\[
 P\longmapsto
 \left(\int_0^1 PH,\ \int_0^1 PXH,\
                         \int_0^1 PK\right)
\]
on \(X\mathbb R[X]_{\le6}\), a space of
dimension seven. They are independent:
\(H,XH,K\) are independent polynomials of
degree at most six. Otherwise
\(K=(a+bX)H\); the simple opposite anchor
of \(H\) and double anchor of \(K\) force
\(K=b(X-1)H\), and the reflected
primitive comparison makes \(K\) a
monomial in \(1-X\), already excluded.
The pairing with weight \(X\) is
nondegenerate on polynomials of degree
at most six by positivity. Therefore
the common kernel has dimension four.

It contains
\[
                       F,\quad XF,\quad JF,\quad XD_6.
\]
For the first three this follows from the
six paid moments and their integral
adjoints. In particular,
\(J^\ast K=J^\ast(XH)-XK\), so
\(\int JF\,K=0\) as well.
For the last, use the Jacobi orthogonality
for weight \(X(1-X)\): each of
\(H,XH,K\) vanishes at one, and the
quotients by \(1-X\) have degree at most five.

These four polynomials are independent.
The fourth has lowest degree one, whereas
the first three have lowest degree at
least two. Dependence of the first three
would require \(JF=(a+bX)F\), which again
forces a monomial. Hence they form a basis
of the common kernel.

For a monic quadratic \(D\), the exact
equivalence is consequently
\[
 \begin{split}
 DG\in\operatorname{span}(F,XF,JF,XD_6)
 \quad\Longleftrightarrow\quad
 \int_0^1 DGH=\int_0^1 DXGH
              =\int_0^1 DGK=0 .
 \end{split}
\]
The left side is precisely the scalar
second-primitive compatibility equation
before solving its linear coefficients.
In particular, the direct two-site
pairing below proves that the equations
on the right determine
\(D=X^2-SX+P_0\) uniquely. They are linear
in \(S,P_0\).

The six paid moments are also preserved
by swapping the two orientations. For
example, \(J(XG)=XF-JF\) and
\(J(X^2G)=X^2F-2J(XF)\), so the
reflected first three moments follow by
integration by parts. The other three
follow from \(JG=F\),
\(\int XF K=0\), and
\(\int JF K=0\). Replacing \(X\) by
\(1-X\) only takes linear combinations
of these moments.

Moreover, the first two quadratic
moment equations are unchanged by
swapping \(G,H\), up to a linear
combination under reflection. For the
third, integration by parts gives
\[
 \int_0^1 FDH
   =\int_0^1 DGK+\int_0^1 FD'K .
\]
The boundary term vanishes, and the
last integral vanishes because \(D'\)
is linear and the six paid moments
include \(\int FK=\int XFK=0\).
Thus the very same quadratic also
satisfies the reflected moment equations,
and so its reflected second-primitive
compatibility. No separate reflected
elimination is needed in this chart.

This is a statement about scalar moments
of the actual regular nonmonomial model;
it does not assert that these necessary
moment equations suffice for a tableau.


### Five exceptional middle-clock fibers are excluded

Five low-degree Jacobi factors arise as
candidates in the remaining five-split
scalar elimination. Each can be excluded
without a dense exact norm calculation.
The four quartics are proportional to
\(P_4^{(i,2)}(2X-1)\), \(i=1,2,3,4\);
the quintic is proportional to
\(P_5^{(2,1)}(2X-1)\).

Let \(x\) be the middle clock whose
partner is on the left and write
\(F=X^2(X-x)(qX^3+rX^2+tX-1)\).
The six maximal moment minors and the
three minors of the one-middle center
pencil define a guarded 46-dimensional
standard-monomial space over \(\mathbb Q(x)\).
Use the polynomial \(E\) obtained by
homogeneous evaluation of \(K/(X-1)^2\)
at the opposite middle clock, and the
four-column left split-pencil minor above.
Both vanish in an actual five-split model.

For each quartic the exact check uses
the two multiplication-image matrices
at a good residue. Their combined rank
is 45. This bounds the dimension of the
space of possible evaluations annihilating
both images by one, over the exact
quartic field: the standard-basis lifts
and all division denominators are checked.
A known exact evaluation is the normalized
rank-deficient model from the earlier
moment-pencil calculation. If its
coefficients are \(a,b,c,d\), then
\[
 q=dx,\qquad r=x(c+q),\qquad t=x(b+r).
\]
Its normalized quartic \(F/X^2\)
vanishes at \(x\). The replay verifies
that this evaluation satisfies the base
equations and annihilates both images.
Thus every actual evaluation is that one:
both take the constant monomial to one.
The moment matrix of the known model
has rank below four, impossible here.

| Quartic (integer normalization) | \(d\) | Good residue \(x\) modulo 1009 |
|---|---:|---:|
| \(66X^4-144X^3+108X^2-32X+3\) | 22 | 941 |
| \(33X^4-66X^3+45X^2-12X+1\) | 33 | 177 |
| \(143X^4-264X^3+165X^2-40X+3\) | \(143/3\) | 247 |
| \(1001X^4-1716X^3+990X^2-220X+15\) | \(1001/15\) | 263 |

For the quintic
\[
             429X^5-990X^4+825X^3-300X^2+45X-2,
\]
use the alternative opposite cofactor
rows \((0,1,3,4)\), zero based.
At residue \(265\) modulo 1009 its
homogeneous evaluation multiplication
matrix already has rank \(46/46\).
Hence its exact image contains the full
standard-monomial space; an actual
evaluation cannot annihilate it and
send one to one.

The check is
\texttt{check\_five\_split\_exceptional\_middle\_fibers};
it verifies the five irreducible factors,
guarded rational reduction identities,
modular ranks and exact exceptional
evaluations. These five exclusions are
exact and do not depend on the original
modular discovery of the factors. The
claim that they exhaust the generic
projection still requires a separate
exact certificate; the unrestricted
stage bound is unchanged.


### The two middle clocks form a signed Gaussian moment pair

There are in fact only two independent
quadratic moment equations. For
\(j=0,1,2\), integration by parts gives
\[
 \int_0^1 X^j GK
 =\int_0^1 X^j FH-j\int_0^1 X^{j-1}FK=0,
\]
with the last term omitted for \(j=0\).
These are precisely paid moments;
the boundary term is zero.
Consequently \(\int DGK=0\) is
automatic for every quadratic \(D\).

Define
\[
                       m_i=\int_0^1 X^i GH,\qquad 0\le i\le3.
\]
The two remaining equations say
\[
 \begin{pmatrix}-m_1&m_0\\-m_2&m_1\end{pmatrix}
 \begin{pmatrix}S\\P_0\end{pmatrix}
             =-\begin{pmatrix}m_2\\m_3\end{pmatrix}.
\]
Its determinant is nonzero for a
direct causal reason. The paid pairings
of the two actual fifths give, for
\(0\le i\le3\),
\[
 m_i=\sum_j b_j c_j^i u_j w_j
     =\omega_x x^i+\omega_y y^i ,
\]
where
\(\omega_x=b_{10}u_{10}w_{10}\) and
\(\omega_y=b_{11}u_{11}w_{11}\).
In the first equality, the scalar
quadrature is exact, the cubic first
pools vanish, and the remaining cubic
square term has degree at most seven
in the clock and hence vanishes by the
paid square moments. In the second,
the actual zero prefix and suffix
restrict the product to stages ten and
eleven. Both products and both weights
are nonzero in the nonzero mixed-product
chart. Thus
\[
              m_0m_2-m_1^2
                  =\omega_x\omega_y(x-y)^2\ne0 .
\]
This gives center uniqueness directly,
without the earlier derivative-pencil
rank calculation. The monic quadratic
\(D\) is the degree-two orthogonal
polynomial for the signed measure
\(GH\,dX\): its distinct roots are the
two Gaussian quadrature nodes for these
four moments. No positivity of that
signed measure is asserted.

If one middle clock \(x\) is known,
there is a canonical nonzero linear
pivot for the other:
\[
 y=\frac{m_2-xm_1}{m_1-xm_0}.
\]
Indeed the denominator is simply
\(\omega_y(y-x)\ne0\), by the
two-site moment representation. The
second moment equation then reduces to
\[
       (m_3-xm_2)(m_1-xm_0)
                    -(m_2-xm_1)^2=0 .
\]
Thus a one-middle-root constraint is
exactly a two-by-two Hankel determinant
of the moments for \((X-x)GH\,dX\),
with a guaranteed nonzero pivot.
This formulation requires neither
the three-row differentiated primitive
pencil nor a choice of its pivot row.


### Recovering the fifth mixed-product direction from the left pencil

The causal support of the product of the
two actual fifths gives another linear
test in the five-split chart. At a
noncentral proper split label, both
physical products vanish. Their weighted
sum is
\(\beta_z(GH-\Pi pq)(z)\), by the
zero cubic mean and the pair's square
pool. Since \(\beta_z\ne0\), and the
literal endpoint factors are nonzero
at these five labels, their hull \(Q\)
divides
\[
                          gh-\eta D_6 p_0q_0 .
\]
By rigid coefficient allocation,
\(s_0\) is a nonzero scalar multiple of
\(q_0\). By the unique split-pencil
kernel, the direction of the polynomial
\(p_0s_0\) is already known from the
forward scalar model. Therefore the
two remainder vectors
\[
                gh\bmod Q,\qquad D_6p_0s_0\bmod Q
\]
must be proportional. It is not necessary
to introduce an arbitrary quadratic
multiplier of \(D_6\) in this test.

The shared utility
\texttt{proper\_scalar\_split\_fifth\_rank\_mod}
implements this condition. For the
exploratory residue models at \(x=64\)
and \(x=592\) modulo 1009, the rank is
two. These residue checks are not
a new exact projection certificate.


### Exact projection for the remaining zero-correction five-split inventory

The exceptional fields identified above
exhaust the good specialization of the
one-middle moment curve. The base
specialization guards can also be
resolved separately. This closes the
remaining zero-correction inventory in
the regular proper adjacent distinct-middle
chart.

Here is the finite-algebra certificate.
Use the standard monomials of the
guarded rational-function moment algebra
introduced in the exceptional-fiber check.
They consist of 45 nonconstant monomials
in \(q,r,t\), and the constant monomial.
The former span an ideal: multiplication
by each of \(q,r,t\) preserves that
subspace, as verified by the exact
reduction matrices. At an actual point
\(q\ne0\), evaluation on that ideal is
nonzero. For each necessary scalar
equation \(E=0\), this evaluation
annihilates multiplication by \(E\).
Consequently the determinant of that
45-dimensional multiplication matrix
must vanish. Clear each column's
denominator, all supported on the
base guards, to obtain an integer
polynomial determinant.

Use the following five equations: the
first two center rows of the first
opposite cofactor, the first center row
of the alternate opposite cofactor,
the four-column Jacobi hull determinant,
and the left split-pencil determinant.
The latter has a particularly useful
degree certificate. After extracting
and retaining its row and column
contents, its integer polynomial matrix
has determinant of exact degree 15150;
the retained contents have total degree
321. Thus the full degree is 15471.
All these degrees are unchanged modulo
the prime 65537.

A second, smaller determinant is useful
for two of the base guards. In the
degree-six split-pencil formulation use
the seven coefficient rows of
\[
 f,\ Xf,\ X^2f,\ -g,\ -Xg,\ -X^2g,\ -D_6,\ -B_x .
\]
Take the signed maximal minors as the
eight kernel coordinates. In rank seven,
the first three coordinates represent
the quadratic coefficient multiplying
\(f\); it vanishes at \(y\), because
the actual linear relation was multiplied
by \(X-y\). In lower rank all maximal
minors vanish. Thus homogeneous
evaluation of this quadratic at the
center pivot \(y=U/V\) is a necessary
equation in either case. Its restricted
multiplication matrix gives the second
determinant. After content removal its
exact degree is 9635; the contents again
have degree 321, with no degree drop
modulo 65537.

The common modular determinant divisor
is supported on the base guards and the
four exceptional quartics. To lift that
support assertion to characteristic zero,
it is important not merely to compute
a modular greatest common divisor.
The following table gives the exact
valuations of a degree-preserving
determinant after removal of its
contents. For the two quintic base
guards indicated, use the second
determinant; otherwise use the left
split-pencil determinant.

| Polynomial | Guard or exceptional index | Exact valuation | Content valuation |
|---|---:|---:|---:|
| \(X\) | 0 | 643 | 243 |
| \(7X+1\) | 1 | 70 | 0 |
| \(2X-1\) | 2 | 811 | 5 |
| \(9X+14\) | 3 | 158 | 0 |
| base cubic | 4 | 0 | 0 |
| base quartic | 5 | 811 | 5 |
| first base quintic | 6 | 423 | 5 |
| second base quintic | 7 | 503 | 5 |
| base degree 15 | 8 | 0 | 0 |
| \(17X+5\) | 9 | 996 | 3 |
| base degree 10 | 10 | 0 | 0 |
| exceptional quartics | \(11,12,13,14\) | \(2,4,6,8\) | 0 |

The base guard polynomials themselves
are listed in the replay. The exact
degree and valuation checks exploit
a reusable local block argument.
At each local layer reduce the matrix
modulo the given irreducible
polynomial. Select independent rows at
a good residue and check the remaining
dependencies exactly over its rational
number field. The corresponding row
change is a unit in the local ring.
The dependent rows are divisible by
the local polynomial; divide them
and count one determinant factor per
row. Repeat until the constant matrix
has full rank at the good residue.
This proves the exact valuation without
reconstructing a large integer norm.
At infinity the same calculation
applies to the reversed, degree-shifted
matrix; for the first determinant the
valuation is 482 from initial upper
degree 15632.

The modular valuations of the selected
determinant witnesses coincide with
the exact valuations in the table, and
the reductions of the listed
irreducible factors are mutually
coprime and squarefree. If an
unrecognized irreducible common
factor existed over \(\mathbb Q\),
its reduction would have positive
degree: the determinant degree is
preserved at the prime. Its reduction
would have to divide the modular
common divisor, thus be supported
on the listed factors. But the
corresponding exact determinant
already exhausts every such modular
multiplicity. This is impossible.
Hence outside the base guards all
actual middle labels belong to the
four exceptional quartic fields,
which were excluded above.

It remains to deal with the base
guards, rather than assuming them
nonzero. Zero is not a proper middle
label. At every other guard we work
directly in the corresponding
rational number field, recomputing
and lifting the specialized
standard basis. The finite-algebra
rank checks are:

| Guard index | Good prime and residue | Dimension and excluded rank |
|---:|---:|---:|
| 1 | (1009,144) | 45/45 |
| 2 | (1009,505) | 45/45 |
| 3 | (1009,559) | 45/45 |
| 4 | (1009,254) | 46/46 |
| 5 | (1019,1015) | 45/45 |
| 6 | (1009,433) | 45/45 |
| 7 | (1009,615) | 45/45 |
| 8 | (1009,810) | 46/46 |
| 9 | (1009,890) | 45/45 |
| 10 | (1009,965) | 46/46 |

All but guard 6 use the first
opposite-cofactor root equation;
guard 6 uses the four-column hull
determinant. The rank lifts from
the good residues are exact, so
there is no actual evaluation on
any of the guard fibers either.

The replay
\texttt{check-dirk14-five-split-projection.py}
generates the scalar equations,
verifies the rational basis lifts,
and performs the determinant degree,
local valuation and specialized
rank certificates. No large
precomputed norm is required.

Together with the previous three-
and four-split arguments, this
excludes the entire zero-correction
choice in the regular proper adjacent
distinct-middle nonmonomial case.
This is an exact arithmetic result
in that scope; the nonzero fixed
corrections and the unrestricted
20--21 stage interval are separate.


### A small split pencil for the fixed-correction inventories

The same linear projection also
simplifies the fixed nonzero correction
case. Both literal labels are split,
as established above, and the complete
pair counts \(a=\deg P_L\),
\(b=\deg P_R\) are at most one.
The proper split hull
\(Q_{\mathrm{prop}}\) has degree
\(s-2=5-a-b\).

Use the general rigid coefficient
allocation. The two literal zero
reads give
\[
 p_0=X\bar p,\qquad
 s_0=c(X-1)\bar q,\qquad
 \deg\bar p\le1-a,\quad
 \deg\bar q\le1-b ,
\]
with both quotients nonzero and \(c\ne0\).
Here \(p_0=p/P_L\) and \(s_0=S/(P_LD_L)\)
as in the common degree reduction.
Indeed \(s_0\) is proportional to the
opposite quotient \(q_0\), and the
literal labels are not complete
labels in this correction choice.

In the fixed-correction branch
\(R(1)=0\) and \(G(0)=0\).
The left determinant equation on
the split labels therefore gives
\[
 \frac{R}{(X-1)P_LD_L}\bar p
   -c\frac{G}{XP_L}\bar q
                 =\nu Q_{\mathrm{prop}},
 \qquad \nu\ne0 .
\]
The divisions are exact: \(P_L\)
is the complete-left factor and
\(D_L\) is the middle-partner factor
on the left. Multiplying by \(P_LP_RD\)
gives the simpler condition
\[
 \frac{P_RD_R R}{X-1}\bar p
    -c\frac{P_R D G}{X}\bar q
        \in\operatorname{span}(D_5,D_6,XD_6).
\]
It depends on the opposite complete
hull \(P_R\), not the unknown complete
label on the left. Both terms have
degree at most seven because
\(k=1-a+b\).

Project the coefficient columns of
\(P_RD_R R/(X-1)\) and its allowable
clock multiples, and of \(P_R D G/X\)
and its allowable clock multiples,
onto the five-dimensional Jacobi
quotient. There must be a nonzero
linear relation. The number of
columns is only \(4-a-b=s-3\):
two for the five-split inventory,
three for either six-split inventory,
and four for the seven-split
inventory. Reflection gives the
corresponding right pencil.

This is a common necessary condition
for all four fixed-correction
inventories. In particular the
seven-split pencil contains no
unknown proper complete label,
and the five-split pencil is just
a proportionality test between
two coefficient vectors.


The kernel of each fixed-correction
pencil is again exactly one-dimensional.
To see this, write
\(f=R/((X-1)P_LD_L)\), \(g=G/(XP_L)\)
as in the last calculation, absorbing
the nonzero scalar \(c\) into the
second coefficient polynomial. Any
kernel relation gives, after multiplying
by \(P_LP_RD\), a polynomial in the
Jacobi span divisible by the proper
middle factor \(D\). The two middle
labels determine the span's unique
such line, so
\[
                  f a'-g b'=\lambda Q_{\mathrm{prop}}
\]
for any coefficient pair in the kernel.
For the actual pair the multiplier
is nonzero by the original nonzero
fifth/sixth determinant.

At a proper split clock the pair
\((f,g)\) cannot vanish simultaneously:
the two actual zero reads would force
both reduced cubic coefficients to
vanish there, contrary to the shared-root
restriction. For the same reason the
actual pair of coefficient polynomials
is coprime, since any common factor
would divide \(Q_{\mathrm{prop}}\).
The determinant of any other kernel
pair with the actual pair has degree
at most \(2-a-b\), and vanishes at
all \(5-a-b\) proper split labels.
It is zero. At least one of the
actual degree allowances is saturated
(the nonzero constant allowances are
already exact, and in the seven-split
case two constants cannot produce
the degree-five hull). Thus all kernel
pairs are constant multiples of the
actual one.

Consequently the ranks in the
five-, six- and seven-split inventories
are respectively \(1,2,3\), with the
same projective matching upon reflection
as in the zero-correction proof. Their
ranks, and not merely upper bounds on
those ranks, recover the reduced
cubic directions. The fifth-product
remainder test also applies to the
proper split hull with these recovered
directions, using the original
\(G H-\Pi pq\) before removing any
complete-pair factors.


### Two endpoint moments exclude every fixed-correction inventory

The fixed nonzero correction case
actually admits a single scalar
obstruction independent of the
complete-pair inventory. We obtain
two additional bilinear moments,
then show that they restrict the
normalized fifth primitives to a
finite collection of exactly seventy
models. None has the required
Jacobi hull.

#### The two extra moments

Keep the notation of the small
fixed-correction split pencil above.
Write \(H=(X-1)h\), \(\deg h\le4\).
Take the Jacobi moment of its
left equation using the test polynomial
\[
                         v=\frac{h}{P_R}.
\]
This is polynomial of degree at most
four, because the opposite complete
factor divides \(H\) and is proper.
The term involving the forward
derivative becomes a scalar multiple
of \(\int DG H\,\bar q\), which is zero
by the two paid quadratic moments.
Thus
\[
                      \int_0^1 W R h=0,
 \qquad W=XD_R\bar p.
\]
Here \(W(1)\ne0\). The middle partners
are proper, and the actual right
zero read at literal one, with
\(T(1)\ne0\), implies
\(p_0(1)=\bar p(1)\ne0\) by rigid
allocation of the opposite sixth's
cubic coefficient.

Since \(\deg W\le3-b\le3\),
divide \(W-W(1)\) by \(X-1\).
The paid moments \(\int FH\),
\(\int XFH\) and \(\int X^2FH\)
give
\[
                  \int_0^1 W F h=W(1)\int_0^1 Fh.
\]
On the other hand
\(D_R\bar p h\) has degree at most six.
The Jacobi orthogonality for weight
\(X(1-X)\) reduces the integral
against \(XD_6\) to its endpoint
value:
\[
 \int_0^1 W D_6 h
       =W(1)h(1)\int_0^1 XD_6
       =W(1)h(1)\frac{D_6(1)}{56}.
\]
Substitute \(R=F-F(1)D_6/D_6(1)\)
and cancel \(W(1)\).
Reflection yields the second identity.
The two new necessary conditions are
\[
 \boxed{\quad
 \int_0^1 \frac{FH}{X-1}=\frac{F(1)H'(1)}{56},
 \qquad
 \int_0^1 \frac{KG}{X}=\frac{K(0)G'(0)}{56}.
 \quad}
\]
They use no chosen middle or complete
label. In particular they apply to
all four remaining fixed-correction
inventories.

#### Exhausting the normalized models

Together with the six previously paid
joint moments, these are eight
bilinear forms on the two
five-dimensional coefficient spaces
of \(F/X^2\) and \(H/(X-1)\).
Normalize the least nonzero coefficient
of \(F\) and the opposite anchor:
\[
 F=X^2+aX^3+bX^4+cX^5+dX^6,
 \qquad
 H=(X-1)\sum_{j=0}^4 h_j X^j,
 \qquad \sum_{j=0}^4h_j=1.
\]
We need to account for all solutions
of the eight bilinear equations,
not just finite candidates appearing
after reduction modulo a prime.

The projective product
\(\mathbb P^4\times\mathbb P^4\)
has its Segre embedding in
\(\mathbb P^{24}\). Each bilinear
equation becomes one hyperplane.
The Segre variety has dimension
eight and degree
\[
                            \binom84=70.
\]
For example its homogeneous
degree-\(n\) coordinate space has
dimension \(\binom{n+4}{4}^2\),
whose leading coefficient gives
this degree. Under successive
hyperplane intersections the sum
of the degrees of irreducible
components cannot increase:
a component contained in the
hyperplane is retained, and for
every other component its proper
hyperplane section has total degree
equal to the component's degree
when counted with multiplicity.
Thus seventy distinct isolated
points of the section exhaust it,
including all possible positive-
dimensional components.

The rational univariate construction
with primitive parameter \(h_3\)
gives an irreducible polynomial
of degree seventy. The replay
reconstructs the integer polynomial
and the rational coordinate functions,
then **verifies all eight equations
exactly after clearing denominators
and reducing by that polynomial**.
The nonzero endpoint and degree guard
is verified in the same way. Its
seventy distinct roots yield seventy
distinct points in the above normalized
affine chart.

To verify that they are isolated,
at the good residue \(h_3=966\)
modulo 1009 the eight-by-eight
Jacobian in \(a,b,c,d,h_0,h_1,h_2,h_3\)
has full rank. The parametrizing
denominators are units there.
By irreducibility the exact Jacobian
determinant is nonzero at every
conjugate. Therefore these are
seventy isolated simple points.
The Segre degree bound proves that
no other model exists. This
completeness argument uses no
assumed correctness of the solver's
enumeration.

#### Rejecting the single number field

At the same good residue the
normalized coefficients are
\[
 (a,b,c,d)=(1000,629,51,243),
 \qquad
 (h_0,h_1,h_2,h_3)=(737,943,605,966).
\]
Using the signed two-node moment
pairing, the canonical proper
middle polynomial is
\[
                        D=X^2+773X+858 .
\]
The two remainder columns of
\(RT\) and \(-DGH\) on the proper
Jacobi hull determined by \(D\)
have rank two. In an actual model
they must be proportional. The
nonzero residue minor lifts to
the degree-seventy number field,
and by irreducibility excludes
every conjugate.

The exact replay is
\texttt{check-dirk14-fixed-correction-endpoint-moments.py}.
It uses msolve only to generate the
candidate polynomials; all equations,
irreducibility, simplicity and the final
rank rejection are checked independently
in exact arithmetic. The Segre
degree argument provides completeness.

This excludes all four fixed
nonzero-correction inventories in
the regular proper adjacent-distinct
nonmonomial chart. Combined with
the zero-correction and preceding
exceptional exclusions, it finishes
the distinct-abscissa adjacent
middle chart. Together with the earlier
common-center exclusions, the two
middle pivots in this exact-eight,
Schur-rank-zero, nine-clock square-leak
chart cannot be physical rows 10 and 11
simultaneously. The separated-middle
chart and the unrestricted DIRK14
stage bound remain open.

## The sixth and seventh pivots sharpen the middle localization

**Result.** In the exact-eight, interior-Schur-rank-zero, width-twenty
nine-clock square-leak chart, the middle interior zeros satisfy
\(9\le r_3\le10<r_4\le12\). Together with the adjacent-middle
exclusion, the remaining ordered positions are \((9,11),(9,12),(10,12)\).
Reflection exchanges the first and last of these. This is a necessary
condition in the stated chart, not an unrestricted DIRK14 bound.

We use the same polynomial-pair module argument as in the earlier
middle localization, but one grade higher. Assume \(r_4\ge13\)
and take the actual sixth kernel column \(u=u_4\), starting at
\(r_4\), and seventh kernel column \(u_5\), starting at \(r_5\).
The prefix strictly before \(r_4\) contains at least eleven active
rows. Write the actual sixth in its unreduced form
\[
 u=P(C)\mathbf1+d\,p(C)+\alpha d^2,
 \qquad \deg P\le6,\quad\deg p\le3,\quad P(0)=0.
\]
Here and below products with \(d\) are entrywise. Its reduced pair
on the active rows is \((G,S)=(P-\alpha\Pi,p+\alpha\Sigma)\).
For any seventh vanishing on the same strict prefix, its reduced
pair \((R,T)\) has degrees at most \((7,4)\).
The determinant \(GT-SR\) has degree at most ten, and each prefix
row contributes a zero, counting both rows of a complete pair as a
double zero. It therefore vanishes identically.

The sixth has a nonzero reduced pair: otherwise
\(P=\alpha\Pi\) and the anchor \(P(0)=0\), with \(\Pi(0)\ne0\),
give \(P=p=\alpha=0\).
As in the earlier middle localization, divide this pair by its
gcd and multiply by the product of the distinct prefix labels
at which its primitive pair does not vanish on every prefix row.
The resulting minimal pair \((G_*,S_*)\) generates all polynomial
pairs vanishing on the prefix and proportional to \((G,S)\).
Put \(t=\max(\deg G_*,3+\deg S_*)\), omitting zero components.
Then \(t\le6\).

If \(t\le5\), the norm
\[
 G_*^2+\Sigma G_*S_*+\Pi S_*^2
\]
has degree at most ten and at least eleven zeros with multiplicity,
so vanishes identically. Consequently \(S_*\ne0\) and
\(h=-G_*/S_*\) is a polynomial, since it satisfies the monic
equation \(h^2-\Sigma h+\Pi=0\).
The pair law \(\Pi=\eta D_6\), with its six distinct proper roots,
and \(\deg\Sigma\le3\) imply that \(h\) and \(\Sigma-h\)
are cubics, each with three distinct nonzero roots.

The actual primitive \(Au\) also vanishes on the strict prefix.
Its unreduced scalar model is \(JP\) and its reduced scalar
part has form \(JP-Q\Pi\), \(\deg Q\le1\).
Both reduced scalar parts, \(G\) and \(JP-Q\Pi\), are
divisible by \(h\) by proportionality. Since \(h\mid\Pi\),
both \(P\) and \(JP\) are divisible by \(h\).
Furthermore \(P\ne0\): if \(P=0\), the eleven zero active
reads include a complete pair, whose unequal cubic values force
\(\alpha=0\) because \(\Pi\) is nonzero at every active label.
Then the at least six distinct prefix labels force \(p=0\).
Thus the primitive \(JP\) is nonzero, with double zeros at the
three roots of \(h\) and at zero, using \((JP)'=P\) and
\(P(0)=JP(0)=0\). This contradicts \(\deg JP\le7\).

It follows that \(t=6\). Every prefix-zero seventh has its
reduced pair equal to an affine polynomial times the reduced
pair of \(u\). In particular \(Au\) and \(u_5\) have this form.
The forward literal origin read is zero throughout, so the only
possible correction in the full vectors is a multiple of
\(e_{20}\). Put \(x=c_{r_4}\).
Since \(Au\) and \(u_5\) vanish at \(r_4\), whereas
\(u_{r_4}\ne0\), their affine factors vanish at \(x\). Thus, with
\(v=(C-xI)u\),
\[
 Au=\beta v+\gamma e_{20},\qquad
 u_5=\delta v+\epsilon e_{20}.
\]
The nonzero pivot read of \(u_5\) at \(r_5<20\) implies
\(\delta\ne0\), and that \(v\) starts exactly at \(r_5\).
In particular \(c_{r_5}\ne x\). The zero diagonal at \(r_5\)
forces \((Av)_{r_5}=0\).

Use the actual commutator equation \(Lu=0\), with
\(L=CA-AC-A^2\), and the literal terminal relations
\(Ae_{20}=0\), \(Ce_{20}=e_{20}\). Substitution gives
\[
 (1+\beta)Av=\beta(C-xI)v+\gamma(1-x)e_{20}.
\]
Evaluation at \(r_5\) forces \(\beta=0\).
Hence \(Au=\gamma e_{20}\). The true scalar model of
\(e_{20}\) in the seventh space is proportional to \(XD_6\),
which has a simple zero at zero, while \(JP\) has a double
zero there. Taking scalar models forces \(\gamma=0\) and
\(P=0\), contradicting the preceding nonzero-model argument.
This rules out \(r_4\ge13\). Paid reflection rules out
\(r_3\le8\), proving the sharper localization.

### Moment pencil across the remaining one- or two-row gap

Use \(r=r_3\), \(s=r_4\), \(x=c_r\), \(y=c_s\), and the
actual fifths \(u=u_3,w=w_4\) with forward and opposite scalar
models \(G,H\). The opposite scalar primitive is
\(J^*H(X)=\int_X^1 H(t)\,dt\).
Define the three actual columns in each orientation
\[
 U=(Au,\ (C-xI)u,\ u_4),\qquad
 W=(Nw,\ (C-yI)w,\ w_3).
\]
Every column of \(U\) is zero through row \(r\): the first
by the actual zero diagonal, the second by its clock factor,
and the third by its later pivot. Every column of \(W\)
is zero from row \(s\) onward by the reflected facts. In
particular their support intersection is confined to the
one or two actual intermediate rows. The last column of
\(U\) and the last column of \(W\) have no overlap with
any column in the opposite family.

Let \(P,Q\) be the true sixth scalar models of \(u_4,w_3\)
respectively, and put
\[
 f=(JG,(X-x)G,P)^{\mathsf T},\qquad
 g=(J^*H,(X-y)H,Q)^{\mathsf T}.
\]
The paid sixth-by-sixth scalar model pairing, including its
first clock advance, gives the two actual moment matrices
\[
 M_j=\int_0^1 X^j g(X)f(X)^{\mathsf T}\,dX
     =W^{\mathsf T}BC^jU
     =\sum_{r<i<s}b_i c_i^j W_{i,:}^{\mathsf T}U_{i,:},
 \qquad j=0,1.
\]
Thus the last row and column of both matrices vanish, and
the effective two-by-two pencils have a common realization
on at most \(s-r-1\) actual intermediate clocks. No
grade-fourteen pairing has been used.

* With one intermediate row \(m\), write \(z=c_m\).
  Both matrices have rank at most one and \(M_1=zM_0\),
  including in the case \(M_0=0\). In particular the
  two-by-two minor of \(M_0\) vanishes without any
  assumption about a repeated central clock.
* With two intermediate rows of clocks \(z_1,z_2\),
  if the effective \(M_0\) is invertible then both
  chronological factor matrices are invertible. The
  characteristic polynomial of \(M_1M_0^{-1}\) is
  exactly \((T-z_1)(T-z_2)\). If the two clocks agree,
  the stronger identity \(M_1=z_1 M_0\) holds even
  with singular \(M_0\). These conclusions concern
  the actual pencil, not a freely chosen quadrature.

The two first primitive rows also have paid second clock
moments against the opposite fifth. In the one-row gap,
causal support and the actual endpoint diagonals imply
\[
 \int_0^1 (X-z)(X-y)H(X)JG(X)\,dX=0,\qquad
 \int_0^1 (X-x)(X-z)G(X)J^*H(X)\,dX=0.
\]
These are scalar consequences of the actual cut. They
do not require the first primitive to vanish across the
gap, which was available in the adjacent distinct-clock
case but not here.

### One intermediate row: exact local primitive transport

Continue with the one-row gap \(r<m<s\), where \(s=r+2\).
Let the actual three-row primitive block be
\[
 A_{[r,s],[r,s]}=
 \begin{pmatrix}0&0&0\\ v&a&0\\ e&h&0\end{pmatrix},
 \qquad a\ne0.
\]
All strict inputs of \(u\) before \(r\) are zero, and
all strict reflected inputs of \(w\) after \(s\) are zero.
The actual equation \(Lu=0\), with \(L=CA-AC-A^2\),
at row \(m\) gives
\[
 u_m=\frac{(z-x-a)v}{a^2}u_r,\qquad
 (Au)_m=\frac{(z-x)v}{a}u_r.
\]
At row \(s\) the same equation yields the division-free
identity
\[
 (y-x)e=hv-\frac{(y-z-a)(z-x-a)}{a^2}hv.
\]
Consequently
\[
 (y-x)(Au)_s=\frac{(z-x)^2hv}{a^2}u_r.
\]
Reflection supplies the exact corresponding original-coordinate
identities
\[
 w_m=\frac{b_s}{b_m}\frac{(y-z-a)h}{a^2}w_s,
 \qquad
 (Nw)_m=\frac{b_s}{b_m}\frac{(y-z)h}{a}w_s,
 \qquad
 (y-x)(Nw)_r=\frac{b_s}{b_r}\frac{(y-z)^2hv}{a^2}w_s .
\]
In particular the first entry of the moment pencil satisfies
\[
 \int_0^1 JG(X)J^*H(X)\,dX
 =b_su_rw_s\,\frac{(z-x)(y-z)hv}{a^2}.
\]
Since both pivot reads and \(b_s\) are nonzero, this
entry vanishes exactly when at least one strict tap vanishes
or the intervening clock equals a central clock. If \(x=y\),
the endpoint identity forces \((z-x)^2hv=0\).
The pair inventory forbids \(z=x=y\), so at least one strict
tap must vanish in this common-center one-row gap.
These are exact chronological constraints for the remaining
cases, not their exclusion.

### A zero strict tap is impossible in the one-row gap

The off-diagonal tap \(v\) between \(r\) and \(m\)
cannot vanish. If it did, interchange those two adjacent
stages by a simultaneous permutation of the rows and
columns of \(A\) and entries of \(b\). The only lower
triangularity condition that changes is this zero tap,
so the permuted tableau remains DIRK. Its order, clock
inventory, leak, number of zero diagonals, and rank of
the interior Schur complement are unchanged: the
actual commutator and its eliminated nonzero-diagonal
block are simultaneously permuted. The two interior
middle zero diagonals are now adjacent. This
contradicts the adjacent-middle exclusion and the
middle straddle, which apply to *every* tableau in
this chart. The same argument interchanging \(m,s\)
shows \(h\ne0\).

In particular, **a one-row gap cannot have equal
central clocks**: the preceding transport equation
would force \(hv=0\), since the three nonliteral
rows cannot share a single clock. Thus in the
remaining one-row gap \(x\ne y\) and both strict
taps are nonzero.

If the intermediate clock equals \(x\), the
forward primitive vanishes through \(s\) by the
transport equations. If it equals \(y\), the reflected
primitive vanishes through \(r\). In the former
case the nine joint scalar moments of the adjacent
distinct-center reduction apply unchanged: the actual
\(Au\) and \((C-xI)(C-yI)u\) both vanish through
\(s\), which is all that their support proof uses.
For the latter case use reflection. The converse
one-row gap with all three clocks distinct has
\(\int JG J^*H\ne0\), and the intermediate clock is
uniquely recovered from the first entry of the
moment pencil by the quotient of its first and
zeroth moments.

### Canonical gap reduction by stage-order freedom

Stage permutation can remove every intermediate row
that is not forced to lie between the two middle zero
diagonals by the strict dependency graph. This gives
a more useful canonical distinction than an inventory
of zero entries.

In the contiguous block from \(r\) to \(s\), put a
directed edge \(i\to j\), \(i<j\), if \(A_{ji}\ne0\).
Let \(K\) consist of the intermediate vertices reachable
from \(r\) that can also reach \(s\), using only this
block. Every vertex in \(K\) is necessarily between
\(r\) and \(s\) in any topological ordering of the
block. Conversely one may arrange exactly these vertices
between them: place intermediate vertices not reachable
from \(r\) before \(r\); place the vertices of \(K\)
between \(r\) and \(s\); place the remaining intermediate
vertices after \(s\). Each group retains chronological
order. No edge goes from a later group to an earlier
one: reachability from \(r\) is preserved along edges,
and reachability to \(s\) is preserved backwards
along edges. The earlier and later stages outside
the block are not moved. The resulting simultaneous
stage permutation therefore preserves lower triangularity
and every original order condition. The chart invariants
are unchanged as in the preceding stage-swap argument.

If \(K\) is empty, the middle zeros become adjacent,
which is impossible. If \(|K|=1\), the resulting tableau
has the already reduced one-row gap. In particular its
two adjacent strict taps are nonzero and its two middle
clocks distinct. Thus the two-row gap \((9,12)\) need
only be investigated separately when **both** intermediate
stages lie on actual strict dependency paths from the
first middle zero to the second. This does not presume
that every possible tap is nonzero; the two intermediate
stages may be on a common chain or on parallel paths.

### Block primitive transport independent of the gap length

The previous local transport formulas also have a
block form that handles the two-row gap without expanding
all tap products. Use the actual inner block \(T=A_{I,I}\)
with \(I=\{r+1,\ldots,s-1\}\), clock matrix
\(Z=C_{I,I}\), column \(v=A_{I,r}\), row \(h=A_{s,I}\).
Every diagonal in \(T\) is nonzero, so \(T\) is invertible.
Normalize the actual kernel values by \(u_r\ne0\) and set
\[
 \theta=u_I/u_r,\qquad
 k=(Au)_I/u_r=v+T\theta,\qquad
 \zeta=(Z-xI)\theta.
\]
The restriction of \(Lu=0\) to \(I\) is exactly
\[
 T(\zeta+k)=(Z-xI)k.
\]
At the other middle zero the same commutator equation
gives the terminal transport
\[
 (y-x)\frac{(Au)_s}{u_r}
    =h(\zeta+k)
    =hT^{-1}(Z-xI)k.
\]
For one intermediate row this specializes to the preceding
scalar formula. Both equations remain valid for two
intermediate rows with any real nonzero diagonals.
The reflected block identity is obtained by using
the normalized opposite primitive and clock \(1-C\).
These equations are statements about actual local
subblocks of the tableau and do not transport nonlinear
rooted weights through an arbitrary change of basis.

### A ten-moment realization on the one-row gap

With one intervening row the two endpoint clocks are
distinct and both strict taps are nonzero, as proved
above. For the *linear word pairings only* conjugate
the local three-by-three block by
\(D=\operatorname{diag}(1,v,vh)\). This does not
change any clock or any of the local bilinear word
values, provided the forward column and opposite
weighted row are transformed contragrediently.
No claim is made that this is a change of RK tableau
preserving rooted order conditions.

The local realization is therefore
\[
 A_0=\begin{pmatrix}0&0&0\\1&a&0\\e_0&1&0\end{pmatrix},
 \quad C_0=\operatorname{diag}(x,z,y),\quad
 e_0=\frac{1-(y-z-a)(z-x-a)/a^2}{y-x}.
\]
Write \(\theta=(z-x-a)/a^2\) and
\(\eta=(y-z-a)/a^2\).
By the actual left and right commutator equations,
the transformed column and row have forms
\[
 (U,\theta U,V)^{\mathsf T},\qquad
 (R,\eta S,S),
 \qquad US\ne0.
\]
All ten paid normal word moments
\[
 m_{ij}=\int_0^1 H(X)X^i J^j G(X)\,dX,
 \quad i,j\ge0,\quad i+j\le3,
\]
are realized in the same local block. With
\(W_{ij}=C_0^i A_0^j\) their explicit form is
\[
 m_{ij}=\alpha(W_{ij})_{11}+\gamma(W_{ij})_{33}
   +\beta\bigl[
    \eta\theta(W_{ij})_{22}
    +\eta(W_{ij})_{21}
    +\theta(W_{ij})_{32}
    +(W_{ij})_{31}\bigr],
 \qquad \beta\ne0,
\]
where \(\alpha=RU,\ \gamma=SV,\ \beta=SU\).
In other words the ten-moment vector must lie in
the span of three explicitly given columns depending
only on the three clocks and the single interior
diagonal, with the third coefficient nonzero.
All other words of length at most three are covered:
the scalar primitive satisfies \(XJ-JX=J^2\),
and the actual correction \(L\) vanishes at either
end of the pairing, including when multiplied by
one clock or primitive. Thus moving an adjacent
primitive past a clock in words of these lengths
does not introduce an unpaid condition.

A particularly useful three-coefficient-free
consequence is
\[
 \int_0^1 H(X)\bigl(J^3G(X)-aJ^2G(X)\bigr)\,dX=0,
\]
since the local characteristic polynomial of \(A_0\)
is \(T^2(T-a)\). The local clock polynomial gives
\(\int H(X)(X-x)(X-z)(X-y)G(X)\,dX=0\).
Both arise here from elementary finite-dimensional
linear algebra and apply regardless of clock repetition.

The adjacent sixth contacts add homogeneous
endpoint moment constraints. For the true scalar
models \(P,Q\) of \(u_4,w_3\), the support of
\(u\) and \(w_3\) intersects only at the first
middle zero, where \(Au\) vanishes by the zero
diagonal. Thus
\[
 \int Q(X)(X-x)G(X)\,dX=
 \int Q(X)X(X-x)G(X)\,dX=0,
 \qquad
 \int QJG=\int QXJG=\int QJ^2G=0.
\]
Reflect for \(P,H\), replacing \(x\) by \(y\) and
\(J\) by \(J^*\). Since the actual sixths \(u_4,w_3\)
are strictly separated, \(\int PQ=\int XPQ=0\).
These constraints supplement the ten-moment
realization without any model for the cubic-pair
values at individual stages.

### Distinct one-gap clocks and the diagonal are recoverable from scalar moments

For the one-row gap with all three clocks distinct, the
three-column realization admits an exact inverse on its
scalar moment data. In particular no middle clock,
diagonal, or local tap product needs to be an independent
unknown in this part of the analysis. Write
\[
 n_{i1}=\int_0^1 G(X)X^i J^*H(X)\,dX
 \quad(0\le i\le2).
\]
The normal word relation and adjoint primitive give
\[
 n_{01}=m_{01},\quad n_{11}=m_{11}-m_{02},\quad
 n_{21}=m_{21}-2m_{12}+2m_{03}.
\]
Then the actual internal diagonal and three chronological
clocks are determined by
\[
 \begin{aligned}
 a&=m_{03}/m_{02},&
 z&=(m_{12}-m_{03})/m_{02},\\
 y&=(m_{21}-zm_{11})/(m_{11}-zm_{01}),&
 x&=(n_{21}-zn_{11})/(n_{11}-zn_{01}).
 \end{aligned}
\]
Every denominator is nonzero in this branch. Indeed
\(m_{02}=\beta(z-x)(y-z)/a^2\ne0\);
the local characteristic polynomial gives the formula
for \(a\); and the actual intersection of the two first
primitives just at the intervening row gives
\(\int XJGJ^*H=zm_{02}=m_{12}-m_{03}\).
The first primitive has actual overlap reads only at
the intermediate and last middle rows, so subtraction
of its intermediate-clock moment gives
\[
 m_{11}-zm_{01}=
 \frac{\beta(z-x)^2(y-z)}{a^2(y-x)}\ne0,
 \qquad
 m_{21}-zm_{11}=y(m_{11}-zm_{01}).
\]
Reflection gives the corresponding formula for \(x\).
Finally recover
\[
 \beta=\frac{a^2m_{02}}{(z-x)(y-z)},\qquad
 \theta=\frac{z-x-a}{a^2},\quad
 \eta=\frac{y-z-a}{a^2}.
\]

In fact, given scalar models and the nonzero denominators
and pairwise clock distinctions above, compatibility
with the entire ten-moment local realization is equivalent
to just three further scalar identities:
\[
 \begin{aligned}
 m_{01}&=m_{02}\left(\frac1a-\frac1{y-x}\right),\\
 m_{20}-(x+y)m_{10}+xy m_{00}
   &=\beta\eta\theta(z-x)(z-y),\\
 m_{30}-(x+y+z)m_{20}
  +(xy+xz+yz)m_{10}-xyzm_{00}&=0.
 \end{aligned}
\]
Here the equivalence concerns the ten scalar word
moments, **not** existence of an RK tableau.

For necessity, the first formula follows by multiplying
the local first primitive against the local weighted row.
The other two are the ordinary polynomials vanishing
on the endpoint labels and on all three labels,
respectively. For sufficiency, use the reconstructed
parameters in the local block and choose the two endpoint
products \(\alpha,\gamma\) so that its moments \(m_{00},m_{10}\)
agree; this is uniquely possible since \(x\ne y\).
The last two identities then give the remaining two
pure-clock moments. The first identity gives the
zeroth first-primitive moment; the second- and third-
primitive moments agree by the reconstruction.
To see that the remaining first-primitive moments agree,
put \(P_0=m_{11}-zm_{01}\),
\(Q_0=n_{11}-zn_{01}=P_0-m_{02}\).
The definitions and normal word relations give
\[
 yP_0-xQ_0=2(m_{12}-m_{03})-zm_{02}
          =zm_{02}.
\]
Thus \(P_0=m_{02}(z-x)/(y-x)\), exactly the
local first-primitive difference. The defining
formula for \(y\) now also gives the second clock
moment of that primitive. This accounts for all
ten entries. All recovered expressions are rational
functions of the two anchored quintic scalar models;
the remaining rooted/cubic and pivot constraints are
separate.

### Matched contacts recover the endpoint clocks without a gap assumption

The two sixth/fifth contacts used above supply more than
homogeneous vanishing equations. In the exact-eight
rank-zero flag let \(u_i,w_i\) be the matched actual
kernel columns of grades \(i+2,9-i\), starting and
ending at the same physical zero-diagonal stage \(r_i\).
Their scalar models, say \(G_i,H_i\), have paid pairing
through total grade thirteen, hence
\[
 \int_0^1 H_i(X)X^jG_i(X)\,dX
   = b_{r_i}(w_i)_{r_i}(u_i)_{r_i}c_{r_i}^j,
 \qquad 0\le j\le2 .
\]
The prefactor is nonzero because every weight is live
and the actual two matched pivot reads are nonzero.
In particular both scalar models are automatically
nonzero, and the physical pivot clock is the quotient
of the first and zeroth moments. This proof also gives
the second moment relation without any assumption
about the sign of the weights or the pivot clock.

In any word involving the forward primitive at the
actual pivot, its read is zero: its strict input is zero
and its current diagonal is zero. The same holds for
the reflected primitive. Thus the following normal word
moments are paid and vanish:
\[
 \int H_i JG_i
 =\int H_i XJG_i
 =\int H_i J^2G_i=0.
\]
The reflected statement uses \(1-X,J^*\) in place
of \(X,J\). These are statements about the genuine
descendants of the chosen columns, not arbitrary numerical
representatives of higher scalar grades.

A useful consequence is that if \(G_i\) has at most
two occupied powers in its anchored polynomial expansion
at zero, its pivot clock must be zero. For a monomial,
\(JG_i=XG_i/(m+1)\), and the first moment gives the
claim. For exactly two occupied powers \(m<n\), both
\(XJG_i\) and \(J^2G_i\) have those same two powers
shifted up by two, with respective nonzero multipliers
\(1/(m+1)\) and \(1/((m+1)(m+2))\), and similarly
for \(n\). The two pairs of multipliers are not
proportional. Their span therefore contains \(X^2G_i\).
The second moment now forces \(c_{r_i}^2=0\), hence
\(c_{r_i}=0\). By reflection a non-unit pivot clock
requires at least three occupied powers of the opposite
scalar model in its expansion at one. In particular a
proper matched pivot requires both models to have at
least three occupied powers in their respective anchored
coordinates.

For the middle contacts this gives
\[
 x=\frac{\int XQG}{\int QG},\qquad
 y=\frac{\int XPH}{\int PH},
 \qquad \int QG\ne0,\quad \int PH\ne0,
\]
independent of the gap length or repetition of clocks.
Once \(G,x\) are specified, \(Q\) is an anchored sextic
annihilating the five tests
\[
 (X-x)G,\quad X(X-x)G,\quad JG,\quad XJG,\quad J^2G,
\]
with nonzero pairing against \(G\); similarly for
\(P,H,y\). Thus a rank-five test matrix on the
six-dimensional anchored-sextic space determines the
opposite scalar model projectively by its kernel.
The rank-deficient cases must instead be retained.
Because the actual two sixths are strictly separated
we also have the three paid equations
\[
 \int PQ=\int XPQ=\int QJP=0 .
\]
The last follows by applying the actual forward primitive
to \(u_4\), which cannot move its support earlier, and
has total grade \(7+6=13\).
These constraints are shared by all remaining middle-gap
arrangements in the exact carrier.

### A monomial fifth in the distinct one-gap case has an exact first primitive

Assume the one-row gap has three distinct clocks and the
forward fifth scalar model is a nonzero monomial
\(G=kX^m\), \(1\le m\le5\). The matched-contact
obstruction first gives \(x=0\). From the scalar moment
reconstruction,
\[
 m_{12}=(m+3)m_{03},\qquad z=(m+2)a.
\]
The actual local transport now shows
\((Au)_m=z u_m/(m+1)\) at the intervening row (here the
physical row subscript denotes the sole intermediate
site, not the scalar exponent). Indeed the two actual
reads there are \((z-a)v u_r/a^2\) and \(zv u_r/a\),
respectively. Since \(z-a=(m+1)a\), the claimed
identity holds there. Both sides vanish through the
first middle zero. The actual discrepancy
\[
 \Delta=Au-Cu/(m+1)
\]
has zero scalar model because \(JG=XG/(m+1)\).
Its pairing with the opposite fifth \(w\) is paid
and zero, and the only possible overlap remaining is
the second middle zero \(s\). Its weight and opposite
pivot entry are nonzero, so \(\Delta_s=0\).

Thus the discrepancy, a true sixth pure
\(d\,p_3(C)+\alpha d^2\), vanishes on at least ten
active rows (through \(s\)). These include a complete
pair with two distinct nonzero cubic reads. Dividing
those two equations by their respective cubic reads
and subtracting gives \(\alpha=0\).
The at least five distinct labels then force
\(p_3=0\) by its degree bound. Consequently the
actual first primitive identity holds globally,
\[
                         Au=Cu/(m+1).
\]
The same argument reflects for a monomial opposite
fifth. This rigidity is a statement about the actual
primitive, not merely its scalar model.

If the forward middle pivot is at physical ten, the
next sixth kernel column necessarily has a nonzero
cubic-square coefficient in this monomial branch.
To see this, write \(u=G(C)+d p(C)\) with
\(\deg p\le2\). The true read at \(x=0\) implies
\(p(0)\ne0\). Every one of the eight strict-prefix
active labels is nonzero, and these labels are
distinct: a complete nonzero pair of zeros would force
\(G\) to vanish there. The pair \((G,p)\) is coprime.
Its weighted degree \(\max(\deg G,3+\deg p)\) is
exactly five, since otherwise the actual fifth
kernel column would already occur at grade four,
contrary to the matched flag.

If the next sixth has zero cubic-square coefficient,
write its reduced pair as \((R,S)\) with
\(R(0)=0,\ \deg R\le6,\ \deg S\le3\).
Its determinant with \((G,p)\) vanishes at all
eight strict-prefix labels, and at zero by the
two scalar anchors. Its degree is at most eight,
so vanishes identically. Coprimality then makes
the actual sixth an affine clock multiple of
the actual fifth (both representations have no
square correction). The multiple must vanish at
the first pivot clock zero. A nonzero multiple of
\(Cu\), however, has nonzero read at the intermediate
row by the local transport identity and nonzero
tap proved earlier, whereas the true next sixth
starts strictly later. This is impossible.
The reflected conclusion applies when the opposite
middle pivot is at physical eleven.

### The nine disjoint-primitive moments exclude every trinomial model

This is a scalar obstruction shared by the former adjacent
distinct-center case and the remaining one-row gap in which
the intermediate clock equals the first middle clock
(plus reflection). In these cases the actual \(Au\) and
\((C-xI)(C-yI)u\) vanish through the second middle zero.
Write \(F=JG\), \(D=(X-x)(X-y)\), where \(x\ne y\).
The six paid primitive moments are
\[
 \int HF=\int HXF=\int HJF=\int HX^2F
       =\int HXJF=\int HJ^2F=0,
\]
and we also have \(\int HD F'=\int HX D F'=0\).
The latter two follow from the actual clock-shifted
fifth. No use of the cubic product law is needed in
this paragraph.

There is also a shared obstruction in terms of the
roots of the actual scalar primitives, rather than
the occupied exponents. Put \(K=J^*H\). Integration
by parts (with the literal boundary values
\(F(0)=K(1)=0\)) gives
\[
 \int FK=\int XFK=0,\qquad
 \int X^jF'K=\int X^jFK'=0\quad(0\le j\le2).
\]
The first two equations use the three moments
with \(JF,XJF,J^2F\); the last six use those
with \(F,XF,X^2F\) and the first two equations.

**Primitive root-count test.** If either \(F\) or \(K\)
has at most three distinct complex roots, then
\(FK\) has at least three sign changes in \((0,1)\).
If both have at most three distinct complex roots,
then \(FK\) has at least four sign changes there.

Indeed, let the distinct roots of \(F\) be \(r_i\),
with multiplicities \(e_i\), and set
\[
 I_i=\int_0^1\frac{FK}{X-r_i}\,dX.
\]
These are polynomial integrands, including at real
roots. The first two product moments allow
\(\int X^jFK/(X-r_i)=r_i^jI_i\) for \(j\le2\).
The logarithmic derivative of \(F\) therefore gives
\(\sum_i e_i r_i^j I_i=0\) for \(j=0,1,2\).
If there are at most three roots, the Vandermonde
matrix over \(\mathbb C\) is injective, and hence
every \(I_i=0\). In particular the root zero gives
\(\int FK/X=0\). Thus the real polynomial \(FK/X\)
is orthogonal to every polynomial of degree at most
two. It must have at least three sign changes on
the open interval: otherwise the product of its
sign-changing linear factors is a test polynomial
of degree at most two giving a nonzero integral.
Division by \(X\) does not change those signs.

The reflected argument for \(K\) gives
\(\int FK/(1-X)=0\) whenever its root count is at
most three. When both tests apply,
\(FK/[X(1-X)]\) is orthogonal to all cubics, since
\(1-X,X,X(1-X),X^2(1-X)\) span that polynomial
space. The same sign test gives four sign changes.
This argument does not require the tableau clocks
or even all the primitive roots to lie in \([0,1]\).

The two shifted-fifth conditions strengthen this
root-count obstruction. In fact they are
\(\int X^j D F'K'=0\) for \(j=0,1\), with
\(D=(X-x)(X-y)\). Both \(F'(0)=0\) and
\(K'(1)=0\) hold by the scalar anchors. Integration
by parts, using the already established first
derivative moments, gives
\[
 \int X^j D F''K=\int X^j D FK''=0
                  \qquad(j=0,1).
\]

**Second-pole test.** Suppose that \(F\) has at most
three distinct complex roots, zero is a repeated
root with \(D(0)\ne0\), and at most two of its
repeated roots are not roots of \(D\). Then
\(FK\) has at least four sign changes in \((0,1)\).
If the reflected conditions also hold for \(K\)
at one, then there are at least six sign changes.

To prove this, the preceding root-count argument
already gives \(I_r=\int FK/(X-r)=0\) at every
distinct root of \(F\). Put
\(J_r=\int FK/(X-r)^2\) for repeated roots.
Consider the rational functions
\(X^j D F''/F\), \(j=0,1\). Their polynomial
parts have degree at most one, since
\(F''/F=O(X^{-2})\) at infinity. Their simple
poles give zero after integration against
\(FK\), by the \(I_r=0\) identities, and the
polynomial parts give zero by the two ordinary
product moments. The double-pole coefficient
at a root of multiplicity \(e_r\ge2\) is
\(r^jD(r)e_r(e_r-1)\).
Consequently the two second-derivative moments
reduce to
\[
 \sum_{e_r\ge2}r^j D(r)e_r(e_r-1)J_r=0,
                             \qquad j=0,1.
\]
All integrations here have polynomial integrands:
the double poles occur only at repeated roots.
At most two nonzero coefficient columns remain,
and their Vandermonde matrix is injective.
Thus \(J_0=0\). Along with \(I_0=0\) and the
two ordinary product moments, this says that
\(FK/X^2\) is orthogonal to all cubics, giving at
least four sign changes.

There is a stronger one-sided version when the
two repeated roots outside \(D\) are distinct
real numbers \(r,s\). The same Vandermonde
calculation gives both \(J_r=J_s=0\), and the
first-pole calculation gives \(I_r=I_s=0\).
The two ordinary moments and these four pole
moments say that
\[
                 \frac{FK}{(X-r)^2(X-s)^2}
\]
is orthogonal to every polynomial of degree
at most five, by the same partial-fraction
basis argument. The denominator's sign is
positive away from the two roots, so division
does not change the number of sign changes.
Hence there must be at least six, even without
any root-count hypothesis on \(K\). This version
allows either repeated root to be in the open
interval; it is still a polynomial division.

If the reflected test also applies, then
\(\int FK/(1-X)=\int FK/(1-X)^2=0\).
The six functions
\[
 1,\quad X,\quad X^{-1},\quad X^{-2},
       \quad (1-X)^{-1},\quad (1-X)^{-2}
\]
become a basis of the polynomials through degree
five after multiplication by \(X^2(1-X)^2\);
independence follows from the distinct partial
fractions. Therefore \(FK/[X^2(1-X)^2]\)
is orthogonal to all quintics, forcing six
sign changes. The argument uses the actual
shifted-fifth equations, not an extra assumed
positive moment.

Suppose that \(F=\sum_{i=1}^3 a_i X^{n_i}\) has
exactly three occupied exponents
\(2\le n_1<n_2<n_3\le6\).
For the nonzero opposite anchored quintic \(H\),
define \(M(t)=\int_0^1 X^tH(X)\,dX\).
Writing \(H=(1-X)h\), \(\deg h\le4\), gives
\[
 M(t)=\frac{R(t)}{(t+1)(t+2)(t+3)(t+4)(t+5)(t+6)},
 \qquad \deg R\le4 .
\]
The numerator is nonzero, since zero moments at
\(t=0,1,2,3,4\) would force
\(\int(1-X)h^2=0\). Thus five distinct nonnegative
zero-moment exponents are impossible.

From the three moments with two primitive/clock
advances, the vector \((a_i M(n_i+2))_i\) is
annihilated by the rows
\[
              1,\quad (n_i+1)^{-1},\quad
                          ((n_i+1)(n_i+2))^{-1}.
\]
The three-by-three matrix is invertible: multiply
each column by \((n_i+1)(n_i+2)\) to obtain a
polynomial basis of degrees zero, one and two
evaluated at three distinct integers. Consequently
all three \(M(n_i+2)\) vanish. The two first-advance
moments say that \((a_iM(n_i+1))_i\) is annihilated
by the first two rows. If any two occupied powers
are consecutive, one of these first-advance moments
is already zero, so both remaining entries are
zero by a two-by-two minor. The union of the two
shifted exponent sets then has at least five
members, except in the three-consecutive-power
case. In that case the unshifted moment
\(\int HF=0\) supplies the additional smallest
exponent. Both possibilities contradict the
degree-four numerator.

The only remaining three nonconsecutive occupied
powers in the range two through six are
\(2,4,6\). The two-step moments give
\(M(4)=M(6)=M(8)=0\); the unshifted moment gives
\(M(2)=0\). Up to independent nonzero scaling of
\(H\) and \(F\), their moment function and
coefficients are now fixed by the two first-advance
equations:
\[
 M(t)=\frac{(t-2)(t-4)(t-6)(t-8)}
                    {(t+1)(t+2)(t+3)(t+4)(t+5)(t+6)},
 \qquad
 F=X^2+\frac{275}{9}X^4+\frac{143}{3}X^6 .
\]
Put \(S=x+y\), \(P_0=xy\).
For these two normalized models the two rational sums
\[
 \sum_i a_i n_i M(n_i+1)=-\frac1{1512},
 \qquad
 \sum_i a_i n_i M(n_i-1)=\frac{433}{22680}
\]
are nonzero. In \(\int HX D F'=0\), the terms
with \(M(n_i+2)\) and \(M(n_i)\) vanish,
so \(S=0\). The other shifted-fifth moment
\(\int HD F'=0\) then forces \(P_0=15/433>0\).
Real clocks with sum zero cannot have positive
product. This eliminates all three-power models,
including the nonconsecutive case, with just
rational arithmetic and no chart-specific coefficient
recurrence.

The same moment bank excludes a binomial \(F\) with
nonconsecutive powers if either middle clock is zero.
Indeed the two-advance moments separate the two
moments at \(n_i+2\), and the first advances separate
those at \(n_i+1\). If \(P_0=0\), \(S\ne0\),
the two shifted-fifth conditions reduce to
\(\sum a_i n_i M(n_i+1)=0\) (already true) and
\(\sum a_i n_i M(n_i)=0\).
Together with \(\sum a_i M(n_i)=0\), this
separates the two unshifted moments. The union of
the three exponent sets contains at least five
distinct exponents unless the two original powers
are consecutive, giving the same contradiction.

### Exclusion of an intermediate repeat at the anchored zero clock

**Result.** In the remaining one-row gap of the exact-eight
rank-zero nine-clock square-leak chart, the intermediate
clock cannot equal the first middle clock if that clock is
zero. By reflection it cannot equal the last middle clock
if that clock is one. This excludes the anchored-endpoint
repeat at either orientation, without a scalar-support
case analysis or a replay. Other repeats and the all-distinct
case remain open.

Suppose \(z=x=0\) and \(y\ne0\). The one-row transport
already proves that the actual \(Au\) vanishes through
the second middle pivot \(s\). The two consecutive
active zero-clock rows are exactly the two nonliteral
members of that clock fibre. In the genuine sixth
representation
\[
 Au=JG(C)\mathbf1+d\,S_0(C)+\alpha d^2
\]
their two zero reads, \(JG(0)=0\), and their distinct
nonzero cube values force \(S_0(0)=\alpha=0\).
Write \(u=G(C)\mathbf1+d p(C)\), with \(p(0)\ne0\)
by the pivot read. The polynomial
\[
                        GS_0-pJG
\]
has degree at most eight. It vanishes on the entire
strict prefix before the first middle pivot, counting
complete pairs twice as before, and has at least a
double root at zero since \(G(0)=S_0(0)=0\) and
\(JG\) has a double anchor. The strict prefix contains
at least seven active rows, none at numerical zero.
The determinant must therefore be identically zero.

We show that this forces the true scalar model \(G\)
to be a monomial. Write \(F=JG\), \(D=\gcd(G,F)\),
\(G=DR\), \(F=DT\), with \(R,T\) coprime. The
determinant identity gives \(p=Rq\), \(S_0=Tq\).
If \(R\) is nonconstant, \(\deg D\le4\),
\(\deg q\le1\), and the genuine column
\[
                        v=D(C)\mathbf1+dq(C)
\]
has grade at most four. Both \(u=R(C)v\) and
\(Au=T(C)v\) vanish on the strict prefix, so coprimality
forces \(v\) to vanish there too. The root at zero
of \(F\) has multiplicity one higher than that of
\(G=F'\); hence \(D(0)=0\), \(R(0)\ne0\),
and \(q(0)\ne0\) by \(p(0)\ne0\).
Thus \(v\) has its first nonzero actual read at
the first middle zero.

Now \(Lv\) lies in the genuine sixth pure space
\(d\mathcal P_3+\mathbb R d^2\), and vanishes on that
strict prefix and at the pivot by causality and the
zero diagonal of \(L\). If the prefix contains a
complete pair, its at least four distinct labels
detect the entire sixth pure: the pair forces the
square coefficient zero and the four labels detect
the cubic polynomial multiplier. Otherwise the
prefix consists of at least seven distinct labels.
Write \(Lv=dP_3(C)+\gamma d^2\). On every prefix
label the two zero reads of \(v,Lv\) imply
\[
                       qP_3-\gamma D=0 .
\]
Its degree is at most four, so this is a polynomial
identity. At zero it gives \(P_3(0)=0\) since
\(q(0)\ne0\) and \(D(0)=0\). The actual pivot
read of \(Lv\) now forces \(\gamma=0\) because
the active cubic there is nonzero. Hence \(P_3=0\)
and \(Lv=0\) also in this case.

We have obtained an actual anchored grade-at-most-four
kernel column with the first read at the third
interior zero, contrary to the matched flag.
Consequently \(R\) is constant and \(G\mid JG\).
The anchored polynomial primitive ratio is affine
and vanishes at zero; coefficient comparison then
makes \(G=kX^m\), \(k\ne0\). The determinant
identity gives the actual equality
\[
                         Au=Cu/(m+1).
\]
Here the square correction was removed before the
proportional-pair argument. Since \(Au\) vanishes
through the second middle zero and \(y\ne0\),
we have \(u_s=0\).

It remains to rule out this monomial. Every strict-prefix
active label is nonzero and they are all distinct: two
zero reads on a nonzero pair would force the monomial
to vanish there. None of these labels can be \(y\),
since \(u_s=0\) as well. There are exactly eight
nonzero labels overall. Thus the strict prefix has
exactly seven active rows and uses all the nonzero
labels other than \(y\); otherwise there is already
a contradiction. In particular there is an actual
zero read of \(u\) at numerical one (either in that
prefix or at \(s\)).

The actual pointwise product \(uw\) can be nonzero
only at the two middle active zero-clock rows, because
the forward fifth starts at \(r\), the opposite fifth
ends at \(s\), and \(u_s=0\). Write
\(w=H(C)\mathbf1+dq_0(C)\), \(\deg q_0\le2\).
Its product with the forward fifth has reduced linear
cubic coefficient
\[
                       Gq_0+Hp+\Sigma p q_0 .
\]
This polynomial of degree at most seven is zero at
all eight nonzero labels by the actual pair law, so
is identically zero. As \(\gcd(G,p)=1\) (the forward
scalar is monomial and \(p(0)\ne0\)), it follows that
\(q_0=p\ell\), and
\[
                         H=-\ell(G+\Sigma p).
\]
The polynomial \(\ell\) is nonzero since \(H\ne0\).
It must vanish at one: otherwise \(H(1)=0\) gives
\(G(1)+\Sigma(1)p(1)=0\), while the actual active
zero read of \(u\) at clock one gives
\(G(1)+d_i p(1)=0\) with \(p(1)\ne0\).
The complementary cube \(\Sigma(1)-d_i\) would
be zero, forbidden by the leak carrier.

Thus \(\deg\ell\ge1\) and \(\deg p\le1\) by
\(\deg q_0\le2\). The actual forward fifth is not
in grade four, since it begins at the third kernel
pivot. Its monomial must therefore have \(m=5\).
As \(\deg\Sigma p\le4\), the identity for \(H\)
forces \(\deg H=5+\deg\ell\ge6\), contrary to
the opposite fifth bound. This concludes the
anchored-repeat exclusion.

### A reusable prefix-division test for the sixth primitive

The divisor step of the preceding proof can be used
separately. Suppose a genuine column
\(v=D(C)\mathbf1+dq(C)\) has grade at most four,
is forward anchored, vanishes on at least seven active
rows of a strict prefix, and has its first nonzero read
at a zero diagonal. Then \(Lv=0\).
Indeed \(Lv\) is a sixth pure, vanishing on that
prefix and at its pivot. A complete pair forces its
square coefficient zero and four distinct labels then
detect it. Otherwise at the distinct prefix labels
the same two genuine zero reads force
\(qP_3-\gamma D=0\) identically, for
\(Lv=dP_3+\gamma d^2\). If \(q=0\), the prefix
would force \(D=0\) in degree at most four, impossible.
If \(q\) is nonzero, at the pivot clock \(x\) either
\(q(x)=0\) (hence \(D(x)\ne0\) and the identity
forces \(\gamma=0\)), or the identity gives
\[
                   (Lv)_r=\gamma d_r v_r/q(x).
\]
Again \(\gamma=0\), since all three pivot factors
are nonzero. Then \(P_3=0\). This proves the test
with no hypothesis on the sign or whether the
pivot clock is zero.

Consequently for an actual grade-five kernel column
\(u=G(C)+d p(C)\) starting at the third pivot, if
\(Au=JG(C)+d S_0(C)\) has zero square coefficient
and \(GS_0-pJG=0\), the gcd division of the preceding
section forces \(G\mid JG\). Otherwise its coprime
factors give an anchored grade-at-most-four column
starting at the third pivot to which the prefix-division
test applies, contrary to the matched flag. In particular
a proportional first primitive with zero square
coefficient is impossible at a nonzero third-pivot
clock: it forces the monomial ratio
\(Au=Cu/(m+1)\), contradicting the zero pivot read
of \(Au\).

### A repeated nonzero clock at the tenth row forces a one-factor quotient

Now consider the one-row gap with the first middle
pivot at physical ten, and \(z=x\ne0\).
The actual \(Au\) vanishes through the second middle
pivot. Write its reduced active pair
\((R,S)=(JG-\alpha\Pi,S_0+\alpha\Sigma)\), and the
forward fifth pair \((G,p)\). The determinant
\(GS-pR\) vanishes on the eight strict-prefix
active rows with multiplicity, and at the central
label \(x\) since \(Au\) vanishes on both active
copies there. That label is not in the prefix.
Thus the degree-eight determinant vanishes identically.

By the prefix-division test just proved, \(\alpha\ne0\).
In particular \(R(0)=-\alpha\Pi(0)\ne0\), so
\(p(0)=0\) by the determinant identity.
Factor the proportional pairs over the polynomial ring,
absorbing their common polynomial factor into a
pair \((D,q)\), so that
\[
 (G,p)=g(D,q),\qquad (R,S)=k(D,q),
 \qquad \gcd(g,k)=1.
\]
The nonzero reduced scalar at zero gives
\(k(0)D(0)\ne0\) and \(g(0)=0\).
The active strict-prefix reads of
\(v=D(C)\mathbf1+dq(C)\) vanish because the
two multipliers are coprime; its read at the actual
first middle pivot is nonzero because that of \(u\)
is nonzero. If \(\deg g\ge2\), the actual anchored
column \(Cv\) has grade at most four, vanishes
before the pivot (including the literal first row),
and is nonzero there since \(x\ne0\).
The prefix-division test would give \(L(Cv)=0\),
contrary to the matched grade. Therefore after scaling
\(g=X\), and the weighted degree of the pair
\((D,q)\) is exactly four: otherwise \(u=Cv\)
would be in grade four.

The reduced primitive factor \(k\) has degree at
most two and satisfies \(k(0)\ne0,k(x)=0\).
Thus this repeated-clock branch necessarily has
the actual form
\[
 u=Cv,\qquad
 Au=k(C)v+\alpha\Pi(0)e_1+\alpha\Pi(1)e_{20},
 \qquad v=D(C)\mathbf1+dq(C),\quad \deg D\le4,
 \quad\deg q\le1.
\]
The endpoint terms are precisely the literal correction
to reducing \(d^2\) on active pairs. The scalar equation
is the much smaller polynomial identity
\[
 JD_X=kD+\alpha\Pi,\qquad D_X(X)=XD(X),
\]
or, after differentiation,
\[
                       (kD)' +\alpha\Pi'=XD .
\]
All multipliers are polynomials; the quotient column
has nonzero literal read at zero and must not be
treated as a forward-anchored kernel column.
This reduction is necessary, not sufficient for
the repeated-clock case.

### The quotient/opposite pairing is supported at just one active clock

Continue with the repeated nonzero first clock at physical
ten and its one-factor model. The quotient \(v\) need not
be anchored at the literal origin; normalize \(D(0)=1\)
by scaling the forward fifth and the square coefficient.
Its polynomial degree is exactly four: otherwise
\(J(XD)=kD+\alpha\Pi\) would have an uncancelled
degree-six term on the right. Write \(w=H(C)+d q_w(C)\).
The product \((Au)w\) is zero on every actual row,
by support. On active pairs its reduced linear cubic
coefficient is
\[
                   k(D q_w+Hq+\Sigma q q_w).
\]
This has degree at most eight and vanishes at all
nine labels. Therefore
\(D q_w+Hq+\Sigma q q_w=0\) identically.
In particular \(vw\) has the same value at both
active sites of every numerical clock.

For any nonzero label except the repeated middle
label \(x\), at least one of the two active sites is
outside the overlap of \(u,w\): the two middle
rows at \(x\) consume both active sites there, and
the only remaining row of the overlap is at \(y\).
Since \(u=Cv\), the product \(vw\) is zero at the
outside site and hence at both. At numerical zero
the actual active representation \(Au=k(C)v\)
and \(k(0)\ne0\) give the same conclusion directly.
Thus all active pairings of \(v,w\) are confined to
clock \(x\). The only further possible contribution
is the literal first stage, where \(v_1=D(0)=1\),
\(w_1=H(0)\) and \(b_1=1/56\). At the literal
terminal, \(w_{20}=0\).

The genuine quotient is grade four and the opposite
fifth has grade five. Its scalar pairing is paid
through four clock advances. Consequently for
\(0\le j\le4\) the actual scalar moments
\[
 N_j=\int_0^1 X^j D(X)H(X)\,dX
                 -\mathbf1_{\{j=0\}} H(0)/56
\]
satisfy \(N_j=\lambda x^j\) for one scalar \(\lambda\),
possibly zero. In particular
\[
                    N_iN_{j+1}-N_{i+1}N_j=0
                    \qquad(0\le i<j\le3).
\]
The literal-origin term here is essential; omitting it
would incorrectly treat the quotient as anchored.
This scalar-only rank-one test supplements the six
disjoint-primitive moments without retaining any of
the individual cubic reads or the clock hull.

For exact polynomial elimination one may normalize
the Jacobi polynomial as
\[
 P(X)=\Pi(X)/\Pi(0)=
 1-27X+225X^2-825X^3+1485X^4-1287X^5+429X^6 .
\]
Put \(u_0=1/k(0)\), \(v_0=k_1/k(0)\),
\(w_0=k_2/k(0)\) for the coefficients of \(k\).
The scalar primitive equation and literal anchor
give \(\alpha\Pi=-k(0)P\). If
\(D=\sum_{i=0}^4 d_iX^i\), then
\[
 d_0=1,\qquad
 d_i=P_i-v_0d_{i-1}+(u_0/i-w_0)d_{i-2}
 \quad(1\le i\le6),
\]
where \(d_{-1}=0\), and the two tail coefficients
\(d_5,d_6\) must vanish.
The six disjoint-primitive test rows in the five
coefficients of \(H=(1-X)h\) now have polynomial
entries in only the three parameters
\(u_0,v_0,w_0\). Their rank must be at most four,
and the rank-one test above couples their kernel
to the recovered quartic. This is an exact finite
algebraic reduction of the repeated-clock boundary
branch, not yet its exclusion.

#### Exact exclusion of the repeated-nonzero tenth-row quotient

The finite algebraic reduction is inconsistent even before
any additional clock-hull constraints. The standalone exact
replay
`ai-generated/tools/check-dirk14-repeated-boundary-quotient.py`
constructs the six-by-five rational moment matrix on the
coefficients of \(H=(1-X)h\), using the recurrence above.
It imposes its six maximal minors and the two tail equations.
Over \(\mathbb Q[u_0,v_0,w_0]\) their Gröbner basis has
21 members and is zero-dimensional.

Choose rows \(0,1,2,3\) of that matrix in the ordering
\(F,XF,JF,X^2F,XJF,J^2F\), and use their signed four-by-four
cofactor vector as a candidate for the five coefficients of
\(h\). For an actual solution of the six-by-five rank
condition this vector is either zero or proportional to
the true kernel vector: rank four gives the single line
when the four selected rows are independent, and lower
rank makes the cofactor vector zero. Thus the six homogeneous
literal-corrected moment minors necessarily vanish on this
cofactor vector, also covering every rank-deficient case
without a division by a cofactor.

Constructing the six polynomials, reducing them modulo
the initial exact ideal, and adjoining the remainders gives
the exact rational Gröbner basis \([1]\). The replay
checks this over \(\mathbb Q\); no floating-point inference
or lifting of modular zeros is used. The same reduced
contradiction was independently obtained at prime 1009
during development, but the committed replay does not
require a residue-field certificate.

This excludes \(z=x\ne0\) with the first middle pivot
at row ten, in the stipulated one-row-gap chart.
Together with the arithmetic-free anchored repeat exclusion
it excludes **every** intermediate repeat of the first
middle clock in position \((r_3,r_4)=(10,12)\).
Its reflection excludes every intermediate repeat of the
last middle clock in position \((9,11)\). The other
chronological orientation of a nonzero repeat, the
all-distinct one-row gap, and the genuine two-row gap
remain open. This is an exact arithmetic proof, not
a Lean certificate or an unrestricted width-twenty exclusion.

### The remaining repeated-clock orientation has a nonzero prefix determinant

The one-factor quotient construction and its exact
contradiction did not use physical stage ten except
to force the proportional-pair determinant to vanish.
Indeed the prefix-division test requires only seven
active prefix rows; the quotient pairing and the
scalar Gröbner replay do not use the prefix size at all.
Therefore in the other one-row-gap orientation
\((r_3,r_4)=(9,11)\), with the intermediate clock
repeating the first middle clock \(z=x\ne0\), the
determinant
\[
                         \Delta=GS-pR
\]
must be nonzero. Here
\(u=G(C)+dp(C)\), \((R,S)\) are the reduced
active-pair coefficients of the actual \(Au\), and
\(R=JG-\alpha\Pi\).
The determinant has degree exactly eight: its zero
prefix includes seven active rows, complete pairs
counted with multiplicity, and \(R,S\) vanish on the
entire central pair at \(x\). These are eight
prescribed roots and its degree is at most eight.

Write the reduced opposite fifth and its actual
primitive as \((H,q)\), \((K,T)\), respectively.
Among the seven labels other than \(x,y\), let
\(P_L,P_R,P_S\) be the monic hulls of complete
left, complete right, and split pairs. Let
\(D_L=X-y,D_R=1\) if the other copy of the last
middle clock is on the strict left, and
\(D_L=1,D_R=X-y\) otherwise. In particular
\(D_LD_R=X-y\). Put
\(M=P_LP_RP_S\). The strict prefix determinant
and the linear cubic coefficient of \(uw\) satisfy
\[
 \Delta=\delta(X-x)P_L^2P_S D_L,\qquad
 E=Gq+Hp+\Sigma pq=\lambda M,
 \quad \delta\ne0 .
\]
The first identity counts the prescribed eight roots;
the second uses vanishing of the product outside the
two middle labels and the degree-seven linear
coefficient. Neither identity assumes pointwise
silence on the middle pair.

The actual forward primitive vanishes through the
end of the opposite fifth, so its product with that
fifth is zero everywhere. Consequently
\[
                Rq+HS+\Sigma Sq=0,qquad ES=q\Delta .
\]
The remaining orientation has a particularly simple
factor allocation if \(q\ne0\). In this case
\(\lambda\ne0\), and \(S\ne0\):
otherwise the first identity forces \(R=0\),
which would force its scalar primitive to vanish by
the anchor and \(\Pi(0)\ne0\).
Writing \(c=\delta/\lambda\ne0\), cancellation of
the hull gives
\[
 q=P_R q_0,\quad p=P_L p_0,\quad
 G=P_L g,\quad H=P_R h,\quad
 S=c(X-x)P_L D_L q_0,\qquad
 R=-c(X-x)P_L D_L(h+\Sigma q_0).
\]
Here the divisibilities by complete-pair hulls
come from unequal cubic reads on those pairs.
The product coefficient reduces to
\[
                g q_0+h p_0+\Sigma p_0q_0=\lambda P_S.
\]

The opposite primitive \(Nw\) vanishes at the
last middle zero and afterward. Thus its overlap
with the forward fifth is confined to the central
pair at \(x\), and its overlap with \(Au\) is empty.
The actual pair-product identities are therefore
\[
 GT+Kp+\Sigma pT=\mu(X-y)M,\qquad
 RT+KS+\Sigma ST=\nu(X-x)(X-y)M.
\]
Degrees are at most eight and nine respectively.
Multiply the second by \(q\) and use
\(Rq+HS+\Sigma Sq=0\), yielding
\(S(qK-HT)=q\nu(X-x)(X-y)M\).
Multiply the first by \(q\), substitute the same
expression and cancel the hulls. The simultaneous
primitive reconstruction is
\[
 \begin{aligned}
 T&=P_RD_R\,t_0,\
 t_0&=\frac{\mu D_L}{\lambda}q_0-
                    \frac{\nu}{c\lambda}p_0,\\
 K&=P_RD_R\left[
       \frac{\mu D_L}{\lambda}h+
       \frac{\nu}{c\lambda}(g+\Sigma p_0)
                  \right].
 \end{aligned}
\]
No division by \(p_0,\mu,\nu\) is involved, so
this reconstruction includes the pure-forward case
\(p=0\) and either vanishing scalar coefficient.
The separate \(q=0\) case has \(S=0\) by
\(HS=0\) and is not covered by this formula.

If both fifth cubic coefficients are nonzero,
the numbers of complete left/right pairs
\(\ell,r\) satisfy
\(\ell,r\le2\); and \(r-\ell=0\) when the
last-label partner is on the right, \(r-\ell=1\)
when it is on the left. This leaves only five
outside inventories:
\[
 (\ell,r,\#\text{splits})=(0,0,7),(1,1,5),(2,2,3),
                         (0,1,6),(1,2,4).
\]
The two lines with unequal complete-pair counts
have the last-label partner on the left.
These necessary identities reduce the one remaining
chronological repeat orientation without assigning
independent coefficient polynomials to the two
actual first primitives. Its exclusion, and the
all-distinct and genuine two-row-gap cases, remain open.

### A second genuine primitive excludes complete-left pairs away from zero

In the same one-row repeat orientation \((9,11)\), \(z=x\ne0\),
with nonzero \(\Delta\), suppose that the forward square correction
is zero, i.e. \(R=JG\). Then **every complete strict-left label
must be zero**. In particular any inventory with two
complete left pairs is impossible under this correction guard,
including the complete-origin placement. No restriction on the
opposite square correction or the scalar signs is needed.

Indeed write \(U=(G,p)\), \(W=(R,S)\). The two actual zero reads of
\(Au\) at the unequal central cubic values imply that \(X-x\)
divides both coefficients of \(W\). The pair
\[
       V\coloneqq W/(X-x)=(f,q_v)
\]
has grade at most five. On the seven strict-left active rows,
none of which has clock \(x\), it still vanishes. Its determinant
with \(U\) is the nonzero constant times the degree-seven actual
prefix hull obtained by dividing \(\Delta\) by \(X-x\).
The [polynomial module lemma](POLYNOMIAL-READ-MODULE.md) with
shifts \(0,3\) and column grades \(5,5\) shows that \(U,V\)
are a saturated basis of all reduced pairs vanishing on this
strict prefix.

The scalar \(f=JG/(X-x)\) satisfies \(f(0)=f'(0)=0\), since
\(G(0)=0\) and \(x\ne0\). Consequently
\(\boldsymbol v=f(C)\mathbf1+d\,q_v(C)\) is an actual anchored
grade-five vector, including the literal origin. Its actual
primitive \(A\boldsymbol v\) vanishes on the strict prefix by
lower triangularity. Its reduced scalar coefficient has the
form \(Jf-\beta\Pi\). Applying the saturated basis at grade
six gives
\[
 Jf-\beta\Pi=(a_0+a_1X)G+(b_0+b_1X)f .
\]
The value at zero forces \(\beta=0\), since \(\Pi(0)\ne0\)
and both \(G,f\) vanish there. This is why the additional
primitive is available without a new square-correction variable.

Now \(G=((X-x)f)'=(X-x)f'+f\). At zero, \(G\) has exactly
one lower vanishing order than the nonzero \(f\); comparing
the lowest possible degree in the displayed identity forces
\(a_0=0\). If \(a_1=0\), the same comparison gives \(b_0=0\)
and \(Jf=b_1Xf\), so \(f\) is a monomial.
Otherwise differentiate the identity to obtain
\[
 a_1X(X-x)f''
 +[(3a_1+b_1)X-a_1x+b_0]f'
 +(a_1+b_1-1)f=0 .
\]
A nonzero polynomial satisfying this equation cannot have a
multiple root away from \(0,x\): at such a root of multiplicity
\(k\ge2\) the first term has multiplicity exactly \(k-2\),
whereas the other terms have multiplicity at least \(k-1\).
Neither can a nonzero monomial have such a root.

Finally any nonzero complete strict-left label \(a\) is
distinct from \(x\); both \(G(a)=0\) and \(R(a)=0\) follow
from the two unequal actual reads of \(u,Au\) there. As
\(R=(X-x)f\) and \(G=R'\), these force \(f(a)=f'(a)=0\).
The preceding differential identity makes this impossible.

In fact, under the zero-correction guard the numerical origin
must be a complete strict-left label. Both scalar coefficients
\(G,f\) vanish at zero, hence their determinant vanishes there.
The degree-seven strict-prefix hull therefore includes the origin.
If only one active zero occurred in the prefix, its nonzero
cubic read would force both \(p(0)=q_v(0)=0\). The determinant
would then have a double rather than simple root there.
This contradicts saturation. Conversely a complete origin
forces the zero square correction by the two actual reads of
\(Au\) and \(\Pi(0)\ne0\).

Thus zero square correction is **equivalent to a complete
strict-left origin**, and in this case it is the *only*
complete-left label. Also \(G'(0)q_v'(0)\ne0\): the coefficient
of \(X^2\) in the determinant is exactly this product, since
\(f\) has a double zero and \(p(0)=q_v(0)=0\), and saturation
makes the zero at the origin exactly double. In particular
\(G\) has vanishing order one and \(f\) order two.
This excludes the zero-correction parts of all inventories
except \(\ell=1\), including every complete-origin placement
with another complete-left label. No independent choice of
opposite square correction or scalar signs was needed.

The proof is independent of the norm-quotient search and uses
a true extra primitive, not just a fit to the existing two
scalar models. This is a written scope-specific deduction,
not a Lean proof or an unrestricted order-fourteen lower bound.

### The surviving zero-correction scalar model is fixed by one local ratio

Keep the remaining zero-correction chart, so the unique complete
strict-left label is zero. The previous result gives a nonzero
scalar \(f=JG/(X-x)\) of vanishing order exactly two. In fact
\(\deg f=\deg G=5\), since \(G=((X-x)f)'\) has the same degree
as \(f\), and the determinant with the two cubic-coordinate
polynomials of degrees at most two has degree seven.

We can solve the genuine second primitive identity explicitly.
The previously derived relation
\(Jf=a_1XG+(b_0+b_1X)f\) has \(a_1\ne0\): otherwise it
would force \(f\) to be a monomial, contrary to its degree
and vanishing order. Comparing the coefficients of \(X^2\)
and \(X^6\) gives \(b_0=2xa_1\) and \(b_1=1/6-6a_1\).
Introduce the dimensionless parameter
\[
                      \tau\coloneqq 1/(6a_1).
\]
After dividing by the nonzero coefficient of \(X^2\), the
identity determines the entire scalar polynomial:
\[
 \begin{aligned}
 f(X)&=kX^2 P_\tau(X/x),\qquad k\ne0,\\
 P_\tau(Y)&=1-3(1+\tau/3)Y
       +3(1+\tau/3)(1+\tau/4)Y^2\\
       &\qquad -(1+\tau/3)(1+\tau/4)(1+\tau/5)Y^3.
 \end{aligned}
\]
Indeed if \(f=\sum_{j=2}^5 f_j X^j\), comparison of degree
\(j+1\) in its primitive identity gives
\[
    \frac{x f_{j+1}}{f_j}
        =-\frac{5-j}{j-1}\left(1+\frac{\tau}{j+1}\right),
    \qquad 2\le j\le4.
\]
None of these coefficients vanish: a first zero propagates
through the recurrence and contradicts degree five.
In particular \(\tau\notin\{0,-3,-4,-5\}\).

At the repeated middle clock \(x\), \(G(x)=f(x)\), and
the saturated basis has nonzero determinant there. If
\(f(x)=0\) both its scalar coefficients would vanish, which
is impossible. Since
\(P_\tau(1)=-\tau(\tau-1)(\tau-2)/60\), also
\(\tau\notin\{1,2\}\).

The actual middle diagonal determines \(\tau\), without
any scalar root solving. Write \(a=A_{10,10}\ne0\),
\(r=9\), \(m=10\), and let \(\boldsymbol v\) denote the
actual fifth with reduced pair \(V\) above. Its actual
primitive has the full vector identity
\[
       A\boldsymbol v
         =a_1 C\boldsymbol u
                 +(b_0+b_1 C)\boldsymbol v .
\]
To justify the lift, its reduced coefficients are those
already proved by the grade-six module, and both sides
have zero literal origin. A grade-six difference with
zero reduced coefficients is a multiple of the literal
endpoint sum, so that difference is zero.

At row \(r\), the zero diagonal and strict-prefix zeros
give \((A\boldsymbol v)_r=0\). The displayed identity
then gives
\[
                u_r=(4-\tau)v_r .
\]
Because \(u_r\ne0\), \(\tau\ne4\) and \(v_r\ne0\).
At row \(m\), \((A\boldsymbol u)_m=0\) yields
\[
          (A\boldsymbol v)_m
                 =a\left(v_m-\frac{u_m}{u_r}v_r\right).
\]
The bracket is nonzero by the unequal active cubic
values and the nonzero determinant of \(U,V\) at \(x\).
On the other hand the full vector identity expresses
this same read as \(xa_1(\tau-4)\) times that bracket.
Cancelling gives the exact calibration
\[
       a=\frac{x(\tau-4)}{6\tau},
       \qquad \tau=\frac{4x}{x-6a}.
\]
Thus, up to its irrelevant nonzero scale, the whole
forward scalar fifth \(G=((X-x)f)'\) is determined by
the repeated clock and its nonzero intermediate diagonal,
and \(\tau\) avoids all seven listed forbidden values.
This reduces the surviving zero-correction inventory
to a fixed scalar shape, including one actual
chronological read. It is not a closure of the remaining
inventory.

#### Six disjoint primitive moments reduce the shape to five candidates

In this zero-correction case put \(F=JG=(X-x)f\). The true
first, second and third primitives of the forward fifth are
strictly separated from the opposite fifth. Together with
the clock shifts they give the six paid scalar equations
\[
 \int H F=\int HX F=\int HX^2 F=
 \int HJF=\int HXJF=\int HJ^2F=0 .
\]
All costs are at most thirteen. Since \(H=(1-X)h_4\) with
\(\deg h_4\le4\) and \(H\ne0\), the six-by-five moment matrix
of these tests against \((1-X)X^j\), \(0\le j\le4\), must
have rank below five.

Substitute the normalized shape \(60x^3 F/k\) from the
preceding calculation. The common factor of the six
maximal minors is \(x^6(\tau+3)\), known nonzero.
Divide it out, and take the resultants of minor zero
with minors two, four and five in \(\tau\), numbering
by the omitted row starting at zero. The gcd of the
three resultants, up to a nonzero rational scalar,
is \(x^{65}(x-1)^{15}\) times two irreducible degree-ten
factors (of multiplicities one and two).
For each degree-ten factor, compute the gcd of the
six divided minors in \(\tau\) over its characteristic-zero
number field. These gcds are respectively \(\tau\) and
\(\tau-4\) (in either order). Both values have been excluded
by the actual primitive and local read. At \(x=1\) the
ordinary rational gcd is
\[
               \prod_{j=5}^{9}(\tau-j).
\]
Thus the only remaining normalized shape candidates are
\[
                 x=1,\qquad \tau\in\{5,6,7,8,9\}.
\]
The intermediate diagonal is then \(a=(\tau-4)/(6\tau)\).
Each of the five candidates is excluded by the same matched
contact, with no further clock or cubic allocation search.
At \(x=1,\tau=5,6,7,8,9\), exact rational row reduction
of the six-by-five moment matrix gives rank four and
the one-dimensional kernel
\[
                 H\in\mathbb R^\times(1-X)^{\tau-4}.
\]
The matched contact at the last middle pivot \(y\)
has nonzero zeroth moment \(\int PH\) and first moment
\(y\int PH\), where \(P\) is the actual forward sixth.
Its reflected primitive moment is \(\int P J^*H=0\).
But for the displayed monomial,
\(J^*H=(1-X)H/(\tau-3)\). Hence
\[
        0=\frac{1-y}{\tau-3}\int PH,
\]
so \(y=1=x\), contrary to the distinct middle labels
of this orientation. This excludes the entire
zero-correction chart in the nonzero-determinant
one-row repeat, regardless of the opposite correction
and the complete/split inventory. By the earlier
equivalence, the numerical origin cannot be complete
strict-left in this chart. It does not exclude
nonzero-correction or zero-determinant cases, nor
change the unrestricted order-fourteen lower bound.

Exact polynomial and rank replay:
`tools/rk-zero-correction-middle-moments.py`.

### An exact prefix basis also with nonzero square correction

The saturated basis \(U,V=W/(X-x)\) on the seven strict-left
active rows does not require the zero correction: in general
the reduced scalar of \(V\) is \(f=R/(X-x)\), where
\(R=JG-\alpha\Pi\), and \(f(0)=\alpha\Pi(0)/x\).
The full grade-five space is the actual scalar-plus-cubic
space, so the strict-prefix grade-five kernel including the
literal origin has dimension two when \(\alpha=0\), and
dimension one when \(\alpha\ne0\).

At grade six, the literal endpoint sum belongs to the common
space, with scalar model \(\Pi/\Pi(0)\). Thus, for either
correction guard, the following four genuine anchored vectors
form a basis of the grade-six strict-prefix kernel:
\[
 \boldsymbol u,\quad C\boldsymbol u,\quad
 \boldsymbol v_0\coloneqq\boldsymbol v-f(0)(e_1+e_{20}),
 \quad C\boldsymbol v ,
 \qquad
 \boldsymbol v=f(C)\mathbf1+d\,q_v(C).
\]
Their reduced pairs are \(U,XU,V,XV\), a basis by saturation.
The literal-origin condition selects a unique lift of every
reduced pair in this grade; the only ambiguity before anchoring
is a multiple of the endpoint sum. In particular the scalar
model of \(\boldsymbol v_0\) is \(f-\alpha\Pi/x\).

There is consequently a correction-independent additional
necessary scalar condition in the repeated orientation.
The second primitive \(A^2\boldsymbol u\) vanishes through
both repeated middle sites, since \(A\boldsymbol u\) does.
Its reduced pair is a combination of \(U,V\) with quadratic
coefficients; their evaluations at \(x\) must vanish separately
because the determinant of this basis at \(x\) is nonzero.
It is therefore \((X-x)(aU+bV)\) for affine \(a,b\).
Using \((X-x)V=W\) and absorbing the first correction into
the affine square correction of the seventh gives
\[
       J^2G=(X-x)(a_0+a_1X)G
              +(b_0+b_1X)JG+kX\Pi .
\]
The constant term of the final correction vanishes by evaluating
at zero. Thus the same five-column coefficient-space membership
test used in the distinct one-row gap also applies here, without
the restriction \(\alpha=0\). This is a necessary condition
on the actual scalar fifth, not an exclusion of the other
nonzero-correction inventories.

### The remaining repeat uses a nonzero mixed primitive coefficient

In the remaining orientation \((9,11)\) with \(z=x\ne0\),
the opposite fifth model \(H\) cannot be a monomial
in its anchored coordinate \(1-X\). Otherwise the
matched-contact theorem gives \(y=1\).
The opposite strict suffix contains eight active rows,
none at clock one (its pivot read forces \(q(1)\ne0\)).
They must have distinct clocks: two zero reads at a
non-unit label would force the nonzero monomial
\(H\) to vanish there. But neither active copy of
the repeated clock \(x\ne1\) is in that suffix,
so there are at most seven distinct non-unit labels
available. This contradiction is independent of all
factor allocations.

For the \(q\ne0\) reconstruction above, the coefficient
\(\nu\) is necessarily nonzero. If it were zero,
the two displayed reconstructed opposite primitive
coefficients would read
\[
             K=(\mu/\lambda)(X-y)H,\qquad
             T=(\mu/\lambda)(X-y)q .
\]
Since \(K=J^*H-\beta\Pi\), its value at the
literal anchor one gives \(\beta=0\) by \(H(1)=0\).
The primitive ratio is then affine; the nonzero
anchored polynomial forces the ratio to vanish
at one, so \(y=1\) and \(H\) is a monomial
in the reflected coordinate, already impossible.

It follows that after removing an affine clock
multiple of the opposite fifth from its first
primitive, the same scalar hull identity as in
the adjacent distinct analysis is available.
Define
\[
 K'=K-(\mu/\lambda)(X-y)H,\qquad
 \varepsilon=-\nu/\lambda\ne0 .
\]
By the factor allocation,
\(K'=(\nu/(c\lambda))P_RD_R(g+\Sigma p_0)\).
Using the product-coefficient identity and
\(D_LD_R=X-y\) gives
\[
             RK'-\varepsilon (X-x)(X-y)GH
                         =-\nu\Sigma P_\Lambda .
\]
This is again a Jacobi hull divisibility test, with
the *actual* opposite first primitive modified by
a specified linear clock multiple of the fifth.
The term \(\mu\) cannot in general be set to zero;
it records the nonempty overlap of \(u\) and \(Nw\)
at the repeated label. The two square corrections
remain separate.

#### A common quadratic-algebra formulation of this repeat

For \(q\ne0\), the complete/split factor allocation
can be expressed in the quadratic polynomial algebra
\[
 \mathcal B=\mathbb R[X,d]/(d^2-\Sigma d+\Pi).
\]
Conjugation replaces \(d\) by \(\Sigma-d\);
the norm of \(g+d p_0\) is
\(g^2+\Sigma gp_0+\Pi p_0^2\). These operations
are valid in this algebra even when its quadratic
splits; they require no division by a cubic read.

Set \(v=g+d p_0\), \(w_0=h+d q_0\).
Every split label is a zero of the actual product
of the fifths, so its two reduced coefficients
are divisible by \(P_S\). Thus
\[
             vw_0=P_S(\omega+\lambda d),
             \qquad \deg\omega\le3 .
\]
Each split label is also a root of each norm:
one factor vanishes on the corresponding active
cube. The last clock's other copy belongs to the
left or right, respectively, giving the additional
factors \(D_L,D_R\) of the two norms.
The degree counts, using \(r-\ell=\deg D_L\), give
\[
 \operatorname{Nm}(v)=P_SD_L U,\qquad
 \operatorname{Nm}(w_0)=P_SD_R V,
 \qquad \deg U\le3,\quad \deg V\le2 .
\]
Taking norms of the product and cancelling the monic
\(P_S^2\) gives the common low-degree identity
\[
             (X-y)UV=\omega^2+\lambda\Sigma\omega
                              +\lambda^2\Pi.
\]
This packages all complete/split inventories
in a cubic, a quadratic, and a cubic, rather than
separate degree-ten product coefficients.

There is a useful converse reconstruction identity
without choosing any individual cubic values.
Multiplying \(vw_0=P_S(\omega+\lambda d)\) by
the conjugates and comparing the coefficients of
\(d\) gives
\[
 \lambda g=\omega p_0+D_LUq_0,\qquad
 \lambda h=\omega q_0+D_RVp_0.
\]
This requires only polynomial cancellation of
\(P_S\), not inversion of a norm at a clock.
Consequently the split hull also satisfies
\[
 \lambda^2P_S=
 D_LUq_0^2+D_RVp_0^2+(2\omega+\lambda\Sigma)p_0q_0 .
\]
Once the low-degree norm quotients and the two
cubic coefficients are specified, no independent
scalar fifth coefficients or split hull remain.
The scalar primitive equations, actual chronology,
and common Jacobi clock hull are still separate
conditions; the algebraic identities alone are
not sufficient for tableau existence.

The actual reduced first primitives are particularly
simple in this notation:
\[
 \begin{aligned}
 R+dS&=-c(X-x)P_LD_L\overline{w_0},\\
 K+dT&=P_RD_R\left[
       \frac{\mu D_L}{\lambda}w_0+
       \frac{\nu}{c\lambda}\overline v\right].
 \end{aligned}
\]
These are the earlier actual reconstruction,
not a formal replacement for the primitive operator.

In particular the two primitive equations decouple
at the level of their scalar models. Multiply the
forward equation by \(p_0\) and the modified opposite
equation by \(q_0\), and use
\(gq_0+hp_0+\Sigma p_0q_0=\lambda P_S\).
The resulting polynomial equations are
\[
 \begin{aligned}
 p_0(JG-\alpha\Pi)
   &=c(X-x)D_L(q_0G-\lambda P_LP_S),\\
 q_0\left[J^*H-\beta\Pi-\frac{\mu}{\lambda}(X-y)H\right]
   &=\frac{\nu}{c\lambda}D_R(\lambda P_RP_S-p_0H).
 \end{aligned}
\]
For fixed hulls and the low-degree cubic coefficients,
these are linear equations for each of the two scalar
quintics and its square correction. They avoid assigning
independent scalar coefficient polynomials to their
first primitives. The zero coefficient \(p_0=0\)
is retained rather than divided out.

For example, in the two-nonpure inventory
\(\ell=r=2\), independent fifth scalings permit
\(p_0=q_0=1\) and \(D_L=1,D_R=X-y\).
The equations then read
\[
 \begin{aligned}
 JG&=c(X-x)(G-\lambda P_LP_S)+\alpha\Pi,\\
 J^*H&=\left(\frac{\mu}{\lambda}
             -\frac{\nu}{c\lambda}\right)(X-y)H
                      +\frac{\nu}{c}(X-y)P_RP_S+\beta\Pi.
 \end{aligned}
\]
If the origin is complete left then \(\alpha=0\);
the forward equation has at most one anchored
polynomial solution for the fixed hull and parameters,
because the difference of two would satisfy
\(JF=c(X-x)F\) and a nonzero anchored \(F\) has
\(JF/F\) vanishing at zero, while \(cx\ne0\).
The opposite statement holds if one is complete
right and \(y\ne1\). For general inventories no
homogeneous uniqueness or nonzero square correction
is asserted without these checks.


The actual product \(u\odot Nw\) is supported only
on the two physical copies of \(x\), and its weighted
sum is zero because \(Au\) vanishes through the end
of \(w\). Since the first cubic pool is zero and the
sum of the pair weights is nonzero, the reduced
constant coefficient \(GK-\Pi pT\) vanishes at \(x\).
Substitution of the norm formulas gives
\[
                   \mu\omega(x)+(\nu/c)U(x)=0;
\]
indeed that reduced coefficient is
\(P_LP_RP_S(X-y)[\mu\omega/\lambda+
\nu U/(c\lambda)]\).
The actual two forward fifth reads at \(x\) are
both nonzero: the first is its pivot read and
the second is \(-a_{mr}u_r/a_m\), from the nonzero
strict tap and middle diagonal. Thus \(U(x)\ne0\)
by its norm formula. Since \(\nu c\ne0\), both
\(\mu\) and \(\omega(x)\) must be nonzero, and
\(\mu/\nu\) is determined rather than an extra
independent coefficient. This excludes zero mixed
first-primitive coefficient throughout this orientation.

The two middle clocks can likewise be recovered
without the sixth contacts. The exact scalar moments
\(m_j=\int_0^1 X^jGH\), \(0\le j\le3\), are
supported on just \(x,y\). The pool at \(x\) is
nonzero by \(\omega(x)\ne0\). At \(y\) only the
middle pivot can contribute: if its product were
zero, both active products at this clock would
vanish, contradicting \(E(y)=\lambda M(y)\ne0\).
Thus both coefficients of this two-clock moment
sequence are nonzero. Put \(\delta=m_0m_2-m_1^2\).
Then \(\delta\ne0\) and
\[
 x+y=\frac{m_0m_3-m_1m_2}{\delta},\qquad
 xy=\frac{m_1m_3-m_2^2}{\delta}.
\]
These are two actual support pools and the ordinary
paid moments, not a freely fitted two-node quadrature.
The roots may be assigned to either chronological
endpoint until further conditions distinguish them.

Finally, split endpoint labels restrict the norm
quotients themselves. If zero is split, the left
zero read and \(G(0)=0\) imply \(g(0)=p_0(0)=0\).
The forward norm has a double zero there, so
\(X\mid U\). Reflection gives \((X-1)\mid V\)
if one is split. In particular the respective
endpoint cannot be split if its cubic coefficient
\(p_0\) or \(q_0\) is a nonzero constant. No split
label can be a common zero of both \(p_0,q_0\):
both scalar factors would vanish there as well,
contradicting the simple zero of the linear
coefficient \(\lambda P_S\). These statements
include the pure-forward case, with the zero
coefficient treated separately from a nonzero
constant.

The pure-opposite case \(q=0\) also has a fixed
inventory. The two product identities give
\(S=0\), hence \(\Delta=-pR\ne0\) and \(p\ne0\).
Since \(w=H(C)\) is pure and has nonzero last
read at \(y\), the other copy of \(y\) must be
strictly to the left. Thus the complete-pair
counts obey \(r=\ell+1\). The eight suffix
rows have \(8-r\) distinct numerical labels,
all zeros of \(H\) in degree at most five,
so \(r\ge3\). But \(p\ne0\) in degree at most
two forces \(\ell\le2\). Necessarily
\[
              (\ell,r,\#\text{splits})=(2,3,2).
\]
In this inventory
\[
 p=aP_L,\quad H=bP_RP_S,\quad
 R=c(X-x)(X-y)P_LP_S,\qquad abc\ne0 .
\]
The first two follow from the complete-pair and suffix
zeros. For the third, the reduced primitive is pure
clock, vanishing on all strict-prefix labels and the
two middle clocks, six distinct roots in degree at most
six; it is nonzero by \(\Delta\ne0\).
The opposite primitive coefficient \(T\) must vanish
at the three complete right labels, so
\(T=d_0 P_R\).
If \(d_0=0\), the overlap identity
\(GT+Kp+\Sigma pT=\mu(X-y)M\) forces
\(K\) to be a multiple of \((X-y)H\), which
would again imply zero square correction and a
monomial opposite fifth. Thus \(d_0\ne0\).
Writing \(G=P_L g\), the same identity now gives
\[
                    K=P_R\left[
                \frac{\mu}{a}(X-y)P_S
                   -\frac{d_0}{a}(g+a\Sigma)\right].
\]
In particular the coefficient of \(P_\Lambda\) in
the reduced linear coefficient of \((Au)(Nw)\)
is nonzero also in this case. These are necessary
reductions of the only remaining one-row repeat
orientation, not its full exclusion.

### The all-distinct gap: a second-primitive pencil from the long prefix

By reflection it suffices in the all-distinct one-row gap
to take the first middle zero at physical ten and the
second at twelve. Retain their respective clocks \(x,y\),
the intervening clock \(z\), diagonal \(a\), and the
nonzero local primitive reads derived above.
The eight strict-prefix active rows define a monic
degree-eight hull counted with multiplicity of
complete pairs. The determinant of any two reduced
pairs of grades five and six vanishing on this prefix
is divisible by this hull; its degree is at most eight.
If the determinant is nonzero it is a scalar multiple
of the hull.

In particular suppose the reduced pairs of \(u,Au\)
have nonzero determinant. The [saturated polynomial module lemma](POLYNOMIAL-READ-MODULE.md)
with shifts \(0,3\), column grades \(5,6\) and eight actual
prefix reads gives degrees at most two and one on their
coefficient polynomials for any prefix-zero seventh; at
grade six the bounds are one and zero.
For the full forward-anchored sixth, a difference
supported only on the literal endpoints is zero:
its reduced pair zero forces scalar model proportional
to \(\Pi\), and the literal origin anchor eliminates it.
For a seventh the corresponding anchored difference can
only be a multiple of the literal terminal axis.

It follows that the actual sixth kernel column starting
at the second middle zero is a nonzero multiple of
\[
          (C-xI)u-\lambda Au,qquad
                          \lambda=(z-x-a)/a.
\]
In fact its affine coefficient on \(u\) vanishes at
the first pivot, and the middle-row read of \(Au\)
is nonzero. The preceding local primitive formulas
give exactly the indicated ratio at the intermediate row,
including \(\lambda=0\). In particular this is an
actual commutator-kernel vector, not just a scalar model.

Applying the same module description to the actual
second primitive gives
\[
 A^2u=(C-xI)(d_0+d_1C)u+(e_0+e_1C)Au+\gamma e_{20}.
\]
Here the factor \(C-xI\) follows by evaluating at
the first middle zero.
At the intervening row and the second pivot respectively,
the actual reads give the further linear equations
\[
 \begin{aligned}
 \lambda(d_0+d_1z)+e_0+e_1z&=a,\\
 (y-x)(d_0+d_1y)u_s+(e_0+e_1y)(Au)_s
             &=\frac{y-x}{1+\lambda}(Au)_s .
 \end{aligned}
\]
The second follows either from the kernel vector just
displayed and the zero diagonal at its first nonzero
row, or directly from the local block transport.
The factor \(1+\lambda=(z-x)/a\) is nonzero.
The true scalar model equation is
\[
 J^2G=(X-x)(d_0+d_1X)G+(e_0+e_1X)JG+kXD_6 .
\]
All the clock and diagonal parameters here were recovered
from the ten scalar words in the preceding distinct-gap
section. The ratio \(u_s/(Au)_s\) is also fixed by that
three-column realization, and the denominator is nonzero
by the strict taps and distinct clocks. These equations
give a finite coefficient-pencil test on the remaining
scalar models, without choosing any interior cubic reads.

There is a separate rank-one branch. If the determinant
of the reduced pairs of \(u,Au\) is zero and \(x\ne0\),
the prefix-division test rules out zero square correction.
The same coprime multiplier argument as for the repeated
boundary then forces
\[
 u=Cv,\quad Au=k(C)v+\alpha\Pi(0)e_1+\alpha\Pi(1)e_{20},
 \quad v=D(C)+dq(C),\quad \deg D=4,\ \deg q\le1,
 \quad \deg k\le2,\quad k(0)D(0)\ne0,\ k(x)=0 .
\]
This reduction uses proportionality and the actual
strict prefix, not equality of two middle clocks.
If the reduced pair of the next sixth kernel column
had nonzero determinant with that of \(u\), the
grade-six module would express \(Au\) as an affine
clock multiple of \(u\) plus a constant times that
sixth; the latter coefficient would be zero by the
first determinant. This would force scalar \(JG\)
to be an affine multiple of \(G\), impossible with
\(x\ne0\) and the zero pivot read.
Hence the next sixth is also proportional to the
reduced pair of \(v\). If this pair is coprime,
its coefficient is a polynomial of degree at most
two and must vanish at \(x\) and \(z\), where
\(v\) has nonzero reads (at \(z\)
because \(Au\) does). It is therefore a nonzero
scalar multiple of \((X-x)(X-z)\).
After scaling that sixth, its true scalar model is
\[
 P=(X-x)(X-z)D-xzD(0)\Pi/\Pi(0).
\]
It must satisfy the nonzero matched-sixth contact
at \(y\) proved earlier. If the pair has a common
factor \(h\), divide it out first: the new multiplier
has degree at most \(2+\deg h\) and still vanishes
at \(x,z\), since both actual reads there are nonzero.
One cannot substitute the quadratic multiplier of the
coprime case without excluding this shared-factor case.
The literal correction
is again essential in this formula.
The case \(x=0\) with proportional primitive
remains a separate branch. None of these pencil
reductions asserts the all-distinct gap impossible.

### The two-row gap: recover the actual local primitive and clock pencils

For the remaining two-row gap use the two genuine
sixth columns in either orientation
\[
 U=(Au,(C-xI)u),\qquad W=(Nw,(yI-C)w).
\]
This choice of sign in the opposite second column
is only for convenience. Their scalar models are
\[
 f=(JG,(X-x)G)^{\mathsf T},\qquad
 g=(J^*H,(y-X)H)^{\mathsf T}.
\]
Both have zero reads at their respective middle zero
and beyond it on the strict exterior side. Put
\(I=\{r+1,r+2\}\), the two interior nonzero-diagonal
rows, and use the actual interior clock and primitive
blocks \(Z=C_{I,I}\), \(T=A_{I,I}\).
Since all strict inputs of \(U\) through \(r\)
are zero, the interior restriction of \(AU\) is exactly
\(T U_I\). This gives three paid two-by-two
scalar moment matrices:
\[
 \begin{aligned}
 M_0&=\int_0^1 g f^{\mathsf T}
             =W_I^{\mathsf T}B_I U_I,\\
 M_C&=\int_0^1 Xg f^{\mathsf T}
             =W_I^{\mathsf T}B_I Z U_I,\\
 M_A&=\int_0^1 g(Jf)^{\mathsf T}
             =W_I^{\mathsf T}B_I T U_I .
 \end{aligned}
\]
The last matrix, like the clock matrix, uses total
grade at most thirteen. Thus if \(M_0\) is
invertible, the actual two interior read matrices
are both invertible. In the basis supplied by
\(U_I\), the **actual** local clock and primitive
matrices are exactly
\[
 C_\#=M_0^{-1}M_C=U_I^{-1}ZU_I,
 \qquad A_\#=M_0^{-1}M_A=U_I^{-1}TU_I .
\]
In particular the interior clocks are the two
real eigenvalues of the first matrix, and the
interior diagonals are the two nonzero real eigenvalues
of the second, with their chronological labels
recovered by simultaneous triangularity. A further
necessary scalar condition is
\[
                 \det(C_\# A_\#-A_\# C_\#)=0,
 \qquad \det A_\#\ne0 .
\]
Indeed in physical coordinates the clock matrix
is diagonal and \(T\) is lower triangular. This
condition can be tested directly from the three
scalar moments, clearing only powers of
\(\det M_0\). If the interior clocks are distinct,
write their two spectral projectors as
\(E_{z_1},E_{z_2}\).
Chronological triangularity requires
\(E_{z_1}A_\# E_{z_2}=0\) for the actual earlier/later
ordering; both possible orders can be tested.
If the clocks coincide, the stronger equality
\(C_\#=z_1I\) is required.

These are actual local-block identifications,
not numerical fits or an attempt to conjugate
the entire RK tableau. They apply without
assuming a chain or parallel-path sparsity pattern.
The singular \(M_0\) case must remain separate:
the two clock/primitive images may be observable
only on a smaller subspace, and invertibility
of the interior primitive by itself does not
justify division by the moment matrix.

### Singular two-row moment pencil and a shifted disjoint primitive

If the two-row moment matrix \(M_0\) is singular,
at least one of the physical two-by-two read matrices
\(U_I,W_I\) is singular (every interior weight is
nonzero). Reflect as necessary and suppose \(U_I\)
is singular. Use the normalized forward interior
vectors \(k,\zeta\) of the block transport formula.

If \(k=0\), that formula gives \(T\zeta=0\),
hence \(\zeta=0\) by the nonzero interior diagonals.
Therefore any nonzero value of \(u_I\) must lie at
an interior clock equal to \(x\). If no such repeat
exists, \(u_I=0\), and \(k=v+T\theta=0\) forces
the actual input column \(v=A_{I,r}\) to vanish.
Neither intermediate vertex is then on a strict
dependency path from the first middle zero to the
second. This contradicts the canonical genuine
two-row-gap reduction. In particular the case
\(k=0\) is excluded when the four central clocks
are all distinct, or when the two middle-zero
clocks coincide (their two active copies already
exhaust that label). If \(x\ne y\) and \(k=0\)
in a surviving repeated branch, the terminal
transport also gives \((Au)_s=0\), so the six
disjoint-primitive scalar moments apply unchanged.

Otherwise \(k\ne0\), and singularity means precisely
\(\zeta=\lambda k\) for some scalar \(\lambda\).
The actual grade-six vector
\[
                       V=(C-xI)u-\lambda Au
\]
vanishes through both intermediate rows. The
commutator equation for \(u\) gives
\(AV=(C-xI)Au-(1+\lambda)A^2u\).
At the second middle zero the block transport gives
\[
 (y-x)(Au)_s = (1+\lambda)h k u_r
                           =(1+\lambda)(A^2u)_s.
\]
Thus both \(AV\) and \((C-yI)V\) vanish through
the second middle zero, irrespective of whether
\(V_s\) is zero. Their scalar models
\[
 J((X-x)G-\lambda JG),\qquad
 (X-y)((X-x)G-\lambda JG)
\]
are each orthogonal to \(H,XH,J^*H\) by the
paid grade-seven by grade-six pairings.
These are six explicit scalar tests for a
singular physical read matrix, rather than a
transfer through an inverse moment matrix.

The local relation now reads
\[
                 (1+\lambda)T k=(Z-xI)k.
\]
If \(\lambda=-1\), every nonzero component of
\(k\) is at an interior clock equal to \(x\);
in particular this cannot happen in the all-distinct
case. If the actual vector \(V\) is zero,
then its scalar model forces
\((X-x)G=\lambda JG\), which for a nonzero
anchored \(G\) requires \(x=0\) and \(G\)
monomial by coefficient comparison. These
degenerate cases are retained explicitly.

### The nonsingular two-row gap has a four-dimensional moment realization

This extends the interior moment pencil to the two actual
zero-diagonal pivots. It eliminates all independent tap
parameters whenever \(M_0\) is invertible, including
repeated clocks after the linear compatibility checks
below.

Continue to use the signs of the preceding two-row
pencil, in particular \(g_2=(y-X)H\), and write
\(m_{ij}=\int H X^iJ^jG\). Set
\[
 Z_*=M_0^{-1}M_C,\qquad T_*=M_0^{-1}M_A,
 \qquad
 (Z_*-xI)\xi=\mathbf e_2,\qquad
 \ell(yI-Z_*)=\mathbf e_2^\mathsf T M_0.
\]
Here \(\mathbf e_1,\mathbf e_2\) are the two coordinate
vectors in the interior basis. The actual interior
forward fifth has coordinates \(\xi\) in the basis
\(U_I\), since the second column of \(U_I\) is
\((C_{I,I}-xI)u_I\). Similarly the actual interior
weighted opposite row has coordinates \(\ell\), since
the second column of \(W_I\) is \((yI-C_{I,I})w_I\).
If neither interior clock is an endpoint clock, both
linear equations uniquely determine these coordinates.
Otherwise solve the equations without dividing by a
vanishing determinant. Inconsistency excludes the
chart; a compatible repeated endpoint leaves at most
one free parameter in each of the two equations
(their nonzero right sides exclude a zero coefficient
matrix).

The paid fifth-by-sixth boundary differences
\[
 d=\int_0^1 H f^\mathsf T-\ell,\qquad
 a=\int_0^1 gG-M_0\xi
\]
are exactly \(b_sw_s U_{s,:}\) and
\(b_ru_r W_{r,:}^{\mathsf T}\), respectively.
If \(x\ne y\), the endpoint products are
\[
 \alpha=\frac{a_2}{y-x},\qquad
 \gamma=\frac{d_2}{y-x}.
\]
If \(x=y\), require \(a_2=d_2=0\) and choose the
endpoint products with \(\alpha+\gamma=m_{00}-\ell\xi\).
This last sum is their only constraint from the ten
word moments.
In the four physical rows from \(r\) to \(s\),
take the basis with first column \(u_r\mathbf e_r\),
middle two columns \(U_I\), and last column
\(\mathbf e_s/(b_sw_s)\).
Both endpoint basis factors are nonzero by the matched
pivot property. This is only a change of basis for
linear word pairings, not a change of the RK tableau.
The local clock, forward fifth and weighted opposite row
in this basis are
\[
 \mathcal C=\operatorname{diag}(x,Z_*,y),\qquad
 \mathcal U=(1,\xi^{\mathsf T},\gamma)^{\mathsf T},
 \qquad \mathcal W=(\alpha,\ell,1).
\]
For each choice of compatible coordinates the local
primitive is uniquely determined:
\[
 \mathcal A=
 \begin{pmatrix}
  0&0&0\\
  v&T_*&0\\
  e&h&0
 \end{pmatrix},
 \qquad
 \begin{aligned}
 v&=\mathbf e_1-T_*\xi,\\
 h&=\mathbf e_1^\mathsf T M_0-\ell T_*,\\
 e&=d_1-h\xi.
 \end{aligned}
\]
Indeed the interior forward first primitive has
coordinates \(\mathbf e_1\), the interior weighted
opposite first primitive has row
\(\mathbf e_1^\mathsf T M_0\), and the last forward
first-primitive coordinate is \(d_1\). These facts
give the three displayed equations.

There is also a scalar converse. Given the two anchored
polynomials \(G,H\) and two endpoint numbers \(x,y\),
form the same integrals and matrices. Assume \(M_0\)
is invertible and the indicated linear compatibility
conditions admit solutions. Then the displayed
realization automatically satisfies both endpoint
commutator equations and realizes **all ten** normal
word moments of lengths at most three. No additional
unknown tap, endpoint product, or independent word
residual is necessary at this level.

For the proof, the primitive identity
\(XJ-JX=J^2\) and its adjoint give
\[
 T_*(\mathbf e_1+\mathbf e_2)=(Z_*-xI)\mathbf e_1,
 \qquad
 (\mathbf e_1+\mathbf e_2)^\mathsf T M_0T_*
     =\mathbf e_1^\mathsf T M_0(yI-Z_*).
\]
These are the two interior commutator equations.
By construction
\[
 \mathcal A\mathcal U=(0,\mathbf e_1^\mathsf T,d_1)^\mathsf T,
 \qquad
 \mathcal W\mathcal A=(a_1,\mathbf e_1^\mathsf T M_0,0).
\]
For the first coordinate of the second identity, use
\(\int HJG=\int (J^*H)G\): it gives
\(e+\ell v=d_1+\ell\mathbf e_1-\mathbf e_1^\mathsf T M_0\xi=a_1\).
The last coordinate of the forward commutator vanishes
because
\[
 \begin{aligned}
 h(\mathbf e_1+\mathbf e_2)
 &=\int H(X-x)JG-\ell(Z_*-xI)\mathbf e_1\\
 &=(y-x)(\int HJG-\ell\mathbf e_1)=(y-x)d_1.
 \end{aligned}
\]
The second equality uses
\(\ell(yI-Z_*)\mathbf e_1=(M_0)_{21}
=\int(y-X)HJG\).
The first coordinate of the opposite commutator
vanishes by the reflected calculation (or directly
using \((Z_*-xI)\xi=\mathbf e_2\)).
Consequently both commutators vanish at their
respective actual input/row; no commutator constraint
on the interior matrix alone is assumed.

For completeness, the zeroth and first pure
clock moments agree by the endpoint products:
\[
 \alpha+\gamma+\ell\xi=m_{00},\qquad
 x\alpha+y\gamma+\ell Z_*\xi=m_{10}.
\]
For distinct endpoints the first uses
\(\mathbf e_2^\mathsf T M_0\xi+\ell\mathbf e_2
=(y-x)\ell\xi\); the second follows from
\((Z_*-xI)\xi=\mathbf e_2\).
For equal endpoints the first was imposed directly,
and the second follows from \(d_2=0\).
The zeroth first-primitive moment agrees by the
definition of \(d_1\). All the remaining normal
moments agree using entries of the three
reconstructed two-by-two matrices:
\[
 \begin{array}{ll}
 (M_0)_{11}=m_{02}, & (M_0)_{21}=ym_{01}-m_{11},\\
 (M_0)_{22}=-m_{20}+(x+y)m_{10}-xy m_{00},
     & (M_A)_{11}=m_{03},\\
 (M_A)_{21}=ym_{02}-m_{12},
     & (M_C)_{21}=ym_{11}-m_{21},\\
 (M_C)_{22}=-m_{30}+(x+y)m_{20}-xy m_{10}.&
 \end{array}
\]
These equalities hold for the realization as well as
the scalar moments (its two forward and opposite
sixth read matrices are exactly the reconstructed
ones). All rearrangements of words of length at
most three are valid by the two commutator equations.

Thus, subject to the stated linear compatibility
conditions, a local real triangular
word realization exists precisely when the interior
pair \((Z_*,T_*)\) has a common real basis with
\(Z_*\) diagonal and \(T_*\) lower triangular with
nonzero diagonal. Distinct real interior eigenvalues
reduce this to the two spectral-projector tests; a
repeated interior clock requires \(Z_*\) scalar and
real nonzero eigenvalues of \(T_*\).
The additional chronological requirement that both
interior rows lie on an actual strict dependency
path, the Jacobi clock hull, and the original
rooted/cubic conditions remain necessary and can now
be tested on the recovered data. This converse is
only about the paid local linear words; it does not
construct a full RK method or close the unrestricted
stage bound. The singular moment pencil still requires its
separate branch. No repeated clock was silently
divided out in this construction.

In the invertible pencil, repeated endpoint clocks
are necessarily chronological: the first interior
clock cannot equal \(x\), and the second cannot equal
\(y\). In physical coordinates the first row of
\(T(\zeta+k)=(Z-xI)k\) reads
\(a_1(\zeta_1+k_1)=(z_1-x)k_1\).
If \(z_1=x\) then \(\zeta_1=0\) by definition and
\(k_1=0\) by the nonzero diagonal, making the whole
first row of \(U_I\) zero. Reflection gives the second
restriction. Further, if the second interior clock
equals \(x\), the second row of \(U_I\) has
\(\zeta_2=0\), \(k_2\ne0\), and
\(a_2 k_2=-T_{21}(\zeta_1+k_1)\), forcing the strict
interior tap \(T_{21}\ne0\). The first interior clock
equal to \(y\) has the reflected consequence. Hence
a repeat of either endpoint in a nonsingular
two-row gap requires a genuine chain through the
interior, not parallel paths.

### Pure forward fifth at the remaining repeated middle clock

Return to the one-row repeat \((r_3,r_4)=(9,11)\),
\(z=x\ne0\), with nonzero \(\Delta\). Suppose
\(p=0\), so that the genuine forward fifth is the
pure clock vector \(u=G(C)\mathbf1\).
The seven active strict prefix rows use \(7-\ell\)
distinct labels, each a zero of \(G\). As \(G\)
has degree at most five, \(\ell\ge2\).
The opposite cubic coefficient cannot vanish (else
the product allocation gives \(\Delta=0\)).
Its degree at most two implies \(r\le2\).
The pair count \(r-\ell\in\{0,1\}\) therefore gives
the unique inventory
\[
 \ell=r=2,\quad \#\text{splits}=3,\quad D_L=1,
 \qquad G=g_0P_LP_S,\quad q=q_0P_R,\quad g_0q_0\ne0.
\]
The other copy of \(y\) is on the right. In particular
the label zero belongs to \(P_LP_S\) by anchoring.

The common quadratic-algebra argument above gives
\(\mu\ne0\) directly. Since \(p=0\), its zero
constant coefficient at the repeated label is just
\(G(x)K(x)=0\); as \(G(x)\ne0\), this gives
\(K(x)=0\). No separate local calculation for pure
fifths is needed.

#### A complete origin gives a factored primitive

If zero is a complete left clock, write the other
complete left clock as \(a\ne0\). The actual first
primitive vanishes on both copies of zero, \(a\),
and \(x\). Its constant reduced coefficient
is \(JG-\alpha\Pi\). Evaluation at zero forces
\(\alpha=0\), since \(JG(0)=0\) and \(\Pi(0)\ne0\).
As \(G\) vanishes at zero and \(a\) but not at \(x\),
the scalar first primitive, up to a nonzero scale,
has the exact form
\[
 F=JG=X^2(X-a)^2(X-x)(X-b),\qquad x\ne b.
\]
The remaining factor \(b\) need not be a clock.

The actual seventh \(A(Cu)\) also vanishes at the
three complete labels: on the strict prefix all
\(u\) reads are zero, and in the middle block the
two equal-clock contributions cancel exactly as
for \(Au\).
Its reduced scalar coefficient has the form
\(J(XG)-D_6(\alpha_0+\alpha_1 X)\), with the usual
Jacobi polynomial normalized monic; here \(\alpha_0=0\)
by the same complete-zero read. Since
\(J(XG)=XF-JF\), the remaining two complete labels
force
\[
       aD_6(a)JF(x)-xD_6(x)JF(a)=0.
\]
This one condition remains valid for arbitrary
positions of all the other clock labels.

If \(a=1\), both literal labels are complete left.
The four distinct proper roots of
\[
 Q=(X-x)F'/[X(X-1)]
\]
belong to the degree-seven proper Jacobi clock hull.
It must therefore be \(Q\) times a cubic. Since
the hull is orthogonal to every degree-at-most-four
polynomial under the weight \(X(1-X)\), the five-by-four
matrix
\[
 M_{ij}=\int_0^1 X^{i+j+1}(1-X)Q(X)\,dX,
 \quad 0\le i\le4,\quad 0\le j\le3
\]
has rank less than four. Take its minors on rows
\((0,1,2,3)\) and \((0,1,2,4)\) and their resultants
with the displayed primitive condition, eliminating
\(b\). After removing only known nonzero factors,
the two rational resultants have degrees 32,32 in
\(x\) and gcd one. This excludes \(a=1\) exactly.
The shared replay is
`ai-generated/tools/check-dirk14-pure-forward-complete-origin.py`.

The terminal split is impossible for either origin
placement, directly from the anchor: the opposite
coefficient \(q=q_0P_R\), \(q_0\ne0\) constant, cannot
vanish at a split label one, whereas \(H(1)=0\)
and the actual right zero read require it to vanish
there. The earlier exact certificates for the
complete-origin terminal split and repeated terminal
(\(x=1\), excluded structurally below) are still
available in the same checker and in historical
revision `bdda236`. They are no longer needed
for the logical argument.

#### A terminal label on the right: pure primitive and three-clock reconstruction

Stay in the pure-forward inventory.
If either middle clock equals one, its zero reduced
constant coefficient \(K(1)=0\) forces the opposite
square correction to vanish. For \(y=1\) this zero
is from both actual opposite primitive reads; for
\(x=1\) it is the repeated-pool identity just proved.
Thus \(K=J^*H\). At the two complete right clocks
both \(H\) and \(K\) vanish, so \(K\) has double
roots at both. Anchoring at one and \(H(1)=0\)
give another double root at one. The other middle
clock is also a root of \(K\), a seventh root
counting multiplicity. This contradicts
\(\deg K\le6\) and its nonzero actual read.
Hence \(x=1\) and \(y=1\) are both excluded without
elimination, regardless of whether zero is complete
left or split. This subsumes the earlier rational
resultant for complete origin and \(x=1\); its
exact replay is preserved.

The only remaining complete-origin terminal placement
has one as a complete right clock. Write
\(P_R=(X-1)(X-t)\). Again \(K=J^*H\) because
the complete right pair at one has zero primitive
reads. The two complete right labels are double
roots of \(K\); the repeated label \(x\) and
last label \(y\) are also roots, by the actual
primitive transport and the right partner of \(y\).
All four labels are distinct. Thus, after independent
normalization of the two fifths and their primitives,
\[
 F=X^2(X-a)^2(X-x)(X-b),\quad G=F',\qquad
 K=(X-x)(X-y)P_R^2,\quad H=-K'.
\]
This is a fully determined factor pattern, rather
than independent quintic coefficients.

The six disjoint primitive moments include
\(\int HJF=\int HXJF=\int HJ^2F=0\).
Integration by parts with \(K(1)=0\) gives
\[
                 \int KF=\int XKF=0 .
\]
But
\[
 FK=X^2(X-a)^2(X-x)^2P_R^2\,(X-b)(X-y).
\]
The first factor is nonnegative and positive almost
everywhere on \((0,1)\). Consequently \((X-b)(X-y)\)
is the monic quadratic orthogonal to \(1,X\) for
that positive weight. It has two distinct roots
in \((0,1)\). In particular both \(b,y\) are strictly
interior, even though no such assumption was made
about the tableau clocks.

There is also no repeated root \(b=a\) of \(F\).
In that case \(F\) would have at most three distinct
roots, while \(FK=W(X-b)(X-y)\) could have at most
two sign changes. The shared primitive root-count
test excludes this immediately. Also \(b\ne0,x,y\)
by the preceding quadratic orthogonality.

The remaining factor equations permit a direct
reconstruction from just the three proper clocks
\(x,y,t\). Define the cubics
\[
 U=G/[X(X-a)],\qquad V=-K'/P_R,\qquad N_0=(X-x)P_R.
\]
The previous opposite primitive reconstruction,
with \(p_0=0\), \(q_0\ne0\), \(\mu\nu\ne0\),
says exactly that \(U\) lies in the span of
\(V,N_0\), with both coefficients nonzero.
Their leading coefficients are \(6,-6,1\),
respectively. Thus for one scalar \(\theta\ne0,1\),
\[
                    U=-\theta V+6(1-\theta)N_0 .
\]
Let \(T\) be the monic degree-seven proper Jacobi
clock hull. Since all clocks in this inventory are
distinct apart from their designated physical copies,
\[
 T=(X-a)(X-x)(X-y)(X-t)U/6.
\]
The proper distinct clocks \(x,y\) already recover
both Jacobi parameters from \(D_5/D_6\), as in
the previous hull calculation. Specifically, with
\(d_z=D_5(z)/D_6(z)\),
\[
 \kappa=(x-y)/(d_x-d_y),\qquad \tau=x-\kappa d_x,
 \qquad T=(X-\tau)D_6-\kappa D_5.
\]
The denominator is nonzero because \(x,y\) are
distinct actual roots and \(\kappa\ne0\).

Evaluation of the cubic relation exhibits three
collinear scalar values. Define
\[
 \begin{aligned}
 \rho_1&=\frac{3T(1)}{(1-x)^2(1-y)^2(1-t)^2},\\
 \rho_t&=\frac{3T'(t)}{(t-x)^2(t-y)^2(t-1)},\\
 \rho_x&=\frac{6T'(x)}{(x-y)^2(x-t)^2(x-1)} .
 \end{aligned}
\]
At \(1,t,x\) the cubic \(N_0\) vanishes.
Direct differentiation of the factored \(K\)
gives
\[
       \rho_1=\theta(1-a),\qquad
       \rho_t=\theta(t-a),\qquad
       \rho_x=\theta(x-a).
\]
All the denominators are nonzero, and
\(T(1),T'(x),T'(t)\ne0\). In particular the first
two values recover
\[
 \theta=(\rho_1-\rho_t)/(1-t),\qquad a=1-\rho_1/\theta.
\]
A zero reconstructed \(\theta\) is inadmissible.
At the fourth point \(y\), the remaining cubic
identity reads
\[
 \frac{6T'(y)}{(y-x)^2(y-t)^2(y-1)}
                  =(6-5\theta)(y-a).
\]
With \(T(a)=0\) and these four identities, the
entire cubic relation follows by interpolation.
Indeed the four evaluation points \(1,t,x,y\)
are distinct and the quotient
\(6T/[(X-a)(X-x)(X-y)(X-t)]\) is then a cubic.

The last non-clock root \(b\) is recovered from the
quadratic coefficient of that cubic:
\[
 U=6X^3-(4a+5b+5x)X^2+
       (3ab+3ax+4bx)X-2abx.
\]
After computing \(b\) from this coefficient the
two lower coefficients, the complete-origin
primitive condition, and the positive orthogonal
quadratic condition above remain to be tested.
In particular none of \(a,b,\theta\), nor either
Jacobi parameter, needs to be an independent
elimination variable in the last complete-origin
placement. This reduces it to three proper clocks
and a small set of scalar equalities; it is not
yet an exclusion of that placement.

#### Same reconstruction when zero is split and one is complete right

The pure opposite primitive factorization and the
cubic relation did not use the location of zero.
For this placement still put \(P_R=(X-1)(X-t)\),
\(K=(X-x)(X-y)P_R^2\), \(H=-K'\) and
\(V=-K'/P_R\), \(N_0=(X-x)P_R\).
Normalize the forward fifth to leading coefficient
six and set \(U=G/P_L\). The reconstruction again gives
\[
                    U=-\theta V+6(1-\theta)N_0 .
\]
Now it is \(U\) rather than \(P_L\) that has zero
as a root. Since \(N_0(0)=-xt\ne0\), the
coefficient \(\theta\) is determined from
\[
                \theta=\frac{6N_0(0)}{V(0)+6N_0(0)}.
\]
The denominator cannot vanish and \(\theta\ne0,1\).
The whole cubic is therefore fixed by the three
proper clocks \(x,y,t\). Compute the monic Jacobi
hull \(T\) from \(x,y\) as before and require
\(T(t)=0\). The complete left quadratic is now
determined by exact polynomial division:
\[
             P_L=\frac{6XT}{(X-x)(X-y)(X-t)U}.
\]
The quotient must be a monic quadratic with distinct
proper roots, disjoint from all other specified
labels. There is no separate root-selection
ambiguity or free coefficient polynomial in
this inventory. The original fifth is \(G=P_LU\).

The true forward first primitive has a nonzero
square correction: at the left active zero copy,
the reduced cubic coefficient
\(S=c(X-x)P_Lq_0\) is nonzero, the actual cube
read is nonzero, and the primitive read is zero.
Thus \(JG(0)-\alpha\Pi(0)\ne0\), so \(\alpha\ne0\).
The repeated clock identifies that correction
uniquely through \(\alpha\Pi(x)=JG(x)\),
also forcing \(JG(x)\ne0\).
The reduced constant coefficient must vanish at
both roots of \(P_L\); equivalently require
\[
          (X-x)P_L\;\mid\; JG-
                  \frac{JG(x)}{D_6(x)}D_6.
\]
The six disjoint primitive moments and the other
original rooted and chronological constraints
remain to be tested. This generalizes the previous
three-clock parameter elimination to split origin
without assuming zero correction in that case.

### Pure opposite fifth: the origin is necessarily complete right

In the remaining one-row repeated-clock orientation
with \(q=0\), use its fixed inventory
\((\ell,r,\#\text{splits})=(2,3,2)\).
The actual forward first primitive has zero reduced
cubic coefficient, and its constant coefficient
has six distinct roots:
\[
                  R=c(X-x)(X-y)P_LP_S,qquad c\ne0 .
\]
If zero were any of these six labels, the anchoring
of \(JG=R+\alpha\Pi\) would force \(\alpha=0\).
But \(G(0)=0\) means that \(JG\) has at least a
double zero at the origin, contradicting the simple
root of \(R\). Thus
\[
                        0\in P_R .
\]
In particular both literal endpoint labels are
roots of the pure opposite fifth
\(H=b_0P_RP_S\), since \(H(1)=0\).
Neither middle pivot clock can be one; neither
can be zero. The square correction of the forward
primitive is nonzero and its value is fixed by
\(\alpha\Pi(0)=-R(0)\). Differentiating the same
identity at zero gives the additional
coefficient-free restriction
\[
                \frac{R'(0)}{R(0)}
                   =\frac{\Pi'(0)}{\Pi(0)}=-27 .
\]
Equivalently the sum of the reciprocals of the six
distinct roots of \(R\) is exactly 27.
It is important here that the polynomial \(R\)
represents the actual primitive after square
reduction, rather than the true scalar primitive
\(JG\).

If one also belongs to \(P_R\), the opposite square
correction is zero by its complete terminal pair.
The true model \(J^*H\) is then the reduced
constant coefficient \(K\), and at all three
complete right clocks, both \(K\) and its derivative
\(-H\) vanish. The degree bound forces
\[
          K=k_0P_R^2,\qquad
          H=-2k_0P_RP_R',\qquad k_0\ne0.
\]
Consequently the two split labels are precisely
the two distinct critical points of the monic
cubic \(P_R=X(X-1)(X-t)\), where \(t\) is its
remaining proper clock. These are necessary
conditions for the pure-opposite chart, including
an elementary exclusion of every origin placement
other than complete right; the cases with one
split and one complete right are not claimed
closed.

The last complete-right terminal placement is in
fact excluded by a small univariate rank calculation.
Let \(T\) again denote the proper monic Jacobi hull.
Here \(P_\Lambda=X(X-1)T\), hence the six-root
polynomial \(R\) is proportional to \(T/(X-t)\).
Its logarithmic derivative at zero therefore forces
\[
              tT'(0)+(27t+1)T(0)=0.
\]
Also \(Q=(X-t)P_R'\) divides \(T\), since its three
roots are the third complete right clock and the
two split clocks. These are three distinct proper
clock labels.

For each \(f=XD_6,D_6,D_5\), take a column consisting
of the three coefficients of its remainder modulo
\(Q\), followed by \(t f'(0)+(27t+1)f(0)\).
The resulting four-by-three polynomial matrix must
have rank at most two, since the coefficient vector
\((1,-\tau,-\kappa)\) annihilates it.
Its four maximal minors, over the rationals, have
degrees \(9,11,11,11\) and gcd one. The exact replay
in `ai-generated/tools/check-dirk14-pure-opposite-origin.py`
checks these facts. This excludes one complete
right in the pure-opposite case. Only one split
remains in that case, with zero necessarily
complete right.

#### The split terminal is also impossible

For the last pure-opposite placement, put
\(P=X^2-aX+b\), the monic hull of the two proper
complete right clocks. Thus
\[
 P_R=XP,\qquad H=X(X-1)P(X-z),
\]
up to the nonzero normalization of the opposite
fifth, and \(z\) is the proper split label. The
three numbers \(b,1-a+b,a^2-4b\) are nonzero by
the distinctness and properness of those two
complete right clocks.

Write \(F=J^*H\). The reduced constant coefficient
\(K=F-\beta\Pi\) vanishes at all three complete
right labels. Its zero at the origin determines
\(\beta\Pi(0)=F(0)\). Hence
\[
 P\mid F-F(0)D_6/D_6(0).
\]
The two coefficients of this remainder are affine
in \(z\), say \(u_0+zu_1\) and \(v_0+zv_1\).
Their determinant \(D=u_0v_1-v_0u_1\) is zero.

Independently the six-root forward primitive
satisfies \(R\propto (X-1)T/P\). Its logarithmic
derivative at zero gives
\[
                 bT'(0)+(26b+a)T(0)=0.
\]
Use two remainder coefficients modulo \(P\) and this
last linear boundary functional on each of
\(XD_6,D_6,D_5\). Their three-by-three determinant
\(E\) is zero.

After removing only factors of the specified
nonzero guards, both \(D,E\) have degree five
in \(b\). Their exact rational resultant in
\(b\) is, up to a rational constant, a single
irreducible polynomial of degree thirty in \(a\).
Thus any actual \(a\) generates the same
characteristic-zero number field, irrespective
of its embedding.

Here is a small residue calculation in that field.
Modulo 251 its defining polynomial retains its
leading coefficient and has the simple root
\(a=76\). At this residue both degree-five equations
retain their degrees and have monic gcd \(b-140\).
More explicitly, multiply each equation by the
first five powers \(1,b,\ldots,b^4\); their ten
coefficient rows on the nine positive powers of
\(b\) have rank nine modulo 251. Therefore a
positive-power minor is a unit in the localized
number field. The actual common root \(b\) and its
powers are uniquely recovered by these linear
equations in that field, and reduce to 140.
The coefficient \(u_1\) reduces to 170, so
\(z=-u_0/u_1\) is also recovered in the field
and reduces to 111. This argument uses the
irreducibility and the unit minor, not an
inference from arbitrary modular solvability.

The three distinct proper clocks described by
\(P(X-z)\) must all be roots of the same Jacobi
hull. Therefore the three remainder columns of
\(XD_6,D_6,D_5\) modulo \(P(X-z)\) must have zero
determinant. Its value in the above residue is
68, a contradiction in the characteristic-zero
number field. The shared exact replay
`ai-generated/tools/check-dirk14-pure-opposite-origin.py`
checks the resultant, irreducibility, residue,
unit positive-power rank, and final nonzero
determinant.

This completes the exclusion of the entire
pure-opposite case \(q=0\) in the remaining
one-row repeat orientation. The pure-forward
case and the two-nonpure inventories are
separate; this is not an unrestricted stage
lower bound.

#### The remaining pure-forward terminal-left placement

By the anchor and the middle-clock exclusions above,
only three pure-forward endpoint placements remain:
one complete right with either placement of zero,
and one complete left with zero split. The latter
also admits a reconstruction without free scalar
fifth coefficients.

Put \(P_L=(X-1)(X-a)\), \(P_R=(X-t)(X-u)\).
The four clocks \(x,y,t,u\) are distinct and proper.
The reduced opposite primitive \(K\) vanishes at
\(x,y\) and at both complete right labels. Its square
correction cannot vanish: otherwise \(K=J^*H\)
would have double roots at \(t,u\), roots at
\(x,y\), and a further double root at one by
anchoring, exceeding degree six.

Normalize the nonzero square correction to the
monic \(D_6\), so \(J^*H=K+D_6\), and put
\[
                  B_0=(X-x)(X-y)P_R,\qquad K=B_0 Q_2.
\]
The quadratic \(Q_2\) (degree at most two) is
uniquely recovered by three evaluations:
\[
 Q_2(1)=-D_6(1)/B_0(1),\qquad
 Q_2(t)=-D_6'(t)/B_0'(t),\qquad
 Q_2(u)=-D_6'(u)/B_0'(u).
\]
These follow from the scalar anchor at one and
\(H(t)=H(u)=0\), respectively. The fourth
necessary condition is \(K'(1)=-D_6'(1)\).
All displayed denominators are nonzero by distinctness.
The true opposite fifth is recovered as
\(H=-K'-D_6'\), divisible by \(P_R\); write \(h=H/P_R\).

The cubic relation in the first-primitive
reconstruction is
\[
          (X-x)Q_2=(\mu/\lambda)h+(\nu/(c\lambda))g.
\]
As zero is split, \(g(0)=0\). The opposite right
zero read at its active zero copy, its nonzero
cubic coefficient, and the nonzero actual cube
read show \(h(0)\ne0\). Consequently the coefficient
of \(h\) is determined by evaluation:
\[
                 \mu/\lambda=-xQ_2(0)/h(0).
\]
In particular \(Q_2(0)\ne0\). The split cubic
\(g\), up to its nonzero scale, is now
\((X-x)Q_2-(\mu/\lambda)h\); it must have degree
exactly three. Take its monic normalization
\(P_S\). Compute the proper monic Jacobi hull
\(T\) from \(x,y\) and require that \(t,u\) be its
roots. Then the remaining complete left label
is determined by exact polynomial division:
\[
             X-a=\frac{XT}{(X-x)(X-y)P_RP_S}.
\]
The right side must be monic linear, with a
proper root distinct from all the other labels.
This exhausts all clock and polynomial model
parameters in this placement except the four
proper clocks \(x,y,t,u\) (two of them already
determine the Jacobi hull).

With \(G=P_LP_S\) up to normalization, the
forward correction is recovered at \(x\), and
the reduced first primitive must vanish at the
other two complete left labels. Thus require
\[
 (X-x)P_L\mid JG-\frac{JG(x)}{D_6(x)}D_6.
\]
The six disjoint primitive moments, the actual
cube product conditions, and the remaining
chronology must still be imposed. This is a
reconstruction and a necessary test, not yet
an exclusion of the third placement.

### A certified limitation of the scalar middle-gap moment bank

The scalar disjoint-primitive bank by itself cannot
exclude the remaining one-row repeat orientation,
even over the reals with two distinct proper middle
clocks, nonzero two-clock pools, and real-rooted
scalar fifth models. The following is an exact
existence certificate for the **scalar** constraints;
it is not a tableau and does not impose the Jacobi
clock hull or any of the actual cubic-pair laws.

Set
\[
 \begin{aligned}
 F&=X^2(1+a_3X+a_4X^2+a_5X^3+a_6X^4),\\
 G&=F',\\
 H&=(1-X)(h_0+h_1X+h_2X^2+h_3X^3+X^4),
 \end{aligned}
\]
fixing \(a_5=-962181/50000\) and
\(h_1=-2811/50000\). There are six remaining
coefficients and six equations:
\[
 \int HF=\int HXF=\int HJF
 =\int HX^2F=\int HXJF=\int HJ^2F=0 .
\]
These are bilinear equations in the two coefficient
vectors. A numerical search locates a rational center
for the six unknowns, approximately
\[
 (-7.218187,\ 18.160295,\ 7.330953,\
  0.000416079,\ 0.516512,\ -1.348771).
\]
The center is not treated as an exact solution.

Here is the exact verification. Let \(f:\mathbb
R^6\to\mathbb R^6\) be the six moment polynomials,
let \(z_0\) be the full rational center given in the
checker, let \(A=f'(z_0)^{-1}\), and consider the
closed infinity-norm box of radius \(r=10^{-18}\).
Every derivative of \(f'\) is a constant rational
matrix \(H_k\). The checker computes
\[
 L=r\max_i\sum_{j,k}|(AH_k)_{ij}|<1/1000,\qquad
 \|Af(z_0)\|_\infty+rL<r .
\]
Thus \(z\mapsto z-Af(z)\) is a strict contraction
mapping the box into itself. Its real fixed point
is an exact root of all six polynomial equations.
This uses only rational matrix inversion and bounds,
and the elementary complete-space contraction theorem.

Define \(m_j=\int X^jHG\) for \(0\le j\le3\).
Exact interval bounds throughout the same box give
\[
 \delta=m_0m_2-m_1^2<0,\quad
 s=\frac{m_0m_3-m_1m_2}{\delta},\quad
 p=\frac{m_1m_3-m_2^2}{\delta},
\]
with \(s\) approximately \(1.275312225595105\),
\(p\) approximately \(0.280654481634453\), and
\(s^2-4p>1/2\). Also \(s<2\), \(s,p>0\),
and \(1-s+p>0\). Hence the two distinct roots
\(x,y\) of \(Z^2-sZ+p\) both belong to \((0,1)\).
The two shifted-fifth equations with
\(D=(X-x)(X-y)\) hold identically by the
two moment recurrences. The two-pool weights
are nonzero because \(\delta\ne0\).

Moreover the checker isolates four distinct non-anchor
roots of each of \(G,H\) in \((0,1)\) by rational
sign brackets. Since the remaining factors are
\(X\) and \(1-X\), respectively, both scalar models
are real-rooted with simple roots in the closed
unit interval. This is stronger than merely
finding a numerical approximate five-power solution.

The exact replay is
ai-generated/tools/check-dirk14-repeat-scalar-countermodel.py.
It verifies contraction, moment inequalities and
root brackets using exact rational arithmetic.
The resulting obstruction to a scalar-only strategy
is precise: no contradiction can follow merely
from those eight equations, two proper middle
clocks with nonzero contact products, and
real-rootedness of both scalar quintics. The
actual pair support, primitive corrections,
Jacobi hull, or other paid conditions must enter
a proof that excludes the full repeat carrier.

Even the requirement that the two middle clocks lie
in a possible proper Jacobi clock hull is insufficient
if separated from the actual fifth factor allocation.
For the certified root, the smaller and larger clock
lie respectively in \((0.2827605836,0.2827605839)\)
and \((0.9925516418,0.9925516420)\).
The same checker evaluates \(D_5/D_6\) on these
rational intervals, recovering the Jacobi parameters
\(\tau,\kappa\) by the two-clock formula with
\(\kappa>0\). It then verifies sign changes of
\(T=(X-\tau)D_6-\kappa D_5\) on seven disjoint
rational intervals:
\[
 \begin{gathered}
 (-20,-17)/1000,\quad(107,109)/1000,\quad
 (282,284)/1000,\quad(493,496)/1000,\\
 (704,707)/1000,\quad(879,882)/1000,\quad
 (992,994)/1000.
 \end{gathered}
\]
Thus all seven proper clock roots are distinct and
real, and neither zero nor one is a root. They avoid
the roots of \(D_6\), since \(\kappa\ne0\) and the
two Jacobi polynomials have constant gcd.
This shows that mere existence of a real hull
containing the middle clocks does not mend the
scalar-only obstruction. No allocation of the
other clock roots to complete/split fifth factors
or actual cubic reads is asserted.

### Finite reconstruction of the mixed cubic factors from scalar clock data

The additional factor-allocation information missing
from the scalar countermodel can be used before
any primitive elimination. Suppose the two-nonpure
case has specified scalar fifths \(G,H\), a Jacobi
clock hull and a complete/split inventory. In
particular \(G=P_Lg\), \(H=P_Rh\).
Write \(\Pi=\eta D_6\) with \(D_6\) monic
and \(\eta\ne0\).

At every split label \(z\), the reduced constant
coefficient of the actual product of the fifths
is zero. Consequently
\[
             g(z)h(z)=\eta D_6(z)p_0(z)q_0(z).
\]
All \(D_6(z)\) are nonzero. Let \(B_1\) be the
unique interpolant of \(gh/D_6\) on the split
clock labels, with degree less than their number
\(k=7-\ell-r\). The degree bounds give
\[
             B_1=\eta p_0q_0,\qquad
             \deg B_1\le k-3.
\]
Equivalently the following two scalar conditions
must hold:
\[
 \sum_{P_S(z)=0}\frac{g(z)h(z)}{D_6(z)P_S'(z)}
 =
 \sum_{P_S(z)=0}\frac{zg(z)h(z)}{D_6(z)P_S'(z)}
 =0 .
\]
Indeed the Lagrange cofactor functionals on the
degree-\(<k\) interpolation space remove its
top two coefficients. Thus these are two
independent necessary equations on the specified
scalar and clock data, without any cubic
coefficients. The vanishing interpolant is
precisely the pure-product case; in the
two-nonpure case \(B_1\ne0\).

Factor the nonzero interpolant as
\(B_1=b_1P_0Q_0\), with \(P_0,Q_0\) monic,
of degrees at most \(2-\ell,2-r\) respectively.
There are only finitely many factor allocations
over the reals, including multiplicities.
They account for every possible pair of cubic
coefficients:
\[
            p_0=\rho P_0,\qquad q_0=\sigma Q_0,
            \qquad \eta=b_1/(\rho\sigma),
            \qquad \rho\sigma\ne0.
\]
Any split endpoint factor requirements from the
previous argument can now be enforced directly on
these monic factors.

For each such factor allocation, write
\(L=\lambda/(\rho\sigma)\), \(\xi=1/\rho\),
\(\zeta=1/\sigma\). The polynomial pair law becomes
\[
  P_0Q_0\Sigma=L P_S-\xi g Q_0-\zeta h P_0 .
\]
Divisibility by \(P_0Q_0\) and the degree-three
bound on the quotient are linear constraints on
the three scalar parameters \(L,\xi,\zeta\).
No independent polynomial \(\Sigma\) is needed.

The decoupled primitive formulas now give even
smaller coefficient-space tests independently of
these three parameters. The first says that
\(P_0JG\) must lie in the span of
\[
 \left\{
 P_0D_6,\quad
 (X-x)D_LQ_0G,\quad
 (X-x)D_LP_LP_S
 \right\}.
\]
The second says that \(Q_0J^*H\) lies in the span of
\[
 \left\{
 Q_0D_6,\quad (X-y)Q_0H,\quad
 D_RP_RP_S,\quad D_RP_0H
 \right\}.
\]
These follow by substitution and cancellation of the
nonzero constant scales \(\rho,\sigma\), never by
division by a polynomial vanishing at a clock.
In particular the required nonzero coefficient
of the hull term must be kept when testing
membership in these spans. If the displayed
columns are independent, the scalar coefficients
are uniquely recovered by linear algebra.
The recovered coefficients must still agree
with the shared scales and with the actual
clock chronology. This is a finite-factor,
linear-coefficient reduction of the two-nonpure
case, not a sufficient test for a tableau.

This reconstruction separates precisely the
constraints that the scalar countermodel did
not have: assignment of the actual complete/split
clock labels and the weighted product on each
pair. It does not rely on a global ansatz for
either actual primitive.


### Root-count restrictions in the largest two-nonpure inventory

In the inventory \(\ell=r=2\) with zero complete on
the left and one complete on the right, normalize
\(p_0=q_0=1\). Here \(\alpha=\beta=0\), since
the actual first primitives vanish at the corresponding
complete endpoint pairs and \(\Pi\) is nonzero there.
The decoupled primitive equations then imply
\[
 F=JG=f_0(X-x)P_L^2(X-b),\qquad
 K=J^*H=k_0(X-y)P_R^2(X-d),
\]
where \(f_0,k_0\ne0\) if both models have degree
six. In fact the equations first give divisibility
by \((X-x)P_L\) and \((X-y)P_R\); each root of
\(P_L\) is a root of \(F'=G\), and each root of
\(P_R\) a root of \(K'=-H\). Thus there are double
roots on the complete pairs, independently of the
split reads. The same argument admits lower degree
with the final linear factors absent.

There are at most four sign changes in \(FK\),
all coming from the residual factors
\(X-x,X-y,X-b,X-d\) (omit absent factors).
If either residual linear factor coalesces with
its own middle clock, e.g. \(b=x\), the corresponding
primitive has at most three distinct roots and
the product has at most two sign changes.
The shared primitive root-count test excludes
either such repeated middle root.
The second-pole test improves this further. In
this inventory neither endpoint is a middle
clock, since the endpoints belong to the
complete hulls. Thus \(D(0)D(1)\ne0\).
If \(F\) has at most three distinct roots, its
only repeated roots outside \(D\) are the two
complete left roots: the residual root may
coalesce with a complete root or with the
middle clock, but it cannot introduce another
repeated root of degree at most six. Likewise
for \(K\) and the two complete right roots.

The stronger one-sided version applies using
the two complete roots of the deficient primitive.
It forces six sign changes of the product,
contradicting the upper bound of four. Consequently
**both primitives have four distinct roots and
degree six**:
\[
 b\notin\{0,a,x\},\qquad
 d\notin\{1,t,y\},
 \qquad P_L=X(X-a),\quad P_R=(X-1)(X-t).
\]
This excludes every degree loss or root coalescence
within either primitive in this endpoint inventory,
not just simultaneous coalescences. There is no
assumption here that the residual roots are
distinct from the other primitive's roots.

These are elementary necessary restrictions
on this inventory, not an exclusion of the
entire inventory or a new stage lower bound.

#### A shared simple primitive root forces interior placement

Continue the same largest two-nonpure inventory, where
both primitives now have four distinct roots. Suppose that
one of the two simple roots of the forward primitive is
also a simple root of the opposite primitive. Denote that
common root by \(s\), and the two remaining simple roots
by \(u,v\), respectively. After normalization,
\[
 F=X^2(X-a)^2(X-s)(X-u),\qquad
 K=(X-1)^2(X-t)^2(X-s)(X-v).
\]
If \(u=v\), their product is a nonzero square, contradicting
\(\int FK=0\). Otherwise all of the following are necessary:
\[
  s,u,v\in(0,1),\qquad a>0,\quad t<1,\qquad
  a<1\ \text{or}\ t>0.
\]
These statements are nontrivial restrictions on the actual
numerical clock placements when the corresponding simple
roots are middle clocks. No range restriction on arbitrary
RK abscissae has been assumed.

Indeed, set \(Q=(X-u)(X-v)\). The product is \(FK=WQ\)
with \(W=X^2(X-a)^2(X-1)^2(X-t)^2(X-s)^2\) nonnegative
and positive almost everywhere on the integration interval.
The two ordinary product moments make \(Q\) the monic
quadratic orthogonal to \(1,X\) for this weight. Hence
\(u,v\) are distinct and strictly interior.

For any root \(r\) of either primitive, write
\(I_r=\int FK/(X-r)\), as before. At an exterior root
\(r\le0\) or \(r\ge1\), the two ordinary moments give
\[
 Q(r)I_r=\int\frac{WQ^2}{X-r}.
\]
Here \(Q(r)>0\), and the integrand has a fixed sign; hence
\(I_r>0\) on the left and \(I_r<0\) on the right.

The three first-pole identities for each primitive, which
now has exactly four distinct roots, give a one-dimensional
Vandermonde kernel. If \(R\) is the monic polynomial of its
four distinct roots and \(e_r\) their multiplicities, then
\[
                 e_r I_r=\frac{\lambda}{R'(r)} .
\]
The scalar is nonzero because the forward root zero has
\(I_0>0\) and the opposite root one has \(I_1<0\).
Consequently the signs of the four \(I_r\)'s strictly
alternate in increasing root order in each primitive.
There cannot be two roots of a primitive on the same
exterior side, since those exterior roots would form a
consecutive block having the same sign. As zero is already
a forward root and one an opposite root, the common root
\(s\) must be interior, \(a>0\), and \(t<1\).

Finally, if \(a\ge1\) and \(t\le0\), the forward roots
are ordered as zero, the two interior roots \(s,u\), then
\(a\); the opposite roots as \(t\), the two interior
roots \(s,v\), then one. In both lists the signs are
\(+,-,+,-\), because the endpoint signs fix the
alternating orientation. The common root has the same
\(I_s\) in both lists and therefore must occupy the same
position. This gives the same sign for \(I_u\) and \(I_v\).
But
\[
 I_u=\int W(X-v),\qquad I_v=\int W(X-u)
\]
have opposite signs: the mean of \(X\) for the positive
weight \(W\) lies strictly between the two roots of its
monic orthogonal quadratic. For completeness this also
follows from \(\int WQ=0\), which puts the variance of
\(X\) equal to minus \(Q\) evaluated at that mean.
This contradiction proves the last placement restriction.

This argument uses only the actual disjoint-primitive
moments after the preceding within-primitive root-count
exclusion. A shared simple root is not excluded in general;
in particular the fully interior-clock allocations still
require further cubic and chronological constraints.

#### Unique reconstruction of both residual roots by linear algebra

In this same largest two-nonpure inventory, the two middle
clocks \(x,y\) and complete companion clocks \(a,t\) determine
**at most one** pair of residual roots \((b,d)\) satisfying
the scalar disjoint-primitive and shifted-fifth conditions.
There is no shared-root assumption. In particular, they
are rational functions of the four specified clocks,
without an algebraic extension or a separate root search.

Normalize as before and write
\[
 \begin{aligned}
 L&=X^2(X-a)^2(X-x),& M&=(X-1)^2(X-t)^2(X-y),\\
 F&=L(X-b),& K&=M(X-d),\\
 S&=b+d,& P&=bd,\qquad Q=X^2-SX+P .
 \end{aligned}
\]
Here \(S,P\) are only scalar unknowns in this calculation,
not actual cubic coefficients. Put \(m_j=\int X^jLM\).
The two product moments require
\[
             m_2-Sm_1+Pm_0=m_3-Sm_2+Pm_1=0 .
\]

**The two-moment determinant is nonzero.** If
\(m_0m_2-m_1^2=0\), first note that \(m_0\ne0\):
otherwise \(m_1=0\) and the first product moment gives
\(m_2=0\), contradicting
\[
 \int LM D
 =\int X^2(X-a)^2(X-1)^2(X-t)^2 D^2>0,
 \qquad D=(X-x)(X-y).
\]
Thus \(m_1/m_0=r\) gives \(m_2/m_0=r^2\), and the
first product moment says \(Q(r)=0\). If \(d=r\), then
\[
 I_b=\int\frac{FK}{X-b}=\int LM(X-r)=0 ;
\]
if \(b=r\), the reflected identity gives \(I_d=0\).

In the first case the forward four-root first-pole
Vandermonde formula \(e_zI_z=\lambda/R'(z)\), derived
above, forces every forward \(I_z=0\) because the one
at \(b\) is zero and all four roots are distinct. The
second-pole argument now applies verbatim: its only use
of the earlier at-most-three-root hypothesis was to
force these first-pole integrals to vanish. There are
exactly two repeated roots zero and \(a\), both off
\(D\). Hence both double-pole integrals vanish. The six
moments for \(FK/[X^2(X-a)^2]\) force at least six sign
changes, whereas \(FK\) has at most four. In the case
\(b=r\), apply exactly the same argument to the opposite
primitive, with repeated roots one and \(t\).
This proves that \(\delta=m_0m_2-m_1^2\ne0\).

**Unique reconstruction.** Cramer's rule and the genuine
first-derivative moments give
\[
 S=\frac{m_0m_3-m_1m_2}{\delta},\qquad
 P=\frac{m_1m_3-m_2^2}{\delta},
 \qquad
 d=\frac{\int X^j L'MQ+m_{j+1}}{m_j},\quad b=S-d,
\]
where \(j\) is either zero or one with \(m_j\ne0\).
One exists by the determinant just proved. The last
formula follows from \(F'K=L'MQ+LM(X-d)\). In
particular the actual pair is recovered without factoring
the polynomial \(Q\).

For an exact four-clock check, require \(d(S-d)=P\)
and all three moments of \(F'K\) against \(1,X,X^2\).
The reflected first-derivative moments follow by
integration by parts. Use the affine product
\[
 F'K'=L'M'Q+L'M(X-S+d)+LM'(X-d)+LM
\]
for its two moments against \(D,XD\).
The two product moments already hold by construction.
This recovers the previous seven-row linear system,
but its coefficient rank is now necessarily three on
every actual solution. The case of a singular two-moment
matrix is excluded, not divided away.

Check the root distinctness requirements, the Jacobi
hull from the middle clock pair and exact division by
\((X-a)(X-t)D\) to recover the split cubic \(P_S\).
The reconstructed primitives must additionally satisfy
the two decoupled span tests, now using only the cubics
\[
 \begin{aligned}
 P_S &\in \operatorname{span}
 \{F'/P_L,\ P_L(X-b)\},\\
 P_S &\in \operatorname{span}
 \{-K'/P_R,\ P_R(X-d)\}.
 \end{aligned}
\]
These follow directly by division of the decoupled
first-primitive formulas by \((X-x)P_L\) or
\((X-y)P_R\), respectively; shared scales, nonzero
coefficient guards and chronology still apply. This
reduction is necessary, not sufficient; it does not
exclude the entire four-clock search or change the
unrestricted DIRK14 floor.

The middle pair \(x,y\) already determines the monic
degree-seven proper Jacobi hull uniquely. Its other five
roots offer at most twenty ordered choices of distinct
complete companions \((a,t)\), and the remaining three
labels determine the split cubic. For each such assignment
the displayed rational formulas recover \((b,d)\) uniquely.
Thus there are only two continuous clock parameters,
with a finite allocation test. No independent free
primitive coefficients remain in this inventory.

#### Actual product support excludes residual roots on split and middle clocks

The previous reconstruction uses scalar moments, but
the actual zero-overlap laws sharpen the allowed root
placements without additional integration. Keep
\(p_0=q_0=1, D_L=1,D_R=X-y,\alpha=\beta=0\).
The cubic coefficients of the actual primitives are
\[
 S=c(X-x)P_L,\qquad
 T=\left(\frac{\mu}{\lambda}-\frac{\nu}{c\lambda}\right)
                      (X-y)P_R .
\]
Here \(S,T\) are the actual coefficients from the
simultaneous primitive reconstruction, not the sum
of the two residual roots in the preceding calculation.
The constant multiplying \((X-y)P_R\) is nonzero:
if it vanished, the decoupled opposite formula would
give \(K\) as a nonzero multiple of \((X-y)P_RP_S\).
That has only simple roots on \(P_R\), whereas \(K\)
has double roots there.

At any actual split clock, and at the middle clock
\(y\), \(q=P_R\ne0\), so the opposite fifth cannot vanish
on both distinct active cube reads. If \(b\) were any of
these labels, the constant coefficient \(R=JG\) would
vanish there while \(S\ne0\). The actual forward primitive
would be nonzero on both nonzero active cube reads.
This contradicts the pointwise zero overlap of the
forward primitive with the opposite fifth.

Likewise, at any split label, the forward fifth does not
vanish on both active reads because \(p=P_L\ne0\).
If \(d\) were a split clock, the constant coefficient
\(K=J^*H\) would vanish there, while \(T\ne0\). The
opposite primitive would be nonzero on both active reads,
contradicting its pointwise zero overlap with the forward
fifth away from \(x\). At \(x\) itself use instead the
already paid pooled condition \((GK-\Pi pT)(x)=0\).
The factors \(\Pi,p,T\) are nonzero there, so \(K(x)\ne0\),
excluding \(d=x\).

Consequently \(b\) cannot equal \(y\) or a split label,
and \(d\) cannot equal \(x\) or a split label. Together
with the previous within-primitive distinctness result,
the only possible common simple root is \(b=d\),
and it cannot be any actual numerical clock. If it
occurs, the preceding sign argument places it strictly
inside \((0,1)\). This does not exclude that remaining
shared root or the general all-distinct allocation.

#### Remove the scalar integrations from the two-clock test

In the same inventory, the actual cubic-span tests
permit a second, still simpler rational reconstruction.
It also reduces the scalar primitive moment bank to
five evaluations on the Jacobi hull. Use the monic
primitive normalization and write
\[
 U=P_L(X-b),\qquad V=P_R(X-d),\qquad B_0=UV.
\]
The span tests and leading coefficients give
\[
 \frac{F'}{P_L}=uU+(6-u)P_S,\qquad
 \frac{K'}{P_R}=vV+(6-v)P_S .
\]
Here \(u,v,6-u,6-v\) are nonzero by the two actual
decoupled formulas and disjoint complete/split hulls.
The sign of the second scalar has been absorbed by
writing \(K'\) rather than \(-K'\).

**Recover the residual roots without moments.** The
forward cubic identity at zero and \(a\) reads
\[
 (6-u)P_S(0)=-2axb,qquad
 (6-u)P_S(a)=2a(a-x)(a-b).
\]
Consequently
\[
 b=\frac{a(a-x)P_S(0)}
          {(a-x)P_S(0)-xP_S(a)},\qquad
 u=6+\frac{2axb}{P_S(0)}.
\]
The denominator is nonzero on every actual solution
because the numerator is nonzero: \(a,x,0\) are
distinct and the split cubic avoids zero. The
opposite formulas follow by the reflection
\(X\mapsto1-X\): use \(1-t,1-y,-P_S(1-X)\) in
place of \(a,x,P_S\), and recover \(1-d,v\) in
place of \(b,u\).
The two remaining coefficients of each cubic equality
must still agree; the two evaluations are not themselves
sufficient. These formulas are an alternative to the
moment reconstruction, with smaller polynomial degrees.

**Scalar moment equivalence under the cubic equalities.**
There must be a common nonzero scalar \(\theta\) such that
\[
 \begin{aligned}
 B_0(z)&=\theta D_6(z)\quad(P_S(z)=0),\\
 B_0(x)&=u\theta D_6(x),\\
 B_0(y)&=v\theta D_6(y).
 \end{aligned}
\]
In fact, under the displayed cubic equalities, these
five evaluations are equivalent to the two product
moments, three first derivative moments in each
orientation, and the two shifted-fifth moments of
\(F'K'\). No continuous integration or large moment
matrix is needed to replay them.

To see this, use the actual quadrature through degree
thirteen. Its active-pair weights are a common
nonzero scalar \(\xi\) divided by
\(D_6(z)P_\Lambda'(z)\), with
\(P_\Lambda=P_LP_R D P_S\). All literal endpoint
contributions vanish in these moments, since
\(F(0)=F'(0)=K(1)=K'(1)=0\).
The product \(FK=P_LP_R D B_0\) vanishes off the
three split clocks. At a split clock \(z\) its weighted
value is
\[
                 \frac{\xi B_0(z)}{D_6(z)P_S'(z)}.
\]
The two product moments thus give exactly the
one-dimensional Lagrange cofactor kernel on the
three split labels, i.e. the asserted common ratio
\(\theta\). It is nonzero by the preceding actual
support restrictions on \(b,d\).

The product \(F'K\) vanishes at every actual clock
except the split labels and possibly \(x\).
At split labels the forward cubic equality gives
\(F'K=uFK/(X-x)\). The three first derivative moments
are therefore precisely the cofactor condition on
the four labels given by the split hull and \(x\), with
common numerator \(u\xi\theta\). At \(x\) its actual
weighted value is
\[
               \frac{\xi B_0(x)}{D_6(x)P_S(x)}
\]
by direct differentiation of the simple factor of
\(F\). Equating to the four-label cofactor gives the
required evaluation at \(x\). The reflected calculation
for \(FK'\) gives the evaluation at \(y\) with \(v\).
Finally \(DF'K'\) vanishes off the split labels, and
there it is \(uvFK\), by the two cubic equalities.
Both shifted-fifth moments are thus automatic from
the product moments. All degrees in this replay are
at most thirteen. No restriction on arbitrary clock
signs or their membership in the integration interval
has been used.

For an algebraic search it suffices to impose the two
cubic equalities, find the constant remainder of
\(B_0/D_6\) modulo \(P_S\) (using the coprime inverse),
and test the two extra evaluations at \(x,y\).
This replaces the scalar moment equations rather than
adding redundant constraints to them. The actual cubic
pair discrimination, nonzero guard and chronology
remain necessary separately. This is a reduction of
the indicated two-clock inventory, not yet its
exclusion.

**Exact prime-field diagnostic.** The two-clock system can
be enumerated cheaply on completely split Jacobi hulls
over a prime field, without solving the moment equations.
For each nonzero \(\kappa\), group the admissible field
elements \(z\) by \(\tau=z-\kappa D_5(z)/D_6(z)\).
A group of seven distinct elements avoiding zero and one
is precisely a fully split admissible proper hull. Test
every ordered allocation of four of those roots to
\((x,y,a,t)\), reconstruct both residuals from the
boundary evaluations and test the cubic identities at
the three remaining split roots. Then apply the five
cofactor evaluations. The cubic equality check is exact:
both sides have leading coefficient six, so agreement
at three distinct roots determines the remaining
coefficients.

The replay in
`tools/check-dirk14-two-clock-cofactor-mod.py` gives

| Prime | Hulls | Allocations | Forward cubic and guards | Both cubics and guards | Split cofactor | Middle cofactor |
|---:|---:|---:|---:|---:|---:|---:|
| 101 | 6 | 5,040 | 54 | 0 | 0 | 0 |
| 251 | 12 | 10,080 | 51 | 2 | 0 | 0 |
| 509 | 60 | 50,400 | 110 | 0 | 0 | 0 |
| 1009 | 211 | 177,240 | 177 | 0 | 0 | 0 |
| 2039 | 898 | 754,320 | 342 | 1 | 0 | 0 |

This is an exact **prime-field point census** of 997,080
ordered allocations. It does not exclude points in
extensions of these prime fields, reductions in which
a required denominator or distinctness guard vanishes,
or arbitrary real clocks. In particular it is not a
characteristic-zero ideal certificate. Its purpose is
to test the algebraic filters and identify the small
cubic system, not to claim closure from modular
nonexistence alone.

#### A single real ratio controls all active cubic pairs

For any surviving clock/polynomial allocation in this
inventory, there is also a direct finite one-variable
test for reality and separation of the actual cubic
pairs. Use the monic primitives \(F_0,K_0\) just
reconstructed and their cubic quotients
\[
 g_0=F_0'/P_L,qquad h_0=-K_0'/P_R,qquad
 E=-uv\theta .
\]
In particular \(g_0h_0-E D_6\) is divisible by \(P_S\)
and \(E\ne0\). In the actual reduced fifths, write
\(g=f g_0,h=k h_0\) with \(f,k\ne0\) and
\(p_0=q_0=1\). Recall that \(\lambda\ne0\) is the
coefficient in \(g+h+\Sigma=\lambda P_S\).
The two decoupled primitive identities and the two
cubic equalities give
\[
 c=1/u,\qquad \frac{f}{\lambda}=\frac{1}{6-u},
 \qquad
 \frac{\nu}{ck}=-\frac{6-v}{v},\qquad
 \frac{\mu}{\lambda}=-\frac{1+(6-v)k/\lambda}{v}.
\]
For example the forward equation becomes
\(U=c(g_0-(\lambda/f)P_S)\);
the opposite becomes
\(V=-(\mu/\lambda-\nu/(c\lambda))K_0'/P_R
+(\nu/(ck))P_S\).
The independent cubics in each expression identify the
coefficients. Their independence follows from the
disjoint complete and split hulls.

Put \(\alpha_0=1/(6-u)\), \(r=k/\lambda\).
The actual pair sum and product, scaled by the common
nonzero \(\lambda\), are then forced:
\[
 \frac{\Sigma}{\lambda}=P_S-\alpha_0g_0-rh_0,
 \qquad
 \frac{\Pi}{\lambda^2}=\alpha_0 r E D_6 .
\]
Indeed the product condition at a split clock gives
\(\eta=fkE\), using the nonzero constant interpolation
of \(g_0h_0/D_6\). Thus no independent quadratic
coefficient polynomial or additional real scales are
needed for the pair-discrimination test. For every
one of the nine actual clock labels \(z\), require
\[
 (P_S(z)-\alpha_0g_0(z)-rh_0(z))^2
                  -4\alpha_0 r E D_6(z)>0,
 \qquad r\ne0,\quad 1+(6-v)r\ne0 .
\]
These are nine strict quadratic inequalities in one
real variable, with two excluded values. They have
an exact interval test: sort their real zeros and the
two excluded values, then test one point in each
open component. Constant or linear polynomials require
no artificial root at infinity. At the split labels
the quadratic is simply
\((\alpha_0g_0(z)-rh_0(z))^2\).

Necessity follows from the two active nonzero unequal
real cube values at every clock and the already
paid condition \(\mu\ne0\). Conversely, at the level
of these individual quadratic pairs alone, every
surviving ratio yields two distinct nonzero real
roots at every clock (their product is nonzero).
Given the already specified nonzero active-pair
weight sums, the two individual weights are uniquely
determined and nonzero by their zero first cube
moment. At split clocks the roots are exactly
\(-\alpha_0g_0(z),-rh_0(z)\) in the scaled coordinate.
This supplies real candidates for the local pair
algebra, not a sufficient tableau construction:
assignment of the two values to physical rows,
causality, the actual RK cubic generated by \(A\),
and the remaining rooted constraints must still
hold. The two-clock cofactor search is unchanged.

**Real order-type screen (strictly distinct case).** For
a possible later real interval certificate, the relative
ordering of the eleven labels can be screened by signs,
before using any numerical values. On each strictly
distinct ordering, the forward cubic equality requires
the signs of
\[
 \frac{2(-a)(-x)(-b)}{P_S(0)},\qquad
 \frac{2a(a-x)(a-b)}{P_S(a)},\qquad
 \frac{P_L(b)(b-x)}{P_S(b)}
\]
to agree (all equal the sign of \(6-u\)). At \(x\),
\((1-u)U(x)=(6-u)P_S(x)\) additionally fixes the
sign of \(1-u\). Use the corresponding opposite
three evaluations at \(1,t,d\) and the evaluation at
\(y\). The cofactor equations fix the signs of \(u,v\)
once the signs of \(D_6\) at the proper labels are
specified.

The modified Jacobi quadrature Gram calculation above
says that the signs of \(D_6\) at the seven sorted
proper labels alternate, up to a common orientation,
with exactly one flipped sign permitted when
\(\kappa<0\) (none when \(\kappa>0\)).
Check positive \(D_6\) outside \((0,1)\), at most
six sign changes inside, and the active-pair weight
sign count already proved for the common cofactor
scale. These are necessary conditions, not a
realizability assertion for each allowed pattern.

There must also be at least two interior sign
changes of \(FK\) by the two ordinary moments.
If there are exactly two, factor their monic
quadratic out of \(FK\); the resulting polynomial
has constant sign on the integration interval.
The exterior first-pole sign argument above applies
with this sign-definite weight, regardless of
whether the two odd roots outside the interval
are shared or unshared. In particular two roots
of one primitive cannot be on the same exterior
side because the four first-pole signs alternate.

The short exact sign-only replay
`tools/check-dirk14-two-clock-sign-orders.cpp`
enumerates all \(11!/(2\cdot3!)=3,326,400\)
strict orders, using the ordering of zero and one
and sorting the three unlabeled split labels.
The local cubic signs leave 72,288 orders. The
cofactor/weight and interior-sign filters leave
1,960 orders, including 1,286 with all seven
proper clocks interior, and 918 with all eleven
labels between or at the literal endpoints.
This is a reduction of an order-type search, not
an interval exclusion; tied residual roots and
residual roots coinciding with opposite complete
labels need separate treatment.

**Exact polynomial system for a characteristic-zero
elimination.** Instead of expanding the rational boundary
formulas and clearing their denominators, introduce only
\(c_0=(6-u)^{-1}\) and \(w_0=(6-v)^{-1}\).
Then the monic split cubic is
\[
 P_S=U+c_0(F_0'/P_L-6U)
     =V+w_0(K_0'/P_R-6V).
\]
The coefficient equality gives three equations.
The monic septic \(P_S(X-a)(X-t)(X-x)(X-y)\)
must be in the Jacobi pencil. Its two highest
non-leading coefficients recover \(\tau,\kappa\)
linearly, leaving five further coefficient equations.
The remainder of \(UV-\theta D_6\) modulo the monic
\(P_S\) gives three more equations. The last two are
\(c_0 UV(x)=(6c_0-1)\theta D_6(x)\) and
\(w_0 UV(y)=(6w_0-1)\theta D_6(y)\).
Thus this is a 13-polynomial necessary system in nine
variables, of total degrees
\(2,3,4,4,5,6,7,8,9,10,11,8,8\)
in that order. No polynomial denominator is discarded:
all monic remainders are exact, and the saturation
guard contains only factors already proved nonzero.

`tools/generate-dirk14-two-clock-ideal.py 0` emits
the exact rational system and saturation commands for
Singular; a prime argument is for modular discovery
only. The generator is provided for elimination work.
No unit-ideal or characteristic-zero exclusion
certificate is asserted at this stage.

#### Exact exclusion of the reflected complete/middle allocation

For the largest two-nonpure complete-endpoint inventory,
suppose the proper Jacobi hull is reflection invariant,
the complete companions are reflected and the two middle
clocks are reflected: \(t=1-a,\ y=1-x\) in the original
coordinate. This case is impossible.

Use the centered coordinate \(Z=2X-1\) and rename the
forward complete and middle clocks \(a,x\). The opposite
ones are \(-a,-x\), and the split hull is a monic odd
cubic. The unique boundary reconstruction of the residuals
and derivative coefficients respects reflection, so the
opposite residual root is \(-b\) and the two derivative
coefficients agree. All identities have the same form
after this affine coordinate change, with endpoints
\(-1,1\) and monic orthogonal polynomials \(D_j\) for
\((1-Z^2)dZ\).

Put \(P_L=(Z+1)(Z-a)\), \(U=P_L(Z-b)\),
\(V=-U(-Z)\), and
\[
 g=\frac{(P_L^2(Z-x)(Z-b))'}{P_L},\qquad
 P_S=U+c_0(g-6U).
\]
The coefficients of \(Z^2,1\) in this monic cubic
vanish. Write \(P=Z^3+[Z]P_S\,Z\). The actual septic
must be \(P(Z^2-a^2)(Z^2-x^2)=ZD_6-\kappa D_5\);
the coefficient of \(Z^5\) determines \(\kappa\),
and the coefficients of \(Z^3,Z\) give two equations.
Since the midpoint is split, \(\theta=U(0)V(0)/D_6(0)\),
and the remainder of \(UV-\theta D_6\) modulo \(P\)
gives one further equation. The middle cofactor
condition gives
\[
 c_0 U(x)V(x)-(6c_0-1)\theta D_6(x)=0.
\]
These six polynomials in \(a,x,b,c_0\), of total degrees
2, 4, 5, 7, 10 and 11, generate the unit ideal over
\(\mathbb Q\) by exact Gröbner reduction in Singular 4.4.1.
The direct generator/replay is
`tools/check-dirk14-two-clock-reflected-allocation.py`;
it verifies the reduced standard basis is exactly
\(\{1\}\), with no saturation or modular inference.
All equations are necessary, so even complex solutions
of this reduced polynomial system are impossible.

This closes only the reflected complete/middle allocation
of the symmetric hull, not all symmetric assignments,
the general two-nonpure chart or the unrestricted
stage bound. It is an exact rational replay, not a
Lean-native certificate.

#### Remaining reflection-invariant split allocations

If the seven proper clocks form a symmetric Jacobi hull
and the three split clocks are reflection invariant,
the other two pairings are also impossible. In the centered
coordinate, the remaining four clocks form two pairs:
either \(x=-a,\ y=-t\), or \(x=-t,\ y=-a\).
The preceding reflected complete/middle allocation covers
the third pairing.

No symmetry of the two primitive polynomials is assumed
in the crossed cases. Write \(P=Z^3+kZ\) for the split
cubic. For a complete pair \(r,z\) and middle clock \(m\),
use respectively \((-1,a,x)\), \((1,t,y)\). Put
\(W=(Z-r)(Z-z)\), and let \(c_0\) be the corresponding
reciprocal derivative coefficient. The boundary identities
uniquely recover the scaled residual cubic:
\[
 S=\frac{P(r)}{2(r-z)(r-m)},\qquad
 T=\frac{P(z)}{2(z-r)(z-m)},\qquad
 c_0=\frac{T-S}{z-r},\qquad
 H=W(c_0 Z-r c_0+S).
\]
Indeed \(S=c_0(r-b)\), \(T=c_0(z-b)\) for residual
root \(b\); all denominators here are nonzero by
distinctness of the clocks. Then the remaining cubic
identity is
\[
 c_0\left(P-\frac{(W(Z-m)H)'}{W}+6H\right)-H=0.
\]
Apply this to both pairs, recovering the scaled cubics
\(H_L=c_0 U,H_R=w_0 V\). Substitute their product in
the three split and two middle cofactor equations; the
common scale is absorbed into \(\theta\), determined at
the split midpoint. The septic identity
\(P(Z^2-a^2)(Z^2-t^2)=ZD_6-\kappa D_5\)
determines \(\kappa\) from its next coefficient.

Thus, after clearing the proven nonzero denominators,
only three variables \(a,t,k\) remain. In both allocations
the rational polynomial ideal has reduced standard
basis \(\{1\}\), without saturation. Replay:
`tools/check-dirk14-two-clock-crossed-allocation.py`
with argument 1 or 2, piped to Singular 4.4.1.
Together with the preceding case this excludes every
reflection-invariant split allocation in the symmetric
hull for this inventory. An asymmetric split allocation
in a symmetric hull is not covered; neither is a
nonsymmetric hull. This is exact rational algebra, not
a Lean-native certificate or an unrestricted stage bound.

#### All asymmetric split allocations of the symmetric hull

The symmetric proper Jacobi hull is now impossible for
the largest two-nonpure inventory, even when the split
labels themselves are not reflection invariant.

Write its seven distinct proper clocks as
\(0,\pm u,\pm v,\pm w\), none equal to the literal
endpoints \(\pm1\). The ordered four labels
\((a,t,x,y)\) determine the remaining three split labels.
Relabeling the three pairs and choosing their signs
does not change the algebraic problem. Reflection of
the whole tableau data interchanges the forward and
opposite primitive identities; combined with a sign
relabeling this interchanges \(a,t\) and \(x,y\).
Consequently the asymmetric allocations have exactly
12 orbit representatives. The replay enumerates the
orbits directly from all ordered four-label selections.

For each representative use its actual monic split cubic
\(P\), not an assumed odd cubic. The preceding boundary
reconstruction applies verbatim. For efficiency, store
the numerator of each scaled cubic over a common
denominator. In detail, for a complete pair \(r,z\) and
middle clock \(m\), set
\[
 d=2(r-z)(r-m)(z-m)(z-r),\quad
 S_0=P(r)(z-m),\quad T_0=-P(z)(r-m),
\]
\[
 c_1=T_0-S_0,\quad b_1=rc_1-S_0(z-r),\quad
 H=(Z-r)(Z-z)(c_1Z-b_1).
\]
Then \(c_0=c_1/d\), \(H/d=c_0 U\), with
\(d\ne0\). The cubic identity becomes
\[
 c_1\left(dP-
 \frac{((Z-r)(Z-z)(Z-m)H)'}{(Z-r)(Z-z)}
 +6H\right)-dH=0.
\]
The derivative quotient is polynomial. Using opposite
boundary data likewise yields a numerator cubic for
the opposite primitive. Their product absorbs both
nonzero denominators into the common cofactor scale.
Determine that scale using a split root, multiplying
by its nonzero \(D_6\) value instead of dividing.
The other two split and both middle identities give
four polynomial equations. The two Jacobi coefficient
identities come from the monic septic
\[
 Z(Z^2-u^2)(Z^2-v^2)(Z^2-w^2)=ZD_6-\kappa D_5.
\]
Before computing each exact standard basis, remove
only factors of the distinct-clock guard
\[
 uvw(u^2-1)(v^2-1)(w^2-1)
 (u^2-v^2)(u^2-w^2)(v^2-w^2).
\]
Every such factor is necessarily nonzero. The 12
rational ideals all yield the unit ideal in Singular
4.4.1 using incremental degree-sorted standard bases,
without a final saturation or modular inference.

Replay: run
`python tools/check-dirk14-two-clock-asymmetric-split.py i 0 | Singular -q`
for indices \(i=0,\ldots,11\); each returns `UNIT`.
The reflection-invariant split cases were excluded
above. This closes the symmetric Jacobi hull for this
particular repeated-middle inventory, not the general
nonsymmetric hull, other inventories, or the unrestricted
DIRK14 stage bound. These are exact rational calculations,
not Lean-native certificates.

#### A single boundary equation per primitive, without reflection

The general two-nonpure inventory can be reduced further
without an assumption about the symmetry of its proper
clocks. Let \(P=X^3+p_2X^2+p_1X+p_0\) be its
split cubic, and retain the previous boundary notation
\(r,z,m,W=(X-r)(X-z),d,c_1,b_1\).
Here \(b_1/d=c_0 b\), not the residual root itself.
The coefficient of \(X^2\) in
\[
 \frac{(W^2(X-m)(X-b))'}{W}-6W(X-b)
\]
is \(b-5m+2r+2z\). Hence the residual root
is recovered independently of division by \(c_0\):
\[
 b_2=d(-r-z-p_2)+b_1+c_1(-5m+2r+2z).
\]
The entire cubic identity is equivalent to the single
scalar equality
\[
 b_1d=c_1b_2,
\]
with \(b=b_2/d\), \(c_0=c_1/d\).
Necessity follows from the coefficient identity and the
two boundary evaluations. Conversely, the cubic
difference has degree at most two; the scalar equality
makes its boundary evaluations and its quadratic
coefficient vanish. It is therefore identically zero
since \(r\ne z\). This uses only the same nonzero
distinct-clock denominators as before.

For the general hull, divide
\((X-\tau)D_6-\kappa D_5\) by the monic quartic
\((X-a)(X-t)(X-x)(X-y)\); the quotient is the
candidate \(P\) and the four remainder coefficients
must vanish. Apply the single boundary equation
at \((0,a,x)\) and \((1,t,y)\). Let
\(H_L=W_L(d_L X-b_{2,L})\), and similarly \(H_R\),
so these cubics are the actual monic residual cubics
times their known nonzero denominators. Their product
\(B=H_LH_R\) has a rescaled cofactor \(\eta\).
If \(E=\operatorname{rem}_P B\) and
\(J=\operatorname{rem}_P D_6\), the remaining constraints
say that the following two columns are proportional:
\[
 \begin{pmatrix}
 E_0 & J_0\\
 E_1 & J_1\\
 E_2 & J_2\\
 c_{1,L} B(x) & (6c_{1,L}-d_L)D_6(x)\\
 c_{1,R} B(y) & (6c_{1,R}-d_R)D_6(y)
 \end{pmatrix}.
\]
The second column is nonzero because \(D_6\) does
not vanish at any actual split root. The three minors
within its first three rows and the six minors
connecting those rows to the two middle rows suffice:
one of \(J_0,J_1,J_2\) is nonzero.

This produces six clock/hull variables and eliminates
the residual roots, derivative coefficients and common
cofactor as independent unknowns. It can be viewed as a
rational four-variable system as well: the two middle
clocks determine \(\tau,\kappa\) uniquely by
\[
 \kappa=\frac{x-y}{D_5(x)/D_6(x)-D_5(y)/D_6(y)},\qquad
 \tau=x-\kappa D_5(x)/D_6(x).
\]
The denominator is nonzero because the two distinct
middle clocks satisfy the same Jacobi pencil.
The six-variable form avoids expanding these rational
denominators. It is a reduction of the necessary
polynomial system, not a claim that this chart or its
remaining nonsymmetric hull has been excluded.

Generator:
`tools/generate-dirk14-two-clock-reconstructed-ideal.py`
with characteristic 0 and phase 1 emits the full
rational ideal; phase 0 omits the cofactor equations.
Prime-characteristic runs are diagnostic only.

#### Exact real-hull parameter bands

A separate restriction on the remaining nonsymmetric
clock search follows from the real-root geometry of the
Jacobi pencil. Work in the centered coordinate, with
proper endpoints \(-1,1\) and monic Jacobi polynomials
\(D_6,D_5\) orthogonal for \((1-Z^2)dZ\).
Write the pencil as
\[
 (Z-\tau)D_6-\kappa D_5.
\]
Let \(\lambda_1<\cdots<\lambda_6\) be the zeros of \(D_6\).
The partial fractions of \(D_5/D_6\) are
\[
 \frac{D_5(Z)}{D_6(Z)}=
 \sum_{i=1}^6\frac{\rho_i}{Z-\lambda_i},
 \qquad \rho_i=\frac{13}{48}(1-\lambda_i^2)>0.
\]
The residue formula follows by evaluating
\((1-Z^2)D_6'=-6ZD_6+(48/13)D_5\) at each zero.

For \(\kappa>0\), the function
\(f(Z)=Z-\kappa D_5(Z)/D_6(Z)\) is strictly increasing
on each of its seven intervals. Its endpoint limits
give exactly one root of \(f(Z)=\tau\) on each
interval. All proper roots lie strictly inside
\((-1,1)\) precisely when
\[
 0<\kappa<8/13,\qquad |\tau|<1-13\kappa/8,
\]
since \(D_5(1)/D_6(1)=13/8\).

For \(\kappa=-\delta<0\), every bounded interval
between consecutive poles contains at least one root:
the limits of \(f\) are \(+\infty,-\infty\).
Moreover
\[
 f'=1-\delta\sum_i\frac{\rho_i}{(Z-\lambda_i)^2},
 \qquad f'''=-6\delta\sum_i\frac{\rho_i}{(Z-\lambda_i)^4}<0.
\]
Thus \(f'\) is strictly concave on every bounded
interval and has at most two zeros. An interval
has three distinct roots precisely when its two
critical points exist and \(\tau\) lies strictly
between their critical values (away from tangency).
On either exterior interval there is a unique
critical point: a maximum on the left and a minimum
on the right, giving zero or two roots depending
on \(\tau\). Consequently seven distinct real roots
require one extra pair, either in a single bounded
interval (three roots there) or in one exterior
interval (two roots there). This classifies the
negative-coupling real-hull bands by critical values,
without making any range assumption on the clocks.

There is a uniform rational bound on the bounded
interval alternative. If a bounded interval
\((\lambda_i,\lambda_{i+1})\) contains three roots,
then \(f'>0\) somewhere. Minimizing the two neighboring
terms of the derivative sum gives the necessary
inequality
\[
 \delta<
 \frac{(\lambda_{i+1}-\lambda_i)^2}
 {(\rho_i^{1/3}+\rho_{i+1}^{1/3})^3}<\frac9{100}.
\]
The last strict bound follows from exact root brackets
\((209,210)/1000,(591,592)/1000,(871,872)/1000\)
and their negatives, with cube-root residue lower
bounds \(63/100,56/100,40/100\).
If instead the extra pair occurs in an exterior
interval and both roots lie inside \((-1,1)\),
its critical point must lie inside the endpoints.
This implies \(f'(-1)>0\) or \(f'(1)>0\), respectively.
Since \((D_5/D_6)'(1)=-91/16\), it follows that
\(\delta<16/91\). In particular the entire
all-interior real hull satisfies
\[
 -16/91<\kappa<8/13,\qquad \kappa\ne0.
\]
The rational arithmetic, root brackets and constants
are checked by `tools/check-jacobi-seven-real-hull.py`.
This is a parameter-domain restriction, not exclusion
of nonsymmetric hulls or an improved unrestricted
stage lower bound. The centered coordinate scales
the coupling by four relative to the original
\([0,1]\) coordinate.

#### Certified exclusion on a positive-coupling parameter rectangle

The largest two-nonpure repeated-middle inventory is
impossible on the following closed rectangle of the
centered Jacobi parameters:
\[
 |\tau|\le1/4,\qquad 1/32\le\kappa\le3/8 .
\]
All proper roots of these hulls are interior.
Reflection reduces the computation to \(\tau\ge0\).

The root enclosure is particularly simple here. For
positive coupling all seven roots are simple and ordered,
one in each pole interval. Each root is increasing in
\(\tau\); implicitly differentiating \(f(Z)=\tau\)
also gives
\[
 \frac{\partial Z}{\partial\kappa}
 =\frac{Z-\tau}{\kappa f'(Z)}.
\]
For fixed \(\tau\), the sign cannot change unless the
root equals \(\tau\); in that event \(D_5(\tau)=0\)
and the same root is constant for all positive coupling.
Each root is therefore monotone in coupling at fixed
\(\tau\). Its extremal values over any rectangular
parameter box occur at the four corners. At each corner,
the replay proposes seven numerical brackets, then
checks exact rational septic signs and disjointness.
The brackets, rather than the numerical approximations,
certify root enclosures.

For every box enumerate all 840 ordered assignments
of four nonsplit proper clocks. Evaluate the two
single boundary equations and the split and middle
cofactor equations using outward-rounded binary64
interval arithmetic. A nonzero enclosure of any one
necessary residual excludes that allocation throughout
the box. Subdivide only for surviving allocations.
The root brackets and dyadic parameter coordinates are
exact rationals. Every floating arithmetic operation
used for interval endpoints is rounded outwards with
`nextafter`, including conversion of the rational
Jacobi coefficients. No floating root approximation
is accepted without the exact sign check.

Replay `python tools/check-dirk14-real-hull-box.py 20`:
2,549 boxes, zero unresolved allocations, deepest
exclusion at depth 16. The optional `triangle` mode
is intended for the wider positive-coupling region;
no claim about its completion is made here.
This excludes a genuine two-dimensional parameter
region, including nonsymmetric hulls. It is not an
exclusion of all positive-coupling hulls, nor a Lean
certificate or changed unrestricted stage bound.

The wider triangular replay also completed:
`python tools/check-dirk14-real-hull-box.py 22 triangle`
(using the same enclosures and exact rational domain
pruning), with 14,165 boxes, zero unresolved allocations,
and maximum exclusion depth 22. Thus the rectangle
can be enlarged to
\[
 \kappa\ge1/64,\qquad
 |\tau|+13\kappa/8\le63/64.
\]
The remaining interior positive-coupling problem is
confined to the thin strips near zero coupling or
the two endpoint boundaries. Exterior hulls and
negative coupling are not covered by this result.

#### All interior positive-coupling hulls

The interval treatment also closes the two boundary
strips omitted by the regular triangle. In addition
to the original cofactor equations, for every split
or middle label \(q\) write its equation in the form
\(L_q=\eta R_q D_6(q)\), with the scalar \(R_q\)
absorbing the middle coefficient if present.
Since the actual septic vanishes at every such label,
\[
 (q-\tau)L_q=\eta\kappa R_q D_5(q).
\]
All pairwise proportionality minors of this second
form vanish, alongside those of the original form.
These polynomial tests remain meaningful even when
\(q=\tau\), and avoid a common small factor \(\kappa\)
in the original cofactor comparison. No division by
a possibly zero parameter is involved.

In the refined replay, evaluate \(D_6\) as a product
over its six exact rationally bracketed poles; compute
the extra cofactor minors only for surviving allocations.
The root enclosures extend to \(\kappa=0\) by continuity:
the limiting sorted roots are the six poles together
with \(\tau\), allowing a coincident limiting root.
Sorting the lower and upper interval endpoints
separately contains each corresponding ordered root.
Monotonicity for positive coupling therefore gives
the same corner enclosure even at a zero-coupling
edge. No actual admissible hull has \(\kappa=0\).

The refined generator
`tools/check-dirk14-real-hull-refined.py`
shares the original interval and exact-root kernel.
Its two complete covers are:
* \(0\le\tau\le1,\ 0<\kappa\le1/64\)
  (including the closure for interval evaluation);
* \(1/256\le\kappa\le8/13,
  0\le\tau,\ \tau+13\kappa/8\le1\).
Run with arguments `20 zero` and `26 full`
respectively: 2,233 and 5,395 boxes, zero unresolved allocations,
maximum depths 17 and 20. Reflection covers negative \(\tau\).
Their union covers every positive-coupling hull
with all seven proper clocks strictly interior,
without removing any neighborhood of a collision
or endpoint. These are interval certificates for
this one inventory, not a claim about exterior
hulls, negative coupling, or the unrestricted
stage bound.

#### Exterior positive-coupling clocks as compact parameters

The refined interval replay also excludes
\(|\tau|\le2,\ 0<\kappa\le2\), including exterior
proper clocks: mode `26 wide` gives 10,467 boxes,
zero unresolved allocations and maximum depth 24.
The unbounded parameter domain is not covered yet.

There is a natural compactification of that domain.
For positive coupling let \(l<\lambda_1\) and
\(r>\lambda_6\) be the two outermost proper roots,
and write \(R=D_5/D_6\). The extreme roots determine
the pencil through
\[
 \kappa=\frac{r-l}{R(r)-R(l)},\qquad
 \tau=r-\kappa R(r).
\]
Both denominators have the required positive sign.
For each of the five inner roots \(z\), implicit
differentiation gives
\[
 \frac{\partial z}{\partial r}
 =\frac{f'(r)(z-l)}{\kappa f'(z)(R(r)-R(l))}>0,
 \qquad
 \frac{\partial z}{\partial l}
 =\frac{f'(l)(r-z)}{\kappa f'(z)(R(r)-R(l))}>0.
\]
Thus corner enclosures also work using the extreme
roots rather than the original pencil parameters.
Reflection permits \(r\ge-l\); if any root is
exterior then \(r>1\) on this reflected half.
Set \(u=1/r,\ v=-1/l\).
The parameter domain becomes bounded:
\(0<u\le1,\ u\le v<-1/\lambda_1\).
The five interior roots decrease with \(u\) and
increase with \(v\).

These inner roots have a polynomial representation
that extends to infinity. Put
\(A(q)=q^6D_6(1/q)\), \(B(q)=q^5D_5(1/q)\).
The interpolating-line identity for every proper root is
\[
 R(z) = \frac{r-z}{r-l}R(l)+\frac{z-l}{r-l}R(r).
\]
After clearing denominators and removing the two
outer factors, the inner polynomial is
\[
 \frac{(u+v)A(u)A(v)D_5(z)
 -D_6(z)\bigl[-v^2(1-uz)B(v)A(u)
             +u^2(1+vz)B(u)A(v)\bigr]}
 {(u+v)(uz-1)(vz+1)} .
\]
The displayed quotient is a polynomial of degree five
in \(z\), with rational polynomial coefficients in
\(u,v\), verified exactly by
`tools/check-jacobi-outer-clock-compactification.py`.
At \(u=v=0\) it is \(-D_5\), not the zero polynomial.
When only \(r\) tends to infinity at fixed \(l\),
the five roots tend to the unique solutions of
\(R(z)=R(l)\) in their pole intervals; the reflected
statement holds for \(l\to-\infty\).
If \(l\to\lambda_1\) at fixed or diverging right
root, the inner roots tend to the right-hand poles
of their respective intervals.

The compactification removes the unbounded Jacobi
parameters from the root-enclosure problem.
The remaining task is to homogenize the primitive
and cofactor tests in the extreme clocks without
introducing spurious common zeros at infinity.
No unbounded-domain exclusion is claimed yet.

The larger bounded replay also passed: mode `28 wide8` excludes
\(|\tau|\le8,\ 0<\kappa\le8\), with 22,145 boxes, zero
unresolved allocations, and maximum depth 28.

#### Projective residuals and the double-infinity corner

The compactified search has a genuine exclusion at
infinity: both extreme proper clocks cannot satisfy
\(l\le-8,\ r\ge8\) in this inventory. In the
coordinates above, this is the closed corner
\(0\le u,v\le1/8\) after reflection.

For a polynomial expression in the numerical clocks,
evaluate a pair of nonnegative integer exponents
\((i,j)\) along with its interval numerator. The
numerator encloses the expression multiplied by
\(u^iv^j\). The extreme clock inputs are thus
\((-1,0,1)\) and \((1,1,0)\) (numerator followed
by the two exponents); the finite inner clocks have
both exponents zero. Multiplication adds the
exponents. Addition takes their coordinatewise
maximum, multiplying each summand's numerator by
the missing nonnegative powers before adding.
This never divides by an interval containing zero.
A numerator bounded away from zero rules out the
necessary equality at every actual \(u,v>0\).

One cancellation in the single primitive boundary
equation is critical. In its earlier notation,
\[
 2c_1-d=-2(r-m)
 \bigl[(p_2+2r+m)z^2+(p_1-r^2-2rm)z
                 +p_0+r^2m\bigr]-2P(r)(z-m).
\]
Here \(r\) denotes the literal endpoint of this
primitive, \(z\) its complete companion and \(m\)
its middle clock. Use the equivalent reconstruction
\[
 b_2=d(-r-p_2)+b_1+c_1(-5m+2r)+z(2c_1-d).
\]
The right-hand side of the first identity is
quadratic, not cubic, in \(z\); the second
identity therefore avoids a spurious common
reciprocal-scale factor in the projective boundary
residual. No true finite solution is removed.
In particular at the double-infinity corner the
old expression leaves 40 possible allocations,
whereas the new one excludes them.

The five inner roots at parameter corners are
certified by the exact compactified degree-five
polynomial and rational sign brackets. The earlier
monotonicity gives their interval bounds, with
continuity at \(u=0\) or \(v=0\). Use the
two primitive boundary residuals and all ten pairwise
cofactor minors, evaluated with the projective
numerators. The root and interval arithmetic
kernel is shared with the preceding replays.

`python tools/check-dirk14-outer-projective.py 14 tail`
completed in 37 boxes, zero unresolved allocations.
The optional full compact-domain mode is still a
prospective search, not a completed certificate.
This is a scoped exclusion of simultaneously large
opposite exterior clocks; no general stage lower
bound changes.

#### Completing the positive-coupling search

Only a bounded region needs the original parameter
replay. For \(\tau\ge0\), the extreme clocks satisfy
\(r\ge-l\). Since all poles lie strictly inside
\((-1,1)\) and the residues sum to one,
\[
 R(r)>\frac1{r+1},\qquad -R(l)>\frac1{-l+1}.
\]
Consequently
\[
 \kappa<r(r+1),\qquad 0\le\tau<r.
\]
These imply that \(r\le2\) lies within the already
excluded bounded parameter box \(|\tau|\le8\),
\(0<\kappa\le8\). The exterior case \(r\ge2\)
therefore needs only the compact half-rectangle
\(0\le u\le1/2,\ 0\le v\le7/6,\ u\le v\).

The original full projective replay at depth 26
completed with 17,721 boxes and just 79 unresolved
allocation/box pairs. Every one belonged to the
single allocation \((6,1,3,4)\) in zero-based sorted
proper-clock indices, with \(u\) in
\([0.693603515625,0.7032470703125]\).
This is wholly within the already excluded
\(r\le2\) region. Together these two finite covers
exclude every positive-coupling hull, with no
assumption on whether the proper abscissae are
interior or exterior, for the largest repeated-middle
two-nonpure inventory. The optional `26 combined`
mode performs only the previously uncovered compact
half-rectangle; it does not need to reach the old
unresolved boxes. Negative coupling remains open.
No unrestricted stage bound or Lean claim follows
from this scoped computation.

#### Real-root enclosures without assuming simple corner roots

Negative coupling requires a different enclosure
argument because parameter boxes may straddle the
discriminant. The pencil \((Z-\tau)D_6+\delta D_5\)
is affine in the two parameters. At each fixed
real \(Z\), its values over any parameter rectangle
are contained between the four corner evaluations.
Isolate **all real roots** of each corner polynomial
by rational Sturm brackets, retaining multiplicities.
Sort and merge their brackets. In a gap between
brackets, all four corner signs are constant.
If they agree strictly, the gap contains no possible
root for any parameters in the rectangle. The
remaining connected bands contain every actual
real root, even if a corner has only five real roots
or a repeated root.

A band has capacity at most \(j\) if its
\(j\)-th derivative is nonzero throughout the band
for all box parameters (by Rolle's theorem).
Every derivative is still affine in the parameters.
Convert each of the four corner derivative
polynomials to Bernstein coefficients on the band;
if all four sets of coefficients share a strict
sign, their convex combinations prove the required
nonvanishing. Enumerating integer occupancies of
the bands within their capacities and totaling
seven yields valid sorted-root enclosures. If no
occupancy exists, no seven-real-root hull exists
within the parameter box. The exact prototype
`tools/check-jacobi-negative-hull-envelope.py`
includes a box with seven separated unit-capacity
bands and another with only five unit-capacity bands,
which is excluded for all-interior roots.
It is not yet a complete negative-coupling cover.

The independent restricted replay `26 combined`
subsequently completed with 13,733 boxes and zero
unresolved allocations. Thus the positive-coupling
exclusion also has a direct compact-half-rectangle
cover with no need to inspect the 79 older
overlapping leaves.

#### Negative coupling: the right exterior-pole pair

Reflection permits \(\tau\ge0\), so negative coupling
cannot have its extra pair in the left exterior pole
interval (there \(f<0\)). Suppose it has two roots
\(l<r\) in the right exterior pole interval
\((\lambda_6,\infty)\). The other five roots are
in the five bounded pole gaps. Parametrize by this
pair itself, rather than a box crossing the
discriminant:
\[
 \delta=\frac{r-l}{R(l)-R(r)},\qquad
 \tau=l+\delta R(l).
\]
The formula extends continuously to \(l=r\) by
\(\delta=-1/R'(l)\). For each of the other roots
\(z<l\), implicit differentiation gives
\[
 z_l=\frac{f'(l)(r-z)}{(r-l)f'(z)}>0,qquad
 z_r=\frac{f'(r)(z-l)}{(r-l)f'(z)}>0.
\]
Here \(f'(l)<0<f'(r)\), and all five other
derivatives \(f'(z)\) are negative because each
gap has exactly one simple root and the crossing is
from positive to negative. Similarly \(\tau\)
increases in both pair coordinates, using
\(R(l)>R(r)>0\). Thus corner enclosures apply
even on the closure of the pair-coordinate region.
As either pair coordinate tends to \(\lambda_6\)
with the other fixed or tending to the same pole,
the five inner roots tend to the left poles of
their gaps.

For both pair clocks interior to the integration
interval, use \(\lambda_6<l<r<1\), with the
rational lower bound \(871/1000<\lambda_6\).
At each rational corner divide the exact septic
by both known linear factors, checking zero
remainders, then exactly bracket the five roots
of the quotient. At the pole boundary use the
limiting left poles. The two pair clocks themselves
are enclosed directly. Evaluate the shared two
boundary and cofactor tests on all assignments.
`python tools/check-dirk14-negative-right-pair.py 26`
completed with 2,183 boxes, zero unresolved
allocations, maximum depth 18. This excludes
every negative-coupling right-pair hull having
both pair clocks interior.

For an exterior pair with \(r\ge1\), the same
compactification as in the positive case uses
\(u=1/r,v=1/l\), and the earlier polynomial
\(Q(z,u,-v)\) has precisely the other five roots.
The monotonicity is decreasing in both reciprocal
coordinates. The shared projective replay has a
prospective `negative` mode for this bounded
parameter domain; a completed certificate is
not yet claimed. The bounded-gap triple alternative
also remains open. No unrestricted lower bound
changes.

#### Negative-coupling completion by divided-difference weights

The exterior-pair projective replay `26 negative`
completed with 14,871 boxes and no unresolved
allocations. It covers all remaining right-pair
hulls, including unbounded abscissae.

For the bounded-gap triple, let \(l<r\) be the
outer two of its three clocks in the gap
\((\lambda_j,\lambda_{j+1})\). The divided
difference of the rational function \(R\) shows
that the remaining five clocks are exactly the
zeros of
\[
 S(Z)=\sum_i\frac{\sigma_i}{Z-\lambda_i},
 \qquad
 \sigma_i=\frac{\rho_i}{(l-\lambda_i)(r-\lambda_i)}>0 .
\]
Indeed these are the zeros of the second divided
difference \(R[l,r,Z]\), since the actual
seven clocks lie on one affine line in the graph
of \(R\). The positive residues give exactly
one simple zero per bounded pole gap, even in the
gap containing \(l,r\). In that gap its zero must
lie between \(l,r\). Also
\[
 \delta=(\sum_i\sigma_i)^{-1},\qquad
 \tau=l+r-\frac{\sum_i\sigma_i\lambda_i}{\sum_i\sigma_i}.
\]
Reflection reduces the five gaps to the central
gap and the two positive gaps.

For interval evaluation multiply all residues by
\(A B\), where
\(A=(l-\lambda_j)(r-\lambda_j)\) and
\(B=(\lambda_{j+1}-l)(\lambda_{j+1}-r)\).
The two adjacent weights become \(\rho_j B\)
and \(\rho_{j+1}A\), and all other denominators
are bounded away from zero. For each gap, choose
lower and upper sign envelopes of \(S\) by
monotonicity in the positive weights and the
pole coordinates (within the gap); numerical
bisection merely proposes bounds, which are
checked by directed-rounding sign evaluation.
This gives all five root enclosures and the
weighted-mean enclosure of \(\tau\) needed for
the shared primitive/cofactor residuals.

The only troublesome limiting boxes have \(l,r\)
near the opposite poles, where both normalized
adjacent weights become small. Instead relax
their ratio to an independent interval variable
\(h\in[0,1]\), normalizing their sum to one.
For every nonadjacent pole the normalized weight
then satisfies both exact formulas
\[
 \frac{\rho_i}{\rho_j}
 \frac{Ah}{(l-\lambda_i)(r-\lambda_i)},\qquad
 \frac{\rho_i}{\rho_{j+1}}
 \frac{B(1-h)}{(l-\lambda_i)(r-\lambda_i)} .
\]
Intersect the two enclosures, using \(h,1-h\)
for the adjacent weights. This is a relaxation
rather than an assumption about the ratio.
It works uniformly even when both clocks tend
to their opposite poles.

Run `tools/check-dirk14-negative-triple-pair.py`
for gap indices 2, 3, 4 (zero-based):
`20 j tail` covers the three small rational
opposite-pole rectangles in 25, 25, 55 boxes
respectively, with no unresolved allocations.
The preceding full two-clock runs at depth 24
visited 1,901, 3,875, 2,725 boxes; their only
remaining boxes (10, 6, 26 respectively) lie
strictly inside those covered rectangles. Mode
`24 j full` directly checks the complementary
domain, skipping only boxes contained in the
exact tail rectangles.

Together with the positive-coupling and the
exterior-pair results, this excludes the entire
largest two-nonpure repeated-middle inventory
with complete literal endpoints and rank-zero
interior Schur chart. No other inventory or
unrestricted DIRK14 stage-count result is
implied, and these exact interval replays are
not Lean-native certificates.

### Pure-forward complete-origin/terminal-right placement excluded

The same Jacobi-hull covers apply to a second, distinct
inventory, the pure-forward case with complete left
zero and complete right one. In the centered coordinate
let \(a,t,x,y\) be the four nonsplit proper labels,
\(P=Z^3+p_2Z^2+p_1Z+p_0\) the monic split cubic,
and \(W_L=(Z+1)(Z-a), W_R=(Z-1)(Z-t)\).
The preceding complete-endpoint reconstruction gives
\[
 F=W_L^2(Z-x)(Z-b),\qquad
 K=W_R^2(Z-x)(Z-y).
\]
The two product moments make \(b,y\) distinct interior
roots of an orthogonal quadratic for a positive weight.
The shared-simple-root first-pole argument above then
also gives \(x\in(-1,1)\), \(a>-1\), \(t<1\),
and excludes \(a\ge1,t\le-1\) simultaneously.
No global abscissa range assumption is needed.

There are only five scalar polynomial residuals to test.
Put \(N=(Z-x)W_R\). The cubic relation is
\[
 6(P-N)=\theta(K'/W_R-6N).
\]
Both sides have degree at most two. Eliminate
\(\theta\) by the three two-by-two coefficient minors.
The coefficients of the second column in descending
order are
\[
 \begin{pmatrix}
 2t+x-5y+2\\
 -3tx+3ty-4t+4xy-3x+3y\\
 -2txy+5tx-ty-2xy
 \end{pmatrix}.
\]
The pure forward identity \(F'/W_L=6P\)
recovers its residual root from
\(b_5=5b=-6p_2-4a+4-5x\). The two remaining
coefficient equations are
\[
 \begin{aligned}
 3ab_5-10a+15ax-3b_5+4b_5x-15x&=30p_1,\\
 ab_5-2ab_5x+5ax+2b_5x&=30p_0.
 \end{aligned}
\]
These polynomial necessary conditions need no
division by a variable coefficient and no additional
moment integration.

Reuse the previous real-hull covers, replacing only
the polynomial test: evaluate the five residuals
and the root-placement inequalities above. Because
this placement is asymmetric, evaluate both
clock reflections at every box, retaining an
allocation if either survives. The projective
arithmetic evaluates the same homogeneous residual
numerators and sign inequalities. The completed
replays of
`tools/check-dirk14-pure-forward-endpoints.py`
are as follows:

| Mode | Depth limit | Boxes | Unresolved |
|---|---:|---:|---:|
| wide8 | 28 | 2,983 | 0 |
| combined | 28 | 351 | 0 |
| negative | 28 | 865 | 0 |
| right | 28 | 25 | 0 |
| triple gap 2 | 30 | 1,083 | 0 |
| triple gap 3 | 30 | 561 | 0 |
| triple gap 4 | 30 | 419 | 0 |

The corresponding `tail 24 j` replays cover the
three exact delegated limiting rectangles, each
with zero unresolved allocations. The other
replay coverage arguments (including the bounded
positive-coupling box and compactified exterior
domain) are unchanged. Thus the pure-forward
complete-origin/terminal-right endpoint placement
is impossible. The remaining two pure-forward
placements, and other two-nonpure inventories,
are not excluded by this result. This is a
shared exact interval proof, not a Lean-native
certificate or new unrestricted stage bound.

### Pure-forward split-origin/terminal-right placement

For the next pure-forward placement the same
three cubic coefficient minors apply, now with
the split cubic
\[
 P=(Z+1)(Z-s_1)(Z-s_2),
\]
two complete left proper labels \(a,b\), and
complete right companion \(t\). There are 1,260
assignments of the seven proper labels: choose the
ordered \((t,x,y)\), then two of the remaining four
as the unordered split companions, the last two
being the unordered complete left pair.

For the correction divisibility test normalize
the scalar primitive to \(F=60JQ\), where
\(Q=(Z-a)(Z-b)P\) is monic and \(J\) is anchored
at the literal origin \(-1\). Set \(Y=Z+1\)
and let \(e_i\) denote the elementary symmetric
polynomials of \(a+1,b+1,s_1+1,s_2+1\).
Then
\[
 F(Z)=Y^2(10Y^4-12e_1Y^3+15e_2Y^2-20e_3Y+30e_4).
\]
At a complete left root, e.g. \(A=a+1\),
use the equivalent cancellation-free formula
\[
 F(a)=A^3(-2A^3+3E_1A^2-5E_2A+10E_3),
\]
where \(E_i\) are the elementary symmetric
polynomials of the other three shifted factors.
These identities were checked by exact polynomial
integration. The correction constant is eliminated
by
\[
 F(a)D_6(x)-F(x)D_6(a)=
 F(b)D_6(x)-F(x)D_6(b)=0.
\]
A second form is essential near zero coupling:
at an actual proper clock \(q\),
\((q-\tau)D_6(q)=\kappa D_5(q)\). Thus
\[
 F(a)(a-\tau)D_5(x)-F(x)(x-\tau)D_5(a)=0
\]
and likewise for \(b\). These follow by multiplying
the first equations by the two corresponding
clock differences and cancelling the common
nonzero \(\kappa\), not by dividing by
\(q-\tau\). Eliminating \(\tau\) also gives
the vanishing determinant with rows
\((F(q),qF(q),D_5(q))\), for \(q=a,b,x\).

The shared replay
`tools/check-dirk14-pure-forward-split-origin.py`
evaluates these scalar tests on both clock
reflections. For the projective modes, \(\tau\)
can be represented by a numerator/denominator
from the two distinguished outer clocks, and the
second form is multiplied by that denominator.
No potentially zero interval denominator is
used. In particular the same-side pair's factor
\(v-u\) cancels algebraically before projective
evaluation. The negative-coupling interior
right-pair and bounded-gap triple regions have
already passed using the first five equations
(the three cubic minors and two original
correction equations) alone. The full exterior
and positive-coupling replays are still being
completed; no full placement exclusion is
claimed from this step.

The split-origin/terminal-right cover subsequently
completed. The stronger correction tests gave
24,795 boxes in `wide8 28`, 9,999 in
`combined 28`, and 7,859 in `negative 28`,
all with zero unresolved allocations. The interior
negative-coupling replays with the first five
residuals had already finished: 223 right-pair
boxes, and 3,275 / 1,903 / 1,349 bounded-gap
boxes in the three reflected gaps, with their
delegated tail boxes also excluded. Thus the
split-origin terminal-right placement is impossible.
Only the split-origin terminal-left placement
remains in the pure-forward branch.

### Pure-forward split-origin/terminal-left reduction

For the last placement, the complete left labels
are \(1,a\), the complete right labels are \(t,u\),
and the split cubic is \((Z+1)(Z-s_1)(Z-s_2)\).
The same forward correction conditions must hold,
now at \(1,a,x\), where the monic fifth is
\(G=(Z-1)(Z-a)P_S\). Its anchored primitive may
be computed using the preceding formula with
the four shifted factors \(2,a+1,s_1+1,s_2+1\).
All three pairwise cofactor minors at \(1,a,x\)
must vanish.

For the opposite primitive normalize the nonzero
square correction to \(D_6\), write
\(B=(Z-x)(Z-y)(Z-t)(Z-u)\), \(K=BQ_2\)
and \(W=K+D_6=J^*H\). There are no free
opposite primitive coefficients: the anchor and
the complete right pair conditions give
\[
 W(1)=W'(1)=W'(t)=W'(u)=0.
\]
A reconstruction centered at the anchor avoids
a Vandermonde denominator involving \(t-u\).
Write \(L=B(1)\) and
\[
 A_0=-D_6(1)L,\qquad
 A_1=-D_6'(1)L+D_6(1)B'(1).
\]
The first two Taylor coefficients of \(Q_2\)
about one are \(A_0/L^2,A_1/L^2\).
For \(z=t,u\), put
\[
 N_z=-D_6'(z)L^2-B'(z)(A_0+A_1(z-1)),
 \quad E_z=B'(z)(z-1)^2.
\]
All denominators \(L,E_t,E_u\) are nonzero
on actual distinct clocks. The third coefficient
must be \(N_z/(L^2E_z)\); hence
\(N_tE_u-N_uE_t=0\).
For either choice of pivot, multiply through to
recover a polynomial numerator
\[
 \widehat Q_2=A_0E_z+A_1E_z(Z-1)+N_z(Z-1)^2.
\]
The common scale is \(L^2E_z\). This gives
both \(\widehat K=B\widehat Q_2\) and
\(\widehat W=\widehat K+L^2E_z D_6\). The
opposite fifth is the negative derivative
of \(\widehat W\), divisible by \(P_R\);
the earlier decoupled cubic identity is exactly
the condition that the three cubics
\((Z-x)\widehat Q_2,-\widehat W'/P_R,P_S\)
be linearly dependent. Check all four coefficient
minors, using either pivot.

In addition the existing six primitive moments
imply \(\int FW=\int ZFW=0\), and
\(\int Z^j GW=0\) for \(0\le j\le2\).
These follow by integration by parts using
the anchors. They are checked on the scaled
polynomials by termwise integration, without
any variable denominator. Both pivot forms
are used so a poor normalization near a clock
collision cannot invalidate an exclusion.

The generator
`tools/check-dirk14-pure-forward-terminal-left.py`
implements this reduction with the same hull
enclosures. The last placement is not yet
excluded; some narrow opposite-pole limiting
boxes still require stronger tests.

#### Linear moment tests and the zero-coupling degeneration

The two anchor conditions can also be imposed
without selecting either complete-right clock as
a pivot. In the preceding notation, the actual
opposite primitive \(W\), with its correction
scale left free, belongs to the two-dimensional
span of
\[
 W_0=B(A_0+A_1(Z-1))+L^2D_6,qquad
 W_1=B(Z-1)^2.
\]
Both satisfy the two anchor conditions exactly.
The two derivative evaluations at \(t,u\) and
the seven linear moment functionals
\[
 \int F\,W,\ \int ZF\,W,\quad
 \int Z^jG\,W\ (0\le j\le2),\quad
 \int (DG)'W,\ \int (ZDG)'W
\]
are required to vanish, where
\(D=(Z-x)(Z-y)\). The last two follow from the
shifted-fifth identities by integration by parts;
\(G(-1)=0,W(1)=0\).
All two-by-two minors of the two functional
evaluation columns must therefore vanish. This
avoids selecting a small denominator even if
two clock labels are almost coincident.

There is a substantive degeneration at zero
coupling: if all four roots of \(B\) are roots
of \(D_6\), the choice \(K=-D_6\) formally
gives \(W=0\). This is prohibited for an actual
nonzero opposite fifth, but the homogeneous moment
matrix alone may fail to distinguish its limiting
direction. A better test rescales before taking
the limit.

Write the full proper septic as
\(T=B Q_R\), where
\(Q_R=(Z-a)(Z-s_1)(Z-s_2)\).
Since \(T=(Z-\tau)D_6-\kappa D_5\),
the actual nonzero-coupling model satisfies
\[
 \widetilde W=(Z-\tau)W/\kappa=B V+D_5,
 \qquad V=((Z-\tau)Q_2+Q_R)/\kappa .
\]
Here \(V\) has degree at most three, with
\(\widetilde W(1)=\widetilde W'(1)=0\).
It cannot acquire the same zero-polynomial
degeneration at \(\kappa=0\) on a distinct-clock
limit where \(B\) divides \(D_6\), since \(B\)
does not then divide \(D_5\).

Define \(A_0,A_1\) by the previous anchor formulas
with \(D_5\) replacing \(D_6\). The rescaled
model with its scale free is in the span of
\[
 B(A_0+A_1(Z-1))+L^2D_5,\quad
 B(Z-1)^2,\quad B(Z-1)^3 .
\]
On these three columns require the following six
linear functionals to vanish:
\[
 \begin{gathered}
 (t-\tau)\widetilde W'(t)-\widetilde W(t),\quad
 (u-\tau)\widetilde W'(u)-\widetilde W(u),\quad
 \widetilde W(\tau),\\
 \int F\widetilde W,\quad
 \int G\widetilde W,\quad
 \int ZG\widetilde W .
 \end{gathered}
\]
The first two follow from \(W'(t)=W'(u)=0\);
the third is immediate from the rescaling;
the three moments follow from the paired
unshifted moments. All three-by-three minors
are consequently zero on an actual configuration.
The derivation never divides by a clock difference
whose interval may contain zero. All moment
integrals here have polynomial degree at most
13, so seven-point Gauss-Legendre quadrature
evaluated on exact rationally bracketed nodes
and outward-enclosed weights suffices.

The shared prototype
`tools/check-dirk14-pure-forward-terminal-left-rank.py`
uses this shifted rank test for finite parameter
boxes, and the unshifted two-column rank test
for projective boxes. This is a new necessary
test for the remaining placement, not yet its
complete exclusion.

The rescaled test also has a projective form that remains
polynomial when either distinguished outer clock escapes
to infinity. Write \(\tau=n/d\), with \(n,d\) the same
outer-pair polynomials as in the terminal-right test.
The derivative rows are multiplied by \(d\), and the
evaluation at \(\tau\) by \(d^7\). In particular, writing
\(B_n=\prod_{q\in\{x,y,t,u\}}(n-dq)\) and
\(P_5=n^5-10n^3d^2/11+5nd^4/33\), the evaluation row is
\[
 \bigl(B_n(A_0d+A_1(n-d))d^2+L^2 P_5d^2,
       B_n(n-d)^2d, B_n(n-d)^3\bigr).
\]
These polynomial identities were checked by exact symbolic
substitution. The additional shifted moment
\(\int (DG)'\widetilde W=0\) follows because
\(Z(DG)'=(ZDG)'-DG\), and \(\int DGW=0\) follows from
the three existing moments against \(G,ZG,Z^2G\).
Its integrand again has degree at most 13.
The original forward correction at \(a,x\) also gives
\[
 F(a)(ad-n)D_5(x)-F(x)(xd-n)D_5(a)=0.
\]
Unlike a literal quotient evaluation, these equations
may be evaluated on reciprocal-coordinate closed boxes.

The finite shifted-rank tests of the three bounded-gap
tails finished with 11,805, 6,085 and 4,143 boxes,
respectively, all with zero unresolved allocations
(using the preceding six-row version, before the
additional shifted moment and forward relation).
The updated runner includes the projective rows;
the remaining full covers are still in progress.

#### Factored split-root cubic test

The decoupled identity has a particularly small replay in
this placement. At each split root \(r\in\{-1,s_1,s_2\}\),
the two values \((r-x)Q_2(r)\) and \(-W'(r)/P_R(r)\)
are proportional, with the same proportionality factor.
Thus the rows
\[
 \bigl((r-x)P_R(r)\widehat Q_2(r),
          (B\widehat Q_2)'(r)+L^2E_zD_6'(r)\bigr)
\]
have rank at most one. Here \(\widehat Q_2\) is the scaled
quadratic from either complete-right derivative pivot
\(z=t,u\), as above. All three pair minors must vanish
for each pivot. This is the original cubic condition
evaluated at the split roots instead of expanded as a
coefficient determinant; no interval division is used.
The factored derivative formula was checked symbolically
over the rationals. The runner screens these six minors
before the integral rank tests and evaluates the expensive
rows only on surviving allocations.

Earlier full-cover attempts with only the moment tests
had unresolved boxes in the second and fourth negative
triple gaps and near the exterior same-side pole. These
are interval inconclusives, not candidates for actual
tableaux. The stronger combined replays are in progress.

Retesting the 505 previously inconclusive boxes in gap
two and 45 in gap four with the combined cubic and
moment screen excludes all of them. This is a targeted
diagnostic, not a completed full cover.

The shared interval drivers now support an optional
`RK_INTERVAL_CHECKPOINT` environment variable giving
a unique local JSON path per invocation. Every 256
processed boxes they atomically record their exact
rational pending boxes, surviving allocation indices
and counters. The source digest and command arguments
guard against resuming with modified equations or
a different subdivision depth. A stopped run can
therefore resume the same cover rather than restarting.
Checkpoints are trusted local progress artifacts, not
independent certificates; a fresh run without the
variable still verifies the complete cover from scratch.
On a short test, the restarted run reproduced the
same terminal counts exactly.

### Polynomial uniqueness in the remaining mixed inventories

The decoupled primitive equations also admit a common
uniqueness test for the smaller complete-pair counts.
It is independent of the interval-cover calculation.

Let \(F=JG\), with \(F(0)=F'(0)=0\). For fixed
hulls, cubic coefficients and scalar parameters, the
difference \(f\) of two forward solutions with the same
square correction satisfies
\[
 c(X-x)D_L q_0 f'=p_0 f.
\]
Both \(f\) and \(f'\) have degree at most six and five
respectively, and \(P_L\mid f'\).

Here is an exact test for a possible nonzero polynomial
difference. More generally, given nonzero polynomials
\(P,Q\) over a characteristic-zero field, reduce their
quotient to coprime numerator and denominator.
A nonzero polynomial solution of \(Q f'=P f\) exists
precisely when, over an algebraic closure, the reduced
quotient has the form
\[
                 \frac P Q=\sum_{r\in S}\frac{m_r}{X-r},
                 \qquad m_r\in\mathbb Z_{>0}.
\]
Indeed factor \(f\) and take its logarithmic derivative;
conversely the product \(\prod_{r\in S}(X-r)^{m_r}\)
has that derivative. If the coefficients are required
in the original field, the multiplicities must be
constant on conjugate roots (as already follows from
the rational function being defined over the field).
The space of polynomial solutions is at most one-dimensional:
two nonzero solutions have quotient with zero derivative.
The degree is \(\sum m_r\), and any prescribed anchor
or derivative zero imposes a further explicit condition
on the same product. In particular no polynomial part,
repeated pole, or non-positive-integral residue is
permitted.

Apply this with
\[
             P=p_0,\qquad Q=c(X-x)D_Lq_0.
\]
The reduced denominator has degree at most \(3-\ell\),
so there are at most that many distinct roots of a
homogeneous difference. At zero the residue must be an
integer at least two. In particular, if
\(D_L(0)q_0(0)\ne0\), the forward solution with a fixed
square correction is unique. If also \(p_0(0)\ne0\), the
square correction itself is fixed by evaluation of the
inhomogeneous equation at zero. If zero is split, then
\(p_0(0)=0\) but \(q_0(0)\ne0\) by the split-pair law;
also \(D_L(0)\ne0\) since it is a middle-clock factor
or one. Thus fixing the square correction again leaves
at most one solution, and allowing it to vary leaves at
most one affine scalar degree of freedom.

For example, in the \(\ell=r=1\) case, a homogeneous
difference requires \(q_0=\gamma X\), \(\gamma\ne0\).
Its only possible form with the required anchor is
\[
 f=\xi X^m(X-x)^n,\qquad m\ge2,\quad n\ge0,\quad
 m+n\le6,
\]
where
\[
 p_0=c\gamma\bigl(m(X-x)+nX\bigr).
\]
If the complete left label is neither zero nor \(x\),
then it must equal \(mx/(m+n)\), by evaluating \(f'\)
there. Therefore the exceptional ratios in this
inventory are a finite integer list, not arbitrary
homogeneous quintics. The split-origin case cannot
have this exception.

The opposite primitive is handled by the same test
with the anchor one. Put \(K=J^*H\), so \(H=-K'\).
For two solutions with equal square correction their
difference \(k\) satisfies
\[
 \left[\frac{\mu}{\lambda}(X-y)q_0
       -\frac{\nu}{c\lambda}D_Rp_0\right] k'
                 =-q_0 k.
\]
If the bracket is zero as a polynomial then the
homogeneous solution is zero; otherwise the same
logarithmic-derivative classification applies, with
the multiplicity at one at least two. Its reduced
denominator has degree at most \(3-r\).
These arguments remove arbitrary homogeneous
directions from the linear reconstruction in all
five mixed inventories without discarding the rare
exceptional ratios. They are a reduction, not a
closure of those inventories.

#### Monotone corner refinement for a negative-coupling triple

The negative right-pair cover has now completed with
35,625 boxes and no unresolved allocations. The
bounded-gap covers can be sharpened further when a
small box approaches a pole and independent residue
intervals become too wide.

Let \(l<r\) lie in the same bounded pole gap, and
write the equation for the five remaining roots as
\[
 S(z)=\sum_i\frac{\rho_i}
             {(l-\lambda_i)(r-\lambda_i)(z-\lambda_i)}=0.
\]
All residues are positive. There is exactly one root
in each of the five bounded gaps. On a parameter
rectangle where the middle root \(w\) of this particular
gap satisfies \(l<w<r\) throughout, we have
\(S(l)>0>S(r)\). At any root \(z\),
\[
 \frac{\partial z}{\partial l}
 =\frac{S(l)}{(z-l)S'(z)},\qquad
 \frac{\partial z}{\partial r}
 =\frac{S(r)}{(z-r)S'(z)}.
\]
These follow by differentiating the rational function;
for example
\(\partial_l S(z)=-(S(l)-S(z))/(z-l)\).
Also \(S'(z)<0\) identically. Therefore the roots in
gaps to the left of the selected gap increase with
\(l\) and decrease with \(r\); the roots to its right
decrease with \(l\) and increase with \(r\); the middle
root decreases with both variables. The extrema are
thus enclosed by only four exact corner polynomials.
No monotonicity is asserted across a pole or when the
middle-root ordering has not been proved throughout
the rectangle.

The existing residue enclosure certifies that strict
ordering before the new corner test is used.
At each corner, recover the rational Jacobi parameters
from \(l,r\), divide the septic by \((Z-l)(Z-r)\),
and bracket all five roots of the residual polynomial
by exact rational signs. Intersect these bounds with
the original intervals. The sum of the seven roots
is \(\tau\), so summing the refined rational endpoint
bounds also gives a tighter enclosure of that
parameter. This avoids cancellation in the residue
weighted mean.

The supplementary runner
`tools/rk_negative_triple_corner.py` replays any
logged inconclusive bounded-gap boxes with this
refinement and further bisection. It enlarges every
printed binary64 box endpoint outward (the branching
driver's original rational endpoints are enclosed)
and keeps exactly the logged allocation indices.
An initial batch of 183 inconclusive boxes from
gap four is fully excluded in 701 refined boxes.
The full covers themselves remain pending.

#### Coprime cubic coefficients and a common quotient parametrization

The pair law gives a further reduction in every
two-nonpure inventory: the two residual cubic
coefficients \(p_0,q_0\) are **coprime**. Indeed a
common root over an algebraic closure would be a root
of \(P_S\), by
\[
             gq_0+hp_0+\Sigma p_0q_0=\lambda P_S.
\]
All roots of this split hull are real and simple. At
such a common root the actual zero reads would force
\(g=h=0\), making the left side divisible by the
square of that root's linear factor, a contradiction.
Consequently, in the earlier factor allocation of
the interpolant \(B_1=\eta p_0q_0\), each irreducible
factor, including its entire multiplicity, must be
assigned to just one of the two coefficients.

Reduce the pair law modulo each coefficient. Since
the other coefficient is invertible in that quotient,
one obtains
\[
 \gcd(g,p_0)=\gcd(P_S,p_0),\qquad
 \gcd(h,q_0)=\gcd(P_S,q_0)
\]
with monic greatest common divisors. This identifies
the full common factors of each scalar/cubic pair,
including multiplicities. In particular these common
factors are squarefree and disjoint.

Write \(L_0=\gcd(P_S,p_0)\), \(R_0=\gcd(P_S,q_0)\).
At a root of \(p_0\) outside the split hull, the
scalar value \(g\) is nonzero, so the forward norm
equals \(g^2\ne0\). The norm identity
\(\operatorname{Nm}(v)=P_SD_L U\) therefore gives
\[
 \gcd(p_0,D_L)=1,\qquad
 \{z:p_0(z)=U(z)=0\}=\{z:L_0(z)=0\}.
\]
For the latter equality, every common root on the
split hull makes the norm vanish to at least second
order, so \(L_0\mid U\). Reflection gives the
corresponding statements for \(q_0,D_R,V,R_0\).
These identities hold even for nonreal roots
of the cubic coefficients.

The complete pair law can now be imposed by a
Chinese remainder calculation. Define \(g_0\) as
the remainder of \(P_S q_0^{-1}\) modulo \(p_0\),
and \(h_0\) as the remainder of \(P_S p_0^{-1}\)
modulo \(q_0\). For a nonzero constant modulus the
remainder is zero. Then
\[
 \Sigma_0=\frac{P_S-g_0q_0-h_0p_0}{p_0q_0}
\]
is a polynomial by coprimality, and precisely all
solutions of the pair law with fixed \(\lambda\) have
the form
\[
 g=\lambda g_0+p_0 R_g,\quad
 h=\lambda h_0+q_0 R_h,\quad
 \Sigma=\lambda\Sigma_0-R_g-R_h.
\]
This uses only the two reduced scalar quotient
polynomials \(R_g,R_h\); no independent cubic sum
remains. In the full-degree case
\(\deg p_0=2-\ell,\deg q_0=2-r\), both quotient
polynomials and \(\Sigma_0\) have degree at most
three. In deficient-degree cases the original
degree-three condition on \(\Sigma\) is a simple
linear restriction on the coefficients of these
quotients, not another nonlinear equation.

This parametrization handles pure constant
residuals, split endpoint factors, irreducible
quadratics and repeated roots without a separate
case-by-case division. The actual constant product,
primitive equations and chronology remain separate.

#### Completion of bounded-gap four

The full terminal-left gap-four cover
(`check-dirk14-pure-forward-terminal-left-rank.py triple 30 4`)
terminated after 107,891 visited boxes, with 456
inconclusive boxes carrying 1,314 allocation entries
and 57 boxes delegated to the previously excluded
small pole rectangle. The final log contains exactly
456 `LEFT` records. Replaying the full log with
`rk_negative_triple_corner.py 4 <full-log>` visits
2,334 refined boxes with zero unresolved allocations.
Together with the earlier exact tail replay, this
closes gap four in this placement, for both reflected
clock orientations. It does not exclude the other
bounded gaps or positive/projective regions.

#### Direct reconstruction of the second scalar fifth

There is no need to retain two independent scalar
quintics in a two-nonpure search once the clock hull
and the two cubic coefficients are fixed.

First, comparison of degrees in the pair law shows
that at least one of \(p_0,q_0\) has its maximal
allowed degree. If both were deficient, every term
on the left would have degree less than
\(\deg P_S=7-\ell-r\). If exactly one is deficient,
the scalar polynomial on that side must have its
maximal degree: the leading term of the entire pair
law comes from its product with the other, full-degree
cubic coefficient.

As before set \(L_0=\gcd(p_0,P_S)\),
\(R_0=\gcd(q_0,P_S)\). Since each actual cubic read
at a split clock is nonzero, the vanishing scalar
read condition is exactly
\(g(z)=-d_i p_0(z)\) on its left copy and
\(h(z)=-d_j q_0(z)\) on its right copy. In particular,
\[
        \gcd(g,P_S)=L_0,\qquad \gcd(h,P_S)=R_0.
\]
Define the reduced polynomials by division:
\[
 g=L_0\widehat g,\quad p_0=L_0\widehat p,\quad
 h=R_0\widehat h,\quad q_0=R_0\widehat q,\quad
 P_S=L_0R_0 S_0 .
\]
The two product laws, with these common factors
removed, give two congruences for the remaining
unknown \(\widehat h\):
\[
 \begin{aligned}
 \widehat h&\equiv
       \Pi\widehat p\widehat q\widehat g^{-1}
                                      &&\pmod{S_0},\\
 \widehat h&\equiv
       \lambda(P_S/R_0)p_0^{-1}
                                      &&\pmod{\widehat q}.
 \end{aligned}
\]
The first is the reduced constant product law;
the second follows from the linear coefficient pair
law after dividing by \(R_0\). Every inverse is
valid in the indicated quotient: \(\widehat g\)
is coprime to \(S_0\), and \(p_0\) is coprime to
\(\widehat q\). Furthermore \(S_0\) and
\(\widehat q\) are coprime. Thus the two congruences
specify a unique remainder modulo \(S_0\widehat q\).
The convention of a zero remainder modulo a
nonzero constant applies again.

The degree bound for \(\widehat h\) is
\(5-r-\deg R_0\). Subtracting the degree of the
combined modulus gives
\[
 \bigl(5-r-\deg R_0\bigr)-\deg(S_0\widehat q)
       =\ell+\deg L_0-2-\deg\widehat q\le0.
\]
Consequently, for specified \(g,p_0,q_0,\Pi,\lambda\)
and clock hull, **the opposite scalar fifth is unique**
unless \(\deg L_0=2-\ell\) and
\(\deg\widehat q=0\). In that exceptional case
there is at most one affine scalar parameter, the
coefficient multiplying the combined modulus.
If the unique remainder exceeds the degree bound,
there is no candidate at all. The reflected statement
holds when the opposite fifth is specified instead.

In particular, choosing the scalar fifth on one side
determines the other by modular inversion and a degree
test in every nonexceptional inventory, not by a
new multivariate nonlinear solve. Any remaining
parameters must still satisfy the two primitive
equations, norm and chronological constraints;
this reconstruction is a necessary reduction only.

The literal complete-left label supplies two additional
well-scaled correction equations in this same corner
refinement. Since \(F(a)D_6(1)=F(1)D_6(a)\) and
\((a-\tau)D_6(a)=\kappa D_5(a)\), we have
\[
 \begin{aligned}
 F(a)(a-\tau)D_6(1)&=F(1)\kappa D_5(a),\\
 F(x)(x-\tau)D_6(1)&=F(1)\kappa D_5(x).
 \end{aligned}
\]
They do not divide by either a small
\(D_6\)-evaluation or a possibly small coupling.
On a strict negative triple rectangle
\(l\in[l_0,l_1],r\in[r_0,r_1]\), with
\(l_1<r_0\) in the same open pole gap, let
\(R=D_5/D_6\). Then \(R\) is strictly decreasing
and the exact coupling magnitude is
\(\delta=-\kappa=(r-l)/(R(l)-R(r))\).
Hence a rational enclosure is
\[
 \frac{r_0-l_1}{R(l_0)-R(r_1)}
 \le \delta\le
 \frac{r_1-l_0}{R(l_1)-R(r_0)}.
\]
The two literal-anchor residuals can therefore be
tested directly during the secondary replay, including
the reflected orientation (which changes the sign of
\(\tau\), but not \(\kappa\)). If the strict gap guard
does not hold, retain the original screen.

The first 1,231 inconclusive gap-three boxes were
excluded by the earlier corner refinement in 3,723
boxes, and the next 858 in 20,146 boxes. Further
base and supplementary replays are in progress.
The augmented literal-anchor test has passed a small
exact replay of five previously inconclusive boxes.

#### Completion of bounded-gap three

The full gap-three base cover terminated at 234,617
visited boxes, with 6,964 inconclusive boxes
(14,265 allocation entries), 76 delegated pole-tail
boxes and no pending boxes. The inconclusive log was
replayed in three consecutive batches:
\[
 \begin{array}{c|r|r}
 \text{batch}&\text{logged boxes}&\text{refined boxes}\\
 1&1231&3723\\
 2&858&20146\\
 3&4875&37055
 \end{array}
\]
Each refinement terminated with zero unresolved
allocations; the concatenation of the three input
batches was verified byte-for-byte against all
6,964 `LEFT` records of the full base log. The
earlier exact small-rectangle tail proof covers
the 76 delegated boxes. This closes bounded gap
three for both clock reflections in the remaining
pure-forward placement.

#### Divided literal-anchor residual

For the positive-coupling cover, an interval box
may approach the collision of the proper complete
label \(a\) with the literal complete label \(1\).
The forward correction equality at that pair
contains a removable factor \(a-1\). Put
\(h=a-1\), \(b=1-s_1\), \(c=1-s_2\).
Because \(F'=60G\), the change of variable
\(Z=1+h v\) gives the exact polynomial
\[
 \frac{F(a)-F(1)}{a-1}
 =h^2\bigl(-20bc-5h(2b+2c+bc)
                  -3h^2(2+b+c)-2h^3\bigr).
\]
Thus the additional necessary residual is
\[
 D_6(1)\frac{F(a)-F(1)}{a-1}
 -F(1)\frac{D_6(a)-D_6(1)}{a-1}=0 .
\]
Evaluate both quotients as polynomials, not
as interval divisions. The second is obtained
directly from the Taylor coefficients of \(D_6\)
at one. Actual proper and literal clocks are
distinct, so the cancellation is justified even
if the enclosing box contains the collision.

Both polynomial formulas were independently
checked by exact symbolic arithmetic. The secondary
positive replay
`tools/rk_terminal_left_positive_refine.py <full-log>`
uses the original positive corner root enclosures,
literal-pair correction equations (with the coupling
interval of each box) and this divided residual.
The negative triple supplementary runner also uses
the divided residual whenever its strict gap guard
permits the literal-anchor test. The first five
previously inconclusive positive boxes were
excluded without further bisection.

#### Primitive scales are determined after the scalar pair reconstruction

In the two-nonpure inventories the primitive equations
can be reduced to two anchored rank-one tests. In
particular the two square corrections and the mixed
primitive coefficients need not remain independent
unknowns in a scalar-model search.

Suppose the scalar/cubic pairs and their common
polynomial laws have been reconstructed:
\(g,h,p_0,q_0,\Sigma,\Pi,\lambda\) and the clock hulls.
The product and norm quotients
\[
 \omega=\frac{gh-\Pi p_0q_0}{P_S},\qquad
 U=\frac{g^2+\Sigma gp_0+\Pi p_0^2}{P_SD_L}
\]
are then determined by polynomial division; these
quotients must be exact. In this orientation the
actual overlap law previously gave
\(\omega(x)U(x)\ne0\) and
\(\mu\omega(x)+(\nu/c)U(x)=0\).

Define the two polynomials
\[
 \begin{aligned}
 R_0&=-(X-x)D_LP_L(h+\Sigma q_0),\\
 K_0&=\omega(x)D_RP_R(g+\Sigma p_0)
              -U(x)(X-y)H .
 \end{aligned}
\]
The original decoupled formulas, with the overlap
identity substituted, are precisely
\[
 JG=cR_0+\alpha\Pi,\qquad
 J^*H=sK_0+\beta\Pi,qquad
 s=\frac{\nu}{c\lambda\omega(x)}\ne0 .
\]
In particular no rootwise inverse of either cubic
coefficient is needed in these formulas.

Since \(JG(0)=J^*H(1)=0\) and \(\Pi\) is nonzero
at both endpoints, the square corrections are
forced to be
\[
         \alpha=-cR_0(0)/\Pi(0),\qquad
         \beta=-sK_0(1)/\Pi(1).
\]
Eliminate them by the endpoint projections
\[
 \begin{aligned}
 \widetilde R&=\Pi(0)R_0-R_0(0)\Pi,\\
 \widetilde K&=\Pi(1)K_0-K_0(1)\Pi .
 \end{aligned}
\]
The necessary and sufficient conditions for the
decoupled primitive equations and the overlap
coefficient identity at this scalar level are now
that each pair
\[
       (JG,\widetilde R),\qquad
       (J^*H,\widetilde K)
\]
consist of nonzero proportional polynomials.
The models are nonzero by the actual fifth-rank
conditions, so the projected polynomials cannot be
zero. The tests are elementary rank-one coefficient
conditions. They determine the two nonzero
proportionality constants uniquely. With the
normalizations above these determine \(c,s\),
and then
\[
             \mu=-\lambda s U(x),\qquad
             \nu=c\lambda s\omega(x)
\]
as well as the two displayed square corrections.

This reconstruction includes the derivative anchors:
since \(G(0)=H(1)=0\), the two projected polynomials
must themselves have derivative zero at their
respective endpoints. Equivalently
\[
 \Pi(0)R_0'(0)-R_0(0)\Pi'(0)=0,\qquad
 \Pi(1)K_0'(1)-K_0(1)\Pi'(1)=0.
\]
These are inexpensive scalar tests before the full
coefficient proportionalities.

Together with the coprime congruence reconstruction
of the opposite scalar fifth, the two endpoint
projections eliminate all independent primitive
scale and square-correction parameters from this
part of the mixed search. The clocks, cubic pair
laws, actual rooted moment identities and chronology
still require verification. This is a scalar
reconstruction equivalence, not a tableau existence
criterion.

#### Affine norm-quotient reconstruction and square test

Fix the hulls, coprime nonzero residual coefficients \(p_0,q_0\),
pair scale \(\lambda\ne0\), and square-pool polynomial \(\Pi\).
For norm quotients \(U,V\), put \(a=D_LU,\ b=D_RV\). Then
\[
 T=\frac{\lambda^2P_S-aq_0^2-bp_0^2}{p_0q_0}
   =2\omega+\lambda\Sigma .
\]
The exact division and degree bound \(\deg T\le3\) can be
imposed linearly. Define the remainders
\[
 U_0=\operatorname{rem}_{p_0}(\lambda^2P_S(D_Lq_0^2)^{-1}),
 \quad V_0=\operatorname{rem}_{q_0}(\lambda^2P_S(D_Rp_0^2)^{-1}).
\]
The inverses exist by the preceding coprimality results;
a constant modulus has zero remainder.
All candidates satisfying the division and norm degree bounds are
\[
 U=U_0+p_0E,\quad V=V_0+q_0F,\quad
 \deg E\le3-m,\quad\deg F\le2-n,
\]
where \(m=\deg p_0,\ n=\deg q_0\). In particular
\[
 T=T_0-D_Lq_0E-D_Rp_0F,\qquad
 T_0=\frac{\lambda^2P_S-D_LU_0q_0^2-D_RV_0p_0^2}{p_0q_0}.
\]
Put \(d_p=2-\ell-m,\ d_q=2-r-n\). At least one is zero.
The three terms have degree bounds
\(3+d_p+d_q,\ 3+d_p-d_q,\ 3+d_q-d_p\), since
\(\deg D_L=r-\ell,\ \deg D_R=1-r+\ell\).
If \(d_p>0\), the top \(d_p\) coefficients of \(E\) are
successively fixed by \(\deg T\le3\), with nonzero leading
coefficient of \(D_Lq_0\); if \(d_q>0\) the same holds for \(F\).
Thus the affine space before nonlinear tests has dimension
\(3+\ell+r\) (exact rational coefficient ranks checked for all 15
permitted degree patterns). This is not the tableau dimension.

The residual norm product law is precisely the square test
\[
 \lambda^2\Sigma^2=T^2-4ab+4\lambda^2\Pi.
\]
There are at most two polynomial choices of \(\Sigma\); for each,
\[
 \omega=(T-\lambda\Sigma)/2,\quad
 g=(\omega p_0+aq_0)/\lambda,\quad
 h=(\omega q_0+bp_0)/\lambda .
\]
By substitution these satisfy all four scalar pair and norm laws
\[
 \begin{aligned}
 gq_0+hp_0+\Sigma p_0q_0&=\lambda P_S,\\
 gh-\Pi p_0q_0&=P_S\omega,\\
 g^2+\Sigma gp_0+\Pi p_0^2&=P_Sa,\\
 h^2+\Sigma hq_0+\Pi q_0^2&=P_Sb.
 \end{aligned}
\]
All four identities were checked symbolically. The two signs,
if distinct, shift the scalars by the corresponding cubic
coefficients and must be tested separately in the primitive
equations. With the prior anchored projections, this removes
independent scalar fifths, cubic sum and primitive scales from
the norm-quotient search. All nonvanishing, degree and actual
chronological conditions still apply.

#### Forward primitive as an injective linear pencil

Alternatively, for fixed hulls, cubic coefficients and
\(\lambda\), consider the possible nonzero forward scales \(c\).
Let \(\mathcal V\) be the space of polynomials \(f\) of degree
at most six with \(f(0)=f'(0)=0\) and \(P_L\mid f'\).
The decoupled primitive equation for \(f=JG\) is
\[
 (M_0-cM_1)(f,\alpha)=cv,\qquad
 \begin{aligned}
 M_0(f,\alpha)&=p_0(f-\alpha\Pi),\\
 M_1(f,\alpha)&=(X-x)D_Lq_0 f',\\
 v&=-\lambda(X-x)D_LP_LP_S.
 \end{aligned}
\]
The map \(M_0\) on \(\mathcal V\oplus\mathbb R\) is injective
by evaluation at zero, since \(\Pi(0)\ne0\).
Its domain dimension is \(d=7-\deg\operatorname{lcm}(X,P_L)\le6\).
Every consistent nonzero \(c\) annihilates all \((d+1)\)-minors
of \([M_0-cM_1\mid v]\), each of degree at most \(d\).
If any minor is nonzero as a polynomial, this yields at most
\(d\) candidate real scales, each tested in the original system.

The alternative (all minors identically zero) can be decided
without expanding symbolic determinants. Attempt the unique
successive membership solves
\[
 M_0 z_0=v,\quad M_0 z_{j+1}=M_1z_j .
\]
If a solve fails, the augmented pencil has a nonzero maximal
minor: a square minor of \(M_0\) is invertible at zero, so the
corresponding rows have a unique formal series solution of
\((M_0-cM_1)z=v\), with exactly these series coefficients.
Failure of a coefficient proves generic inconsistency.
If a linear dependence occurs first, the preceding independent
vectors span an invariant subspace for \(M_0^{-1}M_1\),
with a rational generic solution obtained from
\(I-cM_0^{-1}M_1\) on that span. This decides between the two
alternatives in at most \(d+1\) membership tests. Singular
exceptional values of \(c\) are tested directly. Exact rational
toy pencils verified immediate failure, delayed failure, and
invariance.

#### Endpoint and degree restrictions on generic scales

First membership requires \(p_0\mid v\). If so, put
\(H_0=v/p_0\); the unique possible anchored component is
\[
 f_0=H_0-H_0(0)\Pi/\Pi(0).
\]
The linear test consists of its degree bound and
\(\Pi(0)H_0'(a)-H_0(0)\Pi'(a)=0\) at \(a=0\) and each
root \(a\) of \(P_L\). In particular:

* If \(d_p>0\), \(\deg v=8-\ell>6+\deg p_0\);
  first membership fails.
* If \(p_0(0)\ne0\) and zero belongs to the forcing hull,
  \(H_0\) has a simple zero there, violating \(f_0'(0)=0\).
* If \(p_0(0)q_0(0)\ne0\), let \(Q=(X-x)D_Lq_0\).
  Subsequent components satisfy
  \(f_{j+1}-\alpha_{j+1}\Pi=(Q/p_0)f_j'\).
  Evaluation at zero gives \(\alpha_{j+1}=0\).
  The initial \(f_0\ne0\): otherwise \(v\) is a multiple of
  \(p_0\Pi\), impossible because \(v\) has at least \(8-r\ge6\)
  distinct clock roots where \(\Pi\ne0\), but \(\deg p_0\le2\).
  The regular nonzero factor \(Q/p_0\) at zero lowers
  vanishing multiplicity by one at each nonzero iteration,
  forcing failure within five steps.

Thus generic scale freedom requires full-degree \(p_0\) and
exactly one of \(p_0,q_0\) vanishing at zero.

**Case \(p_0(0)\ne0,\ q_0(0)=0\).**
Subsequent corrections again vanish, and the operator is
\(Lf=(Q/p_0)f'\). A double zero of \(q_0\) strictly increases
the origin multiplicity each iteration; a degree-deficient
\(q_0\) strictly decreases degree. Both preclude indefinite
continuation in the anchored space. Otherwise \(q_0\) is
full-degree with a simple zero at zero,
\(\deg Q=\deg p_0+1\). On an invariant subspace the
degree-echelon matrix of \(L\) is triangular with distinct
diagonals \(nk\), where \(k=\operatorname{lc}(Q)/
\operatorname{lc}(p_0)\) and \(2\le n\le6\).
Every invariant subspace is therefore spanned by eigenpolynomials
among the five candidates
\[
                   u_n'/u_n=n k p_0/Q.
\]
Each exists up to scale precisely when the reduced rational
function has positive integral simple-pole residues and no
polynomial part, and the resulting polynomial meets the anchor
and \(P_L\mid u_n'\). The sum of these invariant lines is the
maximal invariant subspace. Generic scale freedom is equivalent
to the first two memberships succeeding and \(f_1=Lf_0\)
belonging to this span; this handles repeated nonzero poles
after reduction.

**Case \(p_0(0)=0\).**
The squarefree product \(v\) forces \(p_0\) squarefree, with
all roots among its labels outside \(D_L\) by coprimality.
Up to scale it is \(X\) for \(\ell=1\) or \(X(X-z)\) for
\(\ell=0\), with \(z\ne0\) an allowed hull label; \(\ell=2\)
is impossible. With \(H_0(0)\ne0\), the first anchor equation
becomes the clock-only condition
\[
             \sum_{H_0(z)=0}1/z=-\Pi'(0)/\Pi(0)=27.
\]
Complete-left anchor tests remain as above.
For second membership, coprimality with \(q_0\) requires
\(p_0\mid (X-x)D_L f_0'\) independent of \(q_0\).
At an optional second split root \(z\ne0,x\), this gives
\(f_0'(z)=0\) (automatic for a complete-left root).
Define \(K_0=(X-x)D_L f_0'/p_0\) if exact. Then
\[
 f_1=q_0K_0-q_0(0)K_0(0)\Pi/\Pi(0).
\]
Its degree and derivative-anchor requirements are linear in
the coefficients of \(q_0\). In particular
\[
 K_0(0)q_0'(0)+
 (K_0'(0)-\Pi'(0)K_0(0)/\Pi(0))q_0(0)=0 .
\]
If \(K_0(0)\ne0\), normalize \(q_0(0)=1\) by independent
opposite scaling; the slope is fixed, leaving at most one
candidate for \(r\ge1\), and at most one affine parameter for
\(r=0\). Otherwise \(K_0'(0)=0\) is required, equivalent to
origin multiplicity at least four for \(f_0\), since \(p_0\)
has a simple zero there. Together with the first membership,
this means the normalized first three derivatives of \(H_0\)
and \(\Pi\) agree. In reciprocal moments, additionally
\[
          \sum_{H_0(z)=0}1/z^2=279,\quad
          \sum_{H_0(z)=0}1/z^3=3933.
\]
The shifted Jacobi normalized derivatives \(-27,450,-4950\)
and these power sums were verified by exact differentiation.

These are reductions of the two-nonpure scalar search, with no
claim of a chart closure. The square condition, the remaining
memberships if relevant, actual primitive equations, moment
identities and chronology must still be imposed.

#### Completion of bounded-gap two

The full terminal-left gap-two cover
(\(\texttt{triple 30 2}\) in
\(\texttt{check-dirk14-pure-forward-terminal-left-rank.py}\))
terminated after 546,479 visited boxes, with
10,068 inconclusive boxes carrying 33,714 allocation
entries and 83 boxes delegated to the previously
excluded small pole rectangle. The checkpoint
stack is empty.

The base log contains 10,172 inconclusive records,
of which 10,068 are distinct: 104 duplicates were
written while resuming interrupted checkpoints.
The supplementary replay covers the entire log,
including these duplicates. In particular the
five consecutive input batches (the fourth split
into fourteen subbatches for runtime) concatenate
byte-for-byte to the full inconclusive log.
The exact secondary corner/refinement covers were:
\[
 \begin{array}{c|r|r}
 \text{batch}&\text{logged records}&\text{refined boxes}\\
 1&51&331\\
 2&621&729\\
 3&2617&14099\\
 4&6832&41454\\
 5&51&151\\ \hline
 \text{total}&10172&56764
 \end{array}
\]
Every subbatch terminated with zero unresolved
allocations using
\(\texttt{rk_negative_triple_corner.py 2}\).
The SHA-256 of the concatenated input log is
\(\texttt{702f61aae79b7affac571b71f6f55c52655e301af951e6532c9e077445ea71f2}\);
the SHA-256 of its sorted distinct lines is
\(\texttt{ab53c5fe2193aa169f3429145ff1cd6aea0e401bcb2977d72dcc063879377adc}\).
The earlier 11,805-box tail proof covers the 83
delegated rectangles. Thus all three bounded-gap
triple covers in the remaining pure-forward
placement are closed, for both reflections.
Positive-coupling and projective covers remain
in progress. This is still a scoped exact
interval exclusion, not a global DIRK stage
bound or a Lean certificate.

#### Completion of the bounded positive-coupling cover

In this same terminal-left placement,
\(\texttt{check-dirk14-pure-forward-terminal-left-rank.py wide8 30}\)
completed the full rectangle
\(|\tau|\le8,\ 0<\kappa\le8\), including the
zero-coupling edge for interval evaluation and both
clock reflections. The base cover visited 734,219
boxes, leaving 6,767 inconclusive boxes with 10,471
allocation entries and an empty checkpoint stack.
The 6,767 inconclusive lines are distinct; the nine
supplementary input batches concatenate byte-for-byte
to this log (SHA-256
\(\texttt{40b04ccbe01a74d9acdea38c66f931ff70c20be8b712d2404f984e4d662482d9}\)).
All were excluded by the positive corner refinement:
\[
 \begin{array}{c|r|r}
 \text{batch}&\text{logged boxes}&\text{refined boxes}\\
 1&1068&15784\\
 2&1041&11967\\
 3&90&578\\
 4&422&2670\\
 5&1272&9710\\
 6&1177&6905\\
 7&8&54\\
 8&521&3381\\
 9&1168&4028\\ \hline
 \text{total}&6767&55077
 \end{array}
\]
Every batch of
\(\texttt{rk_terminal_left_positive_refine.py}\) terminated
with zero unresolved allocations. The positive-coupling
projective exterior and the remaining negative projective
region still require their complete covers. This result
does not change the unrestricted stage-count interval.

The positive-coupling projective exterior (mode \`combined\`,
depth 30 of \`check-dirk14-pure-forward-terminal-left-rank.py\`)
completed after 199,093 visited boxes, with zero unresolved
boxes or allocations and an empty checkpoint stack. This closes
the positive pure-forward terminal-left orientation within the
stated chart hypotheses, not unrestricted DIRK14.

#### Completion of the negative projective cover

The remaining negative projective domain is closed as well.
The replay `tools/rk_negative_projective_parallel.py` uses
the actual terminal-left screen with 1,260 allocations.
It partitions the rectangle \([0,1]\times[0,7/6]\)
into 512 exact dyadic cells at depth nine, retains every
allocation in each initial cell, and uses the same interval
screen and depth-30 limit as the unpartitioned cover.
Both clock reflections are included.

The final incomplete parent cell (index 511) was repartitioned
by `tools/rk_negative_projective_finish.py` into 29 shards at
depth 14, retaining all surviving allocations from each
frozen stack entry. Its shard 17 in turn required 21 shards
at depth 18. The frozen stack seed partitions were
recomputed exactly and matched both stored manifests.
All 21 nested shards completed after 16,453 additional visits,
giving 26,693 visits in shard 17 including its frozen prefix.
All 29 outer shards then completed with 53,357 visits including
the nested shard; the merged cell 511 had 145,005 visits.
The full 512-cell cover therefore records **373,640 visited
boxes, zero unresolved boxes and zero unresolved allocations**.
These totals count merged descendants only once. All final
stack files are empty and there are no inconclusive log files.

The 6.7 kB [compressed checkpoint](dirk14-terminal-left-negative-checkpoint.json.gz)
preserves every final state, frozen stack, and merge manifest
for reproducibility. It is a record of the completed exact
interval computation, not an independent proof certificate.
A fresh replay can use the parallel runner with a new
checkpoint directory; subdivision of any remaining stack
can use the finish runner without altering the screen.
The recorded input fingerprint is
`ba199d82039deab22831fc2e4a73a808837f1b93fdefbff6ad1f05476cb49d10`.

Together with the previously completed bounded covers and
positive exterior, this excludes the split-origin terminal-left
placement. The other two pure-forward placements were
excluded above. Hence the **pure-forward branch of this
one-row repeated-middle chart is entirely excluded** under
the stated nine-clock, exact-eight-zero-diagonal and
rank-zero hypotheses. The mixed branch and other rank
configurations remain separate; the unrestricted real
DIRK14 interval remains 20–21 stages. No new Lean
certification is claimed.

#### Exact scalar implementation

The shared helper \(\texttt{tools/rk_mixed_scalar_core.py}\)
implements the opposite scalar CRT reconstruction, exact pair
quotients, affine norm reconstruction, real polynomial square
roots and forward primitive pencils in a common exact real
algebraic coefficient field. A polynomial is a real polynomial
square precisely when its squarefree factor multiplicities are
even and its leading scalar is positive; the square root may
require one real quadratic extension, retained exactly. An
unresolved sign raises an error rather than discarding a branch.
The pencil uses exact field row reduction and polynomial-ring
determinants. Its self-tests include nonmonic factors, shared
split roots, exceptional affine families, over-degree rejection,
irrational clocks and scales, negative and odd-factor square
rejection, and the exceptional scale \(1/\sqrt{2}\).
This kernel is not a certificate of a variable-clock chart.

For a non-generic pencil, the number of symbolic minors can be
reduced from \(\binom{m}{d+1}\) to \(m-d\), where \(m\) is the number
of coefficient rows. Select \(d\) independent rows of \(M_0\).
Their square pencil block has nonzero determinant at zero, hence
is invertible over the rational function field. Generic consistency
is equivalent to vanishing of the augmented determinant for every
one of the other rows together with the selected block. At any
actual consistent scale these same determinants vanish, even when
the square block is singular. Thus their gcd supplies a finite
candidate polynomial; no consistency is assumed at its roots.

The helper \(\texttt{finite_pencil_scales}\) now implements this
alternative. For algebraic coefficient fields, lift the candidate
polynomial by its field norm to a rational polynomial, isolate its
real roots, then evaluate the actual augmented pencil over the
enlarged exact number field. This rejects conjugate and singular
spurious roots rather than estimating their residuals. At every
consistent nonzero real scale the helper returns a particular
solution and a kernel basis, so even rank loss at a singular scale
causes no information loss. Tests include an irrational scale
whose conjugate fails, a singular consistent scale with a free
parameter, a constant obstruction, and the separate generic case.
The existing all-minors gcd interface remains available.

In fact, if the first failed Krylov membership has index \(k\)
(starting at zero), there are at most \(d-k\) candidate nonzero
scales, rather than \(d\). Solve formally on the chosen independent
rows. Their determinant is a unit in the power series ring at
zero. Every remaining-row residual has its first \(k\) coefficients
zero, and at least one residual has nonzero coefficient at degree
\(k\), precisely because the next full membership fails. Clearing
the square determinant does not change that valuation. The gcd
of the anchored determinants therefore has valuation exactly
\(k\); all maximal minors have valuation at least \(k\) by the
same elimination over the power series ring, so their gcd has
the same valuation. Remove the factor \(c^k\), since the primitive
scale is nonzero. The remaining polynomial has degree at most
\(d-k\). In particular a failure only at step \(d\) rules out
every nonzero scale without any root isolation. The executable
checks the valuation in both minor modes and removes this known
factor before enumerating scales.

The generic case also has a compact exact parametrization. Let
\(z_0,\ldots,z_{k-1}\) be the independent membership vectors just
before the first dependence, and let \(V\) be their column
matrix. There is a \(k\times k\) matrix \(T\) whose first \(k-1\)
columns are the successive coordinate vectors and whose last
column is the dependence coefficient vector, satisfying
\(M_1V=M_0VT\). Since \(v=M_0Ve_1\), the actual primitive equation
has solution
\[
             (f,\alpha)=cV(I-cT)^{-1}e_1 .
\]
The degree of its denominator is at most \(k\), not the full
domain dimension \(d\). For \(k=0\) the particular solution is
zero. The chosen \(d\)-row anchor determinant identifies every
possible nonzero singular scale; away from its roots the
particular solution is unique. At its real roots evaluate the
full pencil directly, including those where the smaller
denominator did not vanish, as new kernel directions can appear
there. The helper \(\texttt{generic_pencil_family}\) returns
this rational family and the exceptional affine solutions (or
inconsistency). Exact fixtures distinguish a singular
inconsistent scale, a new free direction at a different scale,
a two-dimensional orbit and the zero orbit. Together with the
finite alternative this solves the single fixed-coefficient
primitive pencil over real algebraic fields, not the coupled
variable-clock hull problem.
