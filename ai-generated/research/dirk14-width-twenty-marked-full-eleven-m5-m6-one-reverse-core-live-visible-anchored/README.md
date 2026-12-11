# Both later full-eleven doubles with one reverse core: live-pool visible cubic and anchored quartic

**Scoped theorem.** Consider a real ordinary lower triangular twenty-stage Runge–Kutta tableau of order fourteen with original rank tuple
\[
 (e_6,e_7,e_8,e_9,e_{10},e_{11})
 \in\{(13,15,16,18,19,20),(13,15,17,18,19,20)\},
\]
respectively the \(M_5\) and \(M_6\) doubles. Assume the true reverse invariant core \(U_r\) has dimension one and the escaping reverse head \(q\) has a nonzero numerical pool. Then:

* Both tuples exclude forward invariant dimension \(z\ge4\), for either relation of the true reflected cubic \(d\) to \(U_r\).
* If \(d\notin U_r\), the genuine \(F_3\) lies in the forward invariant core \(U_f\); the genuine quartic profile has rank at most one and kernel contained in \(U_f\). In both tuples the visible-cubic non-\(C(2)\), \(z=2\) cell has a true original stage of clock zero where all positive-grade rooted weights through grade eight vanish.
* In \(M_5\), if \(d\notin U_r\), \(U_f\subset F_4\), and the genuine quartic profile is nonzero, such a true grade-eight zero-model stage is impossible. This excludes the entire \(M_5\) visible-cubic \(z=1\) cell, the visible-cubic non-\(C(2)\) \(z=2\) cell, and the stated full-fourth visible quartic under \(C(2)\) at \(z=2,3\).

The last finite quartic obstruction spends the exact \(M_5\)-double grade-eight clock advance and \(U_r\subset M_5\). We do **not** claim that portion of the exclusion for \(M_6\). The missing-fourth, invisible cubic and other live-pool cases are not dispatched here.

## 1. Exact high bands and weighted clean cardinals

Use the [actual reverse ingress](../dirk14-width-twenty-marked-full-eleven-m5-m6-reverse-ingress/README.md) and the common high forward argument, §1 of the [eight-clock proof](../dirk14-width-twenty-marked-full-eleven-m5-m6-corefree-eight-zero-complete/README.md). Grades are rooted order minus one; \(C=\operatorname{diag}(\mathbf c)\), \(M_j=\operatorname{Ann}E_{13-j}\), and \(M_7^0\) is the terminal-zero part. With \(q\perp U_r\), and \(h\perp U_f\), the genuine high bands are
\[
\begin{gathered}
 M_6=U_r+q\mathcal P_3,\qquad M_7^0=U_r+q\mathcal P_4,\\
 F_6=U_f+h\mathcal P_{5-z},\quad G_7=F_6+CF_6=U_f+h\mathcal P_{6-z},\\
 F_7=G_7+\delta\mathbb R L_7(\mathbf c),\quad
 E_7=\mathcal P_7(\mathbf c)\oplus G_7,\quad
 F_j\subset U_f+h\mathcal P_{j-1-z}\ (j\le6).
\end{gathered}
\tag{1}
\]
Here \(L_7\) is the shifted Legendre polynomial normalized at one and \(\delta\in\{0,1\}\). The literal terminal is \(c_s=1,\ b_s\ne0,\ A\mathbf e_s=0,\ \mathbf e_s\in E_7\setminus E_6\); \(F_6,G_7,U_r,q\) are terminal-zero. The actual scalar band gives the signed \(q\)-moments through scalar degree ten by \(q\mathcal P_3\subset M_6\). Thus at least twelve distinct numerical \(q\)-pools are nonzero. The single reverse-core clock is \(\tau\); at least eleven of those labels differ from \(\tau\).

On every clock fibre the true local \(E_7\)-trace is \(V_x=(U_r|_x)^\perp=\operatorname{span}(1_x,U_f|_x,h_x)\): a local annihilator in \(M_6\) cannot have a cubic head coefficient vanishing at all the other live labels. The local criterion, for a terminal-zero column \(w\) supported at one clock, is
\[
               w\in U_f\iff w\perp U_r,\quad q^{\mathsf T}w=0,
                                                \quad b\odot w\in U_r .
\tag{2}
\]
Necessity follows by true grade-six and ordinary product pairings and the same local comparison in \(M_6\). For sufficiency the first two tests place \(w\) in \(\operatorname{Ann}M_7^0=E_6+\mathbb R\mathbf e_s\). The last test gives zero for its ordinary pairing with \(b(1-c)\mathcal P_6(c)\). The degree-thirteen budget and the positive weighted Gram clear its degree-six scalar part, and the endpoint clears its separate terminal coefficient. Thus \(w\in F_6\), and localization puts it in \(U_f\).

There is a true terminal representation
\[
       \mathbf e_s=H(\mathbf c)+u_s+hS(C),\quad
       \deg H\le7,\quad H(1)=1,\quad \deg S\le6-z,\quad u_s\in U_f.
\tag{3}
\]
The degree-thirteen ordinary pairing gives \(H\perp\mathcal P_5\) for \((1-x)\,dx\). Its degree-six/seven pencil has simple real roots: a nonzero such polynomial needs at least six distinct sign-changing interior roots, by testing with their hull, leaving at most one further simple root. If the tableau has a true zero-clock stage annihilating every positive-grade rooted vector through grade seven, then \(\delta=0\) and \(H(0)=0\) by (1) and (3). In this case \(H=xD\) with \(D=L_7'/56\), by weighted orthogonality with \(x(1-x)\,dx\). The same model origin holds under \(C(2)\), since its literal first row is zero.

A weighted off-core clean is an actual nonterminal axis \(i\) with \(c_i\ne\tau,\ b_i\ne0,\ q_i=0\). It annihilates \(M_7^0\), and every \(F_6,G_7\) value there vanishes from \(bF_6\subset M_6\) and the grade cap. Its degree-six scalar cardinal in \(E_6+\mathbb R\mathbf e_s\) is the reproducing polynomial for the weighted functional \(b_i(1-c_i)\mathcal P_6(c_i)\) by the genuine \((1-x)\)-Gram. It takes value one at \(c_i\). The \(H\)-polynomial vanishes at each such axis, and their clocks are distinct and not one. The quotient \(H(x)/(x-c_i)\) is orthogonal to every degree-six polynomial vanishing at \(c_i\), by the orthogonality of \(H\). Normalizing its value at \(c_i\) therefore gives the same scalar cardinal, \(H_i(x)=H(x)/[(x-c_i)H'(c_i)]\). The clean-to-clean matrix entries are \(JH_j(c_i)+\delta a_j L_7(c_i)\), \(Jp(x)=\int_0^xp(t)\,dt\), by actual scalar advance and \(A\mathbf e_s=0\). These are exactly the premises of §2 of the [adjacent clean-cardinal profile proof](../dirk14-width-twenty-marked-full-eleven-m4-nonzero-reverse-one-core-live-profile-dispatch/README.md), independent of all its lower reverse bands. They give at most two off-core cleans if \(\delta=0\), and at most three otherwise. Three require its degree-seven moving pencil and the checked latest-clean residual of the [moving-mesh calculation](../dirk14-width-twenty-marked-live-nonc2-final-mesh/README.md). With an actual model origin as above, the [fixed proper-cardinal test](../dirk14-width-twenty-marked-live-q-label-cap/README.md) allows at most one proper clean and, additionally, that same actual origin.

## 2. A visible cubic gives a hidden forward third and a rank-one quartic profile

Suppose \(d\notin U_r\), so \(d=u_d+\alpha q,\ \alpha\ne0,\ u_d\in U_r\). Now the actual \(M_4=d\mathcal P_1\), in both doubles. For any \(f\in F_3\), \(df\in M_6\) and \(bf\in M_3=\mathbb R d\); for any \(f\in F_4\), \(df\in M_7^0\) and \(bf\in M_4\). Use entrywise products. More generally for the quartic profile allow any \(f\in F_6\) with \(df\in M_7^0\) and \(bf\in U_r+q\mathcal P_1\). Write
\[
       df=u'+\alpha qP(C),\qquad bf=v'+qT(C),\qquad u',v'\in U_r .
\tag{4}
\]
Then \(f_i=P(c_i)\) at every actual dirty coordinate \(q_i\ne0\) off \(\tau\). The degree caps are \((\deg P,\deg T)\le(3,0)\) for the cubic and \((4,1)\) for the quartic. The ordinary contrast \(bP(C)-qT(C)\) is supported on \(\tau\), the literal terminal, and the off-core weighted cleans. Let \(V(x)\) be the distinct-root hull of one, \(\tau\), and those clean labels, with \(m=\deg V\le5\). Testing the resulting equality \(b(VP)(C)=q(VT)(C)\) against scalar polynomials gives
\[
                   VP\perp\mathcal P_{13-m-j},\qquad
                j=3\ \text{or}\ 4
\tag{5}
\]
for cubic or quartic respectively. Indeed the ordinary degree is at most thirteen and the signed degree at most ten in both. All ordinary vanishings here are genuine order pairings, not positivity of raw weights.

For the cubic, \(m\le4\) forces \(P=0\), since \(VP\) has degree at most seven, is orthogonal through six, and vanishes at one, unlike \(L_7\). If \(m=5\), there are three off-core cleans \(a,b_*,t\) in physical order and \(\tau\ne1\). Then \(VP/(x-1)\) is in the degree-six/seven \((1-x)\)-weighted pencil and shares the clean roots of \(H\), so it is proportional to \(H\) (the consecutive weighted basis has no common root). If nonzero, write \(P_*=H/[(x-a)(x-b_*)(x-t)]\); then \((x-\tau)P\) is proportional to \(P_*\).

Use the literal reverse input
\[
                     (C-\tau I)(I-C)\big(bP(C)-\alpha^{-1}dT(C)\big) .
\tag{6}
\]
It is supported only on those three off-core weighted cleans. Its actual scalar model is a nonzero multiple of \((1-x)P_*\), of grade five; its marked part is a true \(d\mathcal P_2\subset M_5\). In reflected chronological coordinates the genuine primitive error lies in \(M_6\) and the genuine commutator lies in \(M_7^0\), by the two actual grades and \(xJp-J(xp)=J^2p\). Its first nonzero reverse input is at the latest clean \(t\). At that row both errors vanish, and the commutator is minus the squared actual diagonal times the nonzero input. The zero diagonal and zero primitive value thus require \(\int_t^1(1-x)P_*(x)\,dx=0\). This is precisely the nonzero primitive of the pinned moving-mesh calculation; it uses the three clean roots and actual latest-clean residual from §1. Contradiction. Thus every cubic profile is zero.

For \(P=0\) at either grade or in the more general quartic admissibility class, the actual \(f\) vanishes off \(\tau\) on every dirty coordinate. Its ordinary head polynomial is zero by those labels, and its localized ordinary products are in \(U_r\); for \(F_3\) specifically \(bf=0\), since \(M_3\cap U_r=0\). Also \(df\) is supported only at \(\tau\) and its high-band comparison puts \(df\in U_r\). Its local signed pairings with \(q\) vanish off \(\tau\) and also at \(\tau\) by the total \(q\)-pairing on \(F_6\); its local \(U_r\)-pairing is zero by (1). Applying (2) fibre by fibre gives \(f\in U_f\), in particular \(F_3\subset U_f\) and \(df\in U_r\) for all \(F_3\).

For quartic profiles use the exact rank-one argument in §3 of the [adjacent profile proof](../dirk14-width-twenty-marked-full-eleven-m4-nonzero-reverse-one-core-live-profile-dispatch/README.md). Its prerequisites are exactly (4), (5) and the genuine weighted clean cardinals. In detail:
* If \(m\le3\), \(P=0\) by the same scalar Gram at one. If \(m=4\) and there are two cleans, the weighted pencil forces \((x-a)(x-b_*)(x-\tau)P\) proportional to \(H\). With an actual model origin, a nonzero profile therefore requires two cleans (the actual origin and proper \(r\)), with \(\tau\) another distinct proper root of \(D\); it is proportional to \(D/[(x-r)(x-\tau)]\).
* With three cleans and \(\tau=1\), \(P\) is proportional to \(P_*\). Applying \(C-I\) to the actual contrast \(bP-\alpha^{-1}dT\) removes the terminal and gives the same grade-five reverse integral contradiction as (6).
* With three cleans and \(\tau\ne1\), \((x-\tau)P=P_*A_1\) with \(A_1\) affine. Indeed division by \(H\) leaves a remainder in the weighted degree-five/six pencil, vanishing at the three clean roots. The degree-five/six ratio there is affine with nonzero slope by the consecutive recurrence, so the remainder is zero. If \(\tau\) is not an \(H\)-root, \(A_1\) must be proportional to \(x-\tau\). Otherwise any nonzero \(P\) with \(P(1)=0\) has \(A_1\) proportional to \(x-1\); multiplication of the true contrast \(bP-\alpha^{-1}dT\) by \(C-\tau I\) (no second scalar factor) gives the same grade-five reverse integral contradiction. Thus evaluation at one is injective on profiles, giving rank at most one.

This proof uses no \(U_r\subset M_4\); the true marked terms of the reverse contrasts are clock multiples of \(d\). Also a clock-local member of \(U_f\) that belongs to \(F_4\) has zero profile by (4) and all the other off-core dirty labels. In particular when \(U_f\subset F_4\), all its vectors have zero profile.

## 3. Neither later double has a live forward invariant rank four or more

This does not require visibility of \(d\). The high forward three-detector argument and rank-five elimination in §1 of the common eight-clock proof apply before its pool/rank premises; they give \(z\le4\). At \(z=4\), the genuine caps are \(F_4\subset U_f,\ F_5\subset U_f+\mathbb Rh\). An invariant \(F_4\) gains at least two at \(F_5\) by its actual outgoing two-detector. If non-\(C(2)\) then \(f_4\ge3\), so \(f_4=3\); either \(f_5=5\), or a noninvariant \(F_4\) advances by clock to fill \(U_f\) at the fifth. Thus \(U_f\subset F_5\). This full refund is impossible for either stage order by the full-affine part of §3 of the [two-reverse-core live ingress](../dirk14-width-twenty-marked-full-eleven-m6-two-reverse-core-live-profile-dispatch/README.md). It needs only the actual forward \(z=4\) bands, preserved scalar moments, and causal pair compression: the omitted advance is in \(F_6\), giving affine scalar errors through five and quadratic errors plus the possible scalar \(L_7\) line through six. The marked \(h,Ch\) are genuinely in \(F_6\). These premises hold directly from (1).

Now only \(C(2)\) and missing \(U_f\subset F_5\) remain, with \(f_4=2\) and \(\dim(U_f\cap F_5)=3\) by the same true invariant/noninvariant fourth gain. Project on the actual local \(V_x\) and along \(U_f\) by earliest pivots, reinsert inside \(V_x\), and use the actual triangular matrix \(QAI\), where \(QI=I_{\rm ret}\) and \((I_{\rm orig}-IQ)V\subset U_f\). The maps are causal and same-clock because each local selection and reconstruction uses the earliest independent evaluations. The resulting local pairs \((\beta,g)=(Q1,Qh)\) are independent, at most two per clock. The literal C(2) first zero survives with base one and head zero. The literal terminal survives as a separate axis with zero column \((A\mathbf e_s=0)\). The normalized \(H=xD\) and genuine degree-two terminal head card, scalar degree-six quadratic errors, and both marked quadratic laws hold just as in §3 of that same live ingress: \(AU_f\subset F_7\); the leading quadratic omitted coefficient kills \(F_5\cap U_f\), giving one homogeneous cut on degree-five scalar inputs for the affine error. Every one of the **at least twelve** nonzero numerical original \(q\)-pools comes from a nonterminal base-live label in this quotient: \(q\) kills \(U_f\) and \(q_s=0\), so its local unit pairing persists. Of the fifteen retained coordinates, fourteen are nonterminal and at least twelve of them are distinct base-live labels, limiting nonterminal extras to two just as in that proof. Thus its fixed anchored rank-four numerical exclusion applies with exactly the same budgets, including any hidden local-direction refund, and at least six proper debuts before the literal terminal. It never uses the old reverse rank at the numerical endpoint. This excludes \(z=4\).

## 4. A grade-eight origin in the non-C(2) visible rank-two case

Suppose \(d\notin U_r,\ z=2\) and \(C(2)\) fails, in either later double. Now \(F_3=U_f,\ f_4=3\) by the cubic hiding, the quartic rank cap, and strict pure growth. A nonzero-profile \(f\in F_4\) can be made \(f=hR(C)\), \(\deg R\le1\), by subtracting its true \(U_f\) part. The dimensions give \(f_5=4\) or five. If five, \(F_5=U_f+h\mathcal P_2\) is noninvariant by its outgoing detector, hence \(E_6=E_5+CE_5\) by the one pure gain. Then both \(h\) and \(Ch\) are admissible in (4): the true \(d\)-pair on their products with \(E_5+CE_5\) costs at most ten by \(h,Ch,C^2h\in F_5\). The ordinary \(M_5\subset U_r+q\mathcal P_2\) comparison on those same three shifts makes \(bh\) have constant head polynomial and \(bCh\) affine. Both satisfy its quartic profile hypotheses. Their profiles are nonzero and of the form \(P_h,xP_h\) on the many off-core dirty labels, so are independent by polynomial comparison. This contradicts §2. Therefore \(F_5=U_f+f\mathcal P_1\) and \(f_5=4\).

Since \(F_3=U_f\) is localized, its products are genuine local \(F_6\)-vectors and therefore stay in \(U_f\). The product of any two of its columns therefore belongs to it after summing their local products. It is a real coordinatewise algebra with a basis of two disjoint true indicator masks \(m_1,m_2\), each on one clock; interpolate between its distinct nonzero evaluation functionals with zero constant term. They are pointwise ordinarily zero because \(bm_j=0\) by the actual cubic hiding. We show \(h=0\) on both masks, even at the potential pole, without assuming ordinary head invisibility.

Fix a mask at clock \(\rho\). If \(R(\rho)\ne0\), the localized \(m_j f\in F_7\) belongs to \(G_7\) (it is terminal-zero), and then to \(U_f\) by the high head strip. Indeed its head polynomial has degree at most \(6-z\), whereas the genuine noninvariant \(G_7\) has at least \(8-z\) distinct head-support labels; otherwise interpolation would make \(G_7\) invariant. The only \(U_f\) members supported on that mask are its multiples, and \(f\perp U_f\). Thus \(m_j f=0\) and \(m_j h=0\). If \(R(\rho)=0,\ \rho\ne\tau\), then \(dm_j\in U_r\) from §2 makes \(qm_j=0\) off-core. Each coordinate of this ordinary- and signed-zero mask individually satisfies (2), so its restriction of \(h\) is zero by orthogonality to \(U_f\).

The possible exceptional mask is at \(\rho=\tau\) and \(R(\tau)=0\). Here the actual \(f\) is zero on the entire core fibre. We first earn \(P(\tau)\ne0\) for its nonzero quartic profile. The two-clean pencil of §2 has \(P(\tau)\ne0\) by the simple root. The three-clean \(\tau=1\) profile was excluded. With three cleans and \(\tau\ne1\), if \(P(\tau)=0\), \((x-\tau)P=P_*A_1\) forces \(\tau\) to be a root of \(P_*\) and \(A_1\) proportional to \(x-\tau\), so \(P\) is proportional to \(P_*\). On the core fibre the **actual** ordinary product \(bf=dT_1(C)\) for \(F_4\) is zero by \(f=0\) there. Hence the contrast \(bP-dT_1\) is itself zero on that entire fibre, regardless of a raw core multiplier. The factor \(I-C\) now suffices to support it on just the three off-core cleans, with nonzero scalar model proportional to \((1-x)P_*\) of degree five, and mark in \(d\mathcal P_2\). The same literal first-current reverse contradiction of §2 applies. This proves \(P(\tau)\ne0\) without inverting \(R(\tau)\).

Now \(df=0\) on that core fibre, so (4) and \(q\perp U_r\) imply \(q_\tau=0\). The true \(bh\in M_6\) then gives \(bh_\tau\in U_r\). The localized \(h_\tau\) is orthogonal to \(U_r\), kills the local \(q\), and is terminal-zero; (2) puts it in \(U_f\), so \(h_\tau=0\) by orthogonality. This settles all masks.

Since \(h\) is zero on both masks, each mask multiplier sends its true local \(V_\rho\) into \(U_f\) and preserves \(V_\rho\). By real symmetry it preserves \(U_r\), which is thus entirely on one mask or off both. The true \(dm_j\in U_r\) and orthogonality now give \(qm_j=0\) pointwise, including at \(\tau\). Each mask is a raw singleton, or a two-row duplicate with its difference in \(U_r\): any of its locally \(U_r\)-orthogonal columns satisfies (2), hence is a multiple of the indicator. Thus its raw dimension minus its supported reverse rank is one. Its values for true rooted weights through grade seven are constant (through eight in M5), by \(U_r\subset M_6\) (or \(M_5\)).

Delete both whole masks by principal selection, retaining all other physical clocks and base one. The actual scalar moments transfer because the masks are pointwise ordinary-zero. On degree at most three the entire scalar primitive error is in the single projected \(F_4/U_f\) line spanned by the restricted \(f\): the omitted scalar values are constant multiples of the two masks, with true advances in \(F_4\). Thus the unanchored two-debut family \((x-a)(x-b_*)\mathcal P_1\) at the first two distinct nonzero retained labels forces an actual retained zero-clock row before the latter. If none, its two primitive evaluations are independent (five roots counted with multiplicity in degree at most four), but the actual error rank is one. The anchored hull \(x(x-a)(x-b_*)\) then forces the restricted \(f\) zero at every zero in that prefix and constant at the other repeated preceding clock (its constant error multiplier is nonzero).

Take the earliest such physical unmasked zero \(i_0\). At that row the actual unmasked tests on \(1,x\) kill its aggregate taps to the sole possible earlier unmasked nonzero label and its own diagonal. Its aggregate taps to each mask also vanish by \(A m_j\in F_4\) and \(f_{i_0}=0\). The earlier unmasked group has equal unmasked row sums by the scalar law on 1 and equal taps to each mask via \(A m_j\). By induction on rooted trees, its members have equal rooted values through grade eight: an extension uses preceding/current rows of this one group (equal child values by induction) and the genuine equal values on each mask for children of grade at most seven. Rooted products preserve equality. At \(i_0\), the same recursion gives zero for every positive-grade weight through grade eight, using the zero aggregate taps; the unit leaf has value one, as usual. This proves the actual model origin in both later doubles, not a pointwise zero physical matrix row or a reordering.

## 5. M5's paid grade eight restores the full-fourth visible quartic exclusion

Assume \(M_5\), \(d\notin U_r\), \(U_f\subset F_4\), a nonzero \(F_4\) profile, and an actual zero-model row through grade eight (under \(C(2)\) or in §4, for example). Then \(\delta=0,\ H=xD\), and the profile of §2 is, up to rescaling,
\[
                              P(x)=D(x)/[(x-r)(x-\tau)] ,
\tag{7}
\]
where \(r,\tau\) are distinct proper \(D\)-roots and \(r\) is an actual weighted off-core clean. We give the transfers of the [adjacent full-fourth argument](../dirk14-width-twenty-marked-full-eleven-m4-nonzero-reverse-one-core-live-visible-full-fourth-exclusion/README.md) that differ in grade from its original scope.

First **no true E9 equality is used**. In this M5 double, \(\dim E_8=16\), and \(\operatorname{Ann}(E_7+CE_7)=U_r+q\mathcal P_2\) by the genuine \(M_6\) polynomial comparison, so \(E_8=E_7+CE_7\). Multiplying (3) by \(C-I\) reduces degree eight to the scalar \(\mathcal P_7\) strip plus \(U_f+h\mathcal P_{7-z}\), using \(H=xD\) of degree seven with nonzero leading coefficient. Thus
\[
                             E_8=\mathcal P_7(\mathbf c)\oplus U_f
                                                  \oplus h\mathcal P_{7-z}.
\tag{8}
\]
The sum is direct by dimension. Further *numerical clock closures* \(B_{7+j}=E_7+CE_7+\cdots+C^jE_7\) have annihilator \(U_r+q\mathcal P_{3-j}\) for \(j=0,\ldots,4\) (negative cap means zero), by (1) and enough actual labels. Iterating the same scalar reduction gives \(B_{11}=\mathcal P_7(\mathbf c)+U_f+h\mathcal P_{10-z}\), dimension nineteen. Hence at least \(11-z\) distinct labels carry \(h\). This count does not identify \(B_9\) with true \(E_9\).

Comparing \(bh,b C^{5-z}h\in M_6\) on the many actual head labels gives \(bh\in U_r+q\mathcal P_{z-2}\). For any \(w\in F_8\) with true terminal value zero, write its scalar component in (8) as \(P_0\). Its ordinary pairing with degree-five scalar polynomials vanishes by purity. The \(U_f\) component is ordinarily annihilated, and the head component is too in this pairing by the actual degree-\((z-2)+(7-z)+5=10\) signed cap (or no head coefficient when \(z=1\)). Thus \(P_0\perp\mathcal P_5\). The grade-eight origin and true terminal zero give \(P_0(0)=P_0(1)=0\), so \(P_0=0\) in the span of \(L_6,L_7\). These are the needed grade-eight scalar separation facts.

It follows that multiplication by every true \(F_4\) vector preserves every localized part of \(U_f\): its product with a localized \(u\in U_f\subset F_4\) is terminal-zero \(F_8\), and the head coefficient in (8) vanishes at the other at least \(10-z\) head labels, too many for degree \(7-z\). Hence \(U_f\) is a coordinatewise algebra, with a disjoint clock-local indicator basis as above. Choose the profile lift \(f=hR(C)\in F_4\) by subtracting its true \(U_f\) part, whose profile is zero, with \(R\in\mathcal P_{3-z}\). It vanishes on every mask by the just-proved multiplication and \(f\perp U_f\). Off-core, every \(h\)-live raw coordinate is dirty: \(bh\in U_r+q\mathcal P_{z-2}\) would otherwise give \(b_i=0\), so its coordinate axis qualifies by (2) and contradicts \(h\perp U_f\). Thus \(h_iR(c_i)=P(c_i)\) on all off-core heads.

At the core, if \(R(\tau)=0\), (4) and \(P(\tau)\ne0\) from (7) force \(q_\tau=0\). Formula (2) then gives \(h_\tau=0\) as in §4. Otherwise \(h\) vanishes on the masks at \(\tau\), since \(hR=f\) vanishes there and \(R(\tau)\ne0\). Mask multiplication preserves the genuine \(V_\tau\) and hence \(U_r\) by symmetry. **The paid reverse row relation is \(U_r\subset M_5=\operatorname{Ann}E_8\)**, true in this double. Thus it annihilates the literal square \(f^2\in F_8\), not merely a numerical approximation. On the unmasked core block the local trace modulo the one possible reverse relation is spanned by \(1,h\), so there are at most three physical coordinates. If the reverse relation is on that block it kills \(1,h,h^2\), hence a repeated raw dimension is a within-class difference of two equal \(h\)-values: three distinct amplitudes contradict Vandermonde and three equal ones contradict the one-dimensional local annihilator. Otherwise that block has dimension at most two and no additional relation. In all cases any \(U_r\) contribution sums to zero separately on an actual amplitude class.

Every such unmasked nonzero-head class has nonzero \(q\)-pool. If not, every \(q_i\) in it is zero: the only possible extra copy has equal \(q\)-entries by orthogonality to its within-class difference. Then \(bh\in U_r+q\mathcal P_{z-2}\) shows that its ordinary restricted row belongs to \(U_r\) after division by its common nonzero head. The class indicator meets (2) and would be a pure invariant direction disjoint from all masks, impossible. Pooling the true \(df=u'+\alpha qP\) on the class now gives \(R(\tau)h_*=P(\tau)\), exactly restoring the quartic at the exceptional clock.

Subtract the true mask values from \(P(\mathbf c)-f\), calling the resulting grade-four column \(\Theta\) with scalar model \(P\). It is supported on unmasked head-zero rows, which have fixed Lobatto clocks by (3), and \(\Theta_i=P(r)\ne0\) at the actual clean \(r\). Its possible nonzero labels are \(0,r,\tau,1\). Thus the first nonzero physical \(C\Theta\) is at a proper \(a\in\{r,\tau\}\). The genuine grade-seven commutator \(CA-AC-A^2\) on this input is pure by scalar cancellation and zero at that row; first-current evaluation forces its diagonal zero. The genuine grade-six primitive there consequently requires \(J[xP](a)=0\). The [fixed quartic integral check](../dirk14-width-twenty-marked-full-eleven-m4-nonzero-reverse-one-core-live-rankone-visible-complete/README.md), §3, excludes this on every ordered pair of proper \(D\)-roots (product \(1033\bmod1361\)). Its root and denominator guards depend only on (7), not on the older original rank tuple. This is the claimed M5 contradiction.

Under \(C(2)\) the original zero row pays any needed grade-eight origin. At \(z=1,\ d\notin U_r\), cubic hiding implies \(F_3=U_f\), necessarily \(C(2)\); the strict fourth gain forces a nonzero quartic profile and the full inclusion. At non-\(C(2)\), \(z=2\), §4 pays both the actual origin and full inclusion with nonzero quartic. All the exclusions stated at the beginning follow.

## Replay

The direct pins give the common actual ingress, exact fixed and moving primitive gates, and the numerical full-refund/anchored rank-four results. The new proofs are grade-respecting structural deductions and transfers to those checked endpoints. There is no duplicated arithmetic or Lean-native whole-tableau claim.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
