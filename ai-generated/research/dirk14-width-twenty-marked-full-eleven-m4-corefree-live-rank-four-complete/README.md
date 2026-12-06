# M4-double core-free: the complete live forward-rank-four projection

**Scoped theorem.** In the original real ordinary lower triangular width-twenty order-fourteen rank tuple
\[
                  (e_6,e_7,e_8,e_9,e_{10},e_{11})=(13,15,16,17,19,20)
\]
with zero maximal reverse invariant core and \(C(2)\), live numerical \(q\)-pools cannot occur if the maximal forward invariant part \(U\) of \(F_6\) has rank four. This completes the rank-four case, including every literal mask count and genuine zero-base residual multiplicity. The other forward invariant ranks, nonzero reverse cores, and other rank tuples remain separate.

The issue left by the [previous rank-four projection](../dirk14-width-twenty-marked-full-eleven-m4-corefree-live-rank-four-projected-nonzero-base/README.md) was not a fixed-head arithmetic problem: an actual head-only row may intervene in the causal prefix at a new label, preventing one from transferring the old uninterrupted scalar/marked comparisons. We first exclude all such interpositions before the fifth, by an elementary quartic and moment recurrence. Then we prove that the first extra head-only row before the sixth would force three independently known primitive multipliers to share a root. Exact small resultant tests exclude this second interposition. This pays the original uninterrupted sixth-row contradiction without deleting any unmodeled physical tap.

## 1. The genuine bank and its first four base-live debuts

Use the actual projection of the preceding rank-four proof, with retained matrix \(T=\pi AE\), scalar base \(\beta=\pi\mathbf1\), head \(g=\pi h\), and omitted component \(Q=I-E\pi\). In its scope \(F_6=U+h\mathcal P_1,\ F_7=U+h\mathcal P_2,\ \dim U=4\). All nonzero bases normalize to one by diagonal similarity, \(T\) is lower triangular, and the retained scalar and clock multiplication commute with the projections. The literal first zero row remains at clock zero with base one and head zero; the literal terminal is untouched and is last, at clock one. Every actual nonterminal weighted clean is retained unchanged, with zero head.

There are at least thirteen distinct **nonzero numerical \(q\)-pools** from the true scalar moments through eleven (not merely thirteen dirty labels). Since \(q\) kills \(U\) locally, each such pool is the local pairing of \(qE\) with the retained scalar base. It therefore has a base-live dirty coordinate. The weighted cleans and terminal have zero original \(q\)-entries, and remain untouched. Thus at least twelve distinct nonzero dirty base-live clocks exist, independently of how many zero-base residuals or zero-pooled labels occur. In particular the first six distinct nonzero base-live debuts are nonterminal.

The true local \(E_7\)-trace is full, so after projection each local trace is spanned by \(\beta,g\), has at most two rows, and every zero-base residual has nonzero head. Two base-live peers at a label have unequal normalized heads. For the true degree-six scalar and marked inputs the earlier proof pays
\[
       T(\beta p)-\beta Jp\in g\mathcal P_2\quad(\deg p\le6),\qquad
                       Tg,\ T(Cg)\in g\mathcal P_2 ,
\tag{1}
\]
where \(Jp(x)=\int_0^x p(t)\,dt\). This is a statement about the quotient's actual retained linear actions, not a claim of smaller tableau order. When \(U\subset F_5\), the full affine primitive contradiction already applies. Otherwise the actual \(\dim(F_5\cap U)=3\); there is a single homogeneous linear cut on scalar degree at most five, on which the primitive discrepancy is affine times \(g\) and its scalar commutator \((CT-TC-T^2)(\beta p)\) is quadratic times \(g\). Both are the earlier true omission-correction laws. No particular evaluation cut is assumed.

The earlier clean-count, cardinals, and slot ledger give at most two nonterminal weighted cleans \(m\), and all \(m=2\) rank-four cases were excluded. We henceforth have \(m\le1\). For every retained dirty row (including every zero-base residual), the fixed scalar cardinal relations are one of
\[
 \begin{array}{ll}
   gR=\beta xD,&\deg R\le2 \quad(m=0),\\
   gR=\beta D,&\deg R\le1 \quad(\text{sole clean origin}),\\
   gR=\beta xP,&\deg R\le1,\ P=D/(x-r)
                     \quad(\text{sole proper clean }r).
 \end{array}
\tag{2}
\]
Here \(D=L_7'/56=1-27x+225x^2-825x^3+1485x^4-1287x^5+429x^6\), whose six roots are distinct in \((0,1)\); \(r\) is such a root. In the last line the cardinal need not hold at the clean itself, and in the second it need not hold at the literal clean origin. Every zero-base row is outside these actual weighted axes, so (2) indeed holds there even when it shares a numerical clock with a clean.

Let \(t_1,\ldots,t_6\) be the first six distinct nonzero base-live clocks **by retained physical chronology**, before any dilation, and \(V_j\) their monic hull. The [generic fourth-head and diagonal theorem](../dirk14-width-twenty-marked-full-eleven-m4-corefree-live-rank-four-single-residual-cut/README.md#1-generic-quadratic-bank-dead-fourth-obstruction-with-head-only-rows) uses only (1), distinct debuts, and the full local trace above. It proves that the first four are uninterrupted after the literal origin, all four heads are live, and the fourth has nonzero diagonal. In particular no proper clean occurs in that prefix.

On the two-dimensional scalar family \(xV_3\mathcal P_1\), the actual cut kernel has dimension at least one. Its commutator vanishes at all three earlier live heads, and thus identically by the quadratic law. At the fourth, its value is minus the square of the actual nonzero fourth diagonal times its scalar input there. Hence this cut kernel equals the kernel of evaluation at the fourth in that family. In particular
\[
                              f=xV_4
\tag{3}
\]
passes the actual cut. Its commutator is likewise zero. All scalar inputs \(\beta f\) before the distinct fifth vanish, including any interposed repeated base-live label, extra zero, or zero-base residual. At the fifth its nonzero scalar input forces that diagonal to be zero. It follows that the actual numerical outputs of both \(\beta f\) and \(\beta xf\) are zero throughout the prefix through fifth, even with the extra rows still present. The primitive error for \(f\) here is affine times \(g\).

## 2. No extra after the fourth can have an earlier numerical label

We use the first-four divided-difference identity of the [live-fourth interposition proof](../dirk14-width-twenty-marked-c2-live-fourth-no-interposed-dirty/README.md). It is valid in our actual retained prefix: for \(p\in x\mathcal P_5\), compensate by \(g\ell\), \(\ell\) affine, to cancel the first three proper inputs when possible, and apply (1) at the first four. The origin is zero for these inputs. Writing \(g_i=g(t_i)\) for the heads at their respective actual base-live rows, this gives the following exactly through \(k=1,\ldots,6\):
\[
        (1-(k+1)b)M_{k+1}=(k+1)aM_k,\qquad
              M_k=\sum_{i=1}^4\frac{t_i^k}{g_iV_4'(t_i)} .
\tag{4}
\]
The constants \(a,b\) are the actual divided-difference proportionality quantities of that proof, with \(a=\delta-bt_4\), \(\delta\) the actual fourth diagonal. They are not any output weights. Indeed, on the subspace where \(p/g\) is affine on the first three, the third divided difference of \((Jp-\delta p)/g\) on the first four vanishes; extend linearly to a multiple of the second divided difference of \(p/g\) on the first three. Testing \(p=x^k\) gives (4). This also proves the identity after clock dilation, with the physically scaled diagonal.

Take a first extra row after fourth and before fifth. If its clock is zero, its head is nonzero by the local trace and the literal origin. Its scalar value \(p(0)\) is zero independently of whether its base is zero or one. The actual inserted-origin equation for the compensated input above is exactly §2 of the cited interposition proof (only the tap from the fourth and own diagonal remain). Its recurrence, together with (4), excludes the extra zero, without any use of a mesh identity at zero.

Next let the extra row copy one of the four already seen nonzero labels \(v\), and have scalar base \(\beta_*=0\) or \(1\) and head \(g_*\). If the earlier head at that label is \(g_{\mathrm{old}}\ne0\), put \(\theta=g_*/g_{\mathrm{old}}\) and \(\mu=\beta_*-\theta\). The full local trace gives \(\mu\ne0\) in either case. For the same compensated input \(Y=\beta p+g\ell\), equation (1) yields exactly
\[
          Y_*=\mu p(v)+\theta Y_{\rm old},\qquad
          (TY)_*=\mu Jp(v)+\theta (TY)_{\rm old}.
\]
Thus the repeated-proper-row comparison of §3 of the cited interposition proof applies also to a zero-base extra at that label. If the old row is among the first three, its input and output are zero; if fourth, its output is its own diagonal times its input. The extra has only its true fourth tap and diagonal remaining. Dividing by \(\mu\) gives the second divided-difference recurrence of that section. Together with (4) the [dead-fifth hypergeometric calculation](../dirk14-width-twenty-marked-c2-fifth-head-hypergeometric-stop/README.md#1-the-first-four-and-the-dead-fifth-would-force-ordinary-tdt-moments) forces, after dilation by \(v\), the four-node weights proportional to \(t_i/(g_iV_4'(t_i))\) in the scaled variable to have normalized moments \(2/(j+2)\) through degree six. Its algebra does not require the normalized repeated label one to differ from the four donors.

If the extra is dirty, (2) at it and at the old row gives \(\mu S(v)=0\), where \(S=xD,D\), or \(xP\) respectively; hence \(D(v)=0\). If instead the extra is the actual sole proper clean, independently \(v=r\) is a root of \(D\). This latter case does not use its dirty-card identity. In each case \(v\in(0,1)\). Multiply the four-node weights by \(D(vt_i)\), or by \(P(vt_i)\) when there is a proper clean. By (2) on the first four live dirty donors the resulting barycentric numerators have degree at most two, with denominator \(V_4'\) in the scaled variable. Their sum is zero by four-node interpolation, without division by \(R\).

With the forced moments of density \(2t\,dt\), this implies \(\int_0^1 tD(vt)\,dt=0\), or \(\int_0^1 tP(vt)\,dt=0\). The first is impossible because at a proper root \(v\) of \(D\) the integral is \(L_7(v)/(56v)\ne0\), as proved in the dead-fifth calculation. The second is impossible because \(J(xP)(v)\ne0\) at **every** proper root \(v\) of \(D\), including \(v=r\). The new replay checks all 36 ordered roles: both primes 1237 and 1361 split \(D\) into six distinct roots with unit leading coefficient, and direct polynomial division and primitive integration in each role give nonzero residues, with products 16 and 209. In the splitting field the roots are integral at these places, remain distinct, and the primitive denominators are units; hence these exact algebraic values cannot vanish in characteristic zero. This handles also an actual proper-clean repeat after fourth.

## 3. A new head-only label after fourth is impossible

The only remaining form of a first extra between fourth and fifth is a zero-base residual at a previously unseen nonzero label \(\rho\). Dilate all clocks by the distinct fifth clock \(d\ne0\), and all matrix coefficients by \(d\), so the fifth coordinate is now one; retain the same letters for the scaled hull and label. Define \(V_5=(x-1)V_4\).

By (3) the output of \(\beta f\) is zero through fifth, and its error is affine times \(g\). At the extra row its zero base and nonzero head force this affine multiplier to have root \(\rho\). The multiplier is not identically zero: otherwise \(Jf\) would have four double proper zeros and a double zero at origin in degree six. Absorbing its nonzero common scale and sign, put \(\widetilde g_i=(t_i-\rho)g_i\). We have
\[
                     Jf(t_i)=\kappa\widetilde g_i \quad(1\le i\le5)
\tag{5}
\]
at all five base-live debuts. Every additional extra before fifth would have to force the same affine root by its zero-base head or by the comparison of unequal heads at an earlier base-live copy. Since \(\rho\) is not earlier, a base-live row there would already be the distinct fifth. There is only one possible zero-base row at \(\rho\) before that fifth: two rows both with zero base at the same label violate the full rank of their local trace spanned by \(\beta,g\), while a second base-live row at that new nonzero label would be the fifth. Thus the entire interposition is this sole residual. The first four \(\widetilde g_i\) are nonzero.

Now use the genuine compensated degree-six family
\[
                Y=\beta p+g\,c(x-\rho),\qquad p\in x\mathcal P_5,\ c\in\mathbb R,
\tag{6}
\]
requiring its values to be zero at the first four proper debuts. The parameter dimension is at least \(7-4=3\); its projection onto the scalar polynomial is injective because the first four \(\widetilde g_i\) are nonzero. These inputs vanish at the literal origin and the actual interposed residual. Their outputs therefore vanish at all rows through the explicit fifth. Equation (1) makes their scalar primitive values on the five distinct proper nodes belong to \(\widetilde g\mathcal P_1\): the quadratic primitive multiplier vanishes at the true residual, where the base is zero and its head is nonzero. This space has rank at most two. Consequently some nonzero pair in (6) has \(Jp\) zero on all five proper nodes. Its primitive has degree at most seven and a double zero at the origin, so \(Jp=k x^2 V_5\) with \(k\ne0\). The four input equations then give
\[
                     \widetilde g_i=\gamma\,t_i^2 V_5'(t_i)
                           \quad(1\le i\le4),\qquad \gamma\ne0 .
\]
Indeed \(p(t_i)=k t_i^2 V_5'(t_i)\ne0\), proving \(c\ne0\); no division by the fifth head is made.

Put \(F=J(xV_4)/x^2\), a degree-four polynomial. Equations (5)–(6) show that \(F=\alpha V_5'+(1/6-5\alpha)V_4\) with \(\alpha\ne0\), by the first-four interpolation and leading coefficient. With \(s=1/(6\alpha)\) this is
\[
             F=\{(x-1)V_4'+(s-4)V_4\}/(6s).
\]
Differentiating \(x^2 F\) yields \(2F+xF'=V_4\), hence
\[
                  x(x-1)V_4''+((s-1)x-2)V_4'-(8+4s)V_4=0 .
\tag{7}
\]
The coefficients \(v_j\) of its monic quartic obey \((j-4)(j+s+2)v_j=(j+1)(j+2)v_{j+1}\). The backward recurrence excludes \(s=-5,-4,-3,-2\), and gives
\[
 V_4=x^4-\frac{20x^3}{s+5}+
 \frac{120x^2}{(s+5)(s+4)}-
 \frac{240x}{(s+5)(s+4)(s+3)}+
 \frac{120}{(s+5)(s+4)(s+3)(s+2)}.
\]
Its value at one is \(s(s-1)(s-2)(s-3)/[(s+2)(s+3)(s+4)(s+5)]\), nonzero because the fifth is distinct. Also \(s\ne0\) by definition. At \(s=-1\) the polynomial satisfies \(x V_4=(x-1)^5+1\) and has no nonzero real root, so this value is impossible. These pay all the moment-denominator guards below.

Define the unnormalized four-node moments
\[
                  \mu_j=\sum_{i=1}^4
                  \frac{t_i^j}{t_i(t_i-1)V_4'(t_i)^2}.
\]
No sign or quadrature assumption is required. The coefficients of the simple poles of \(x^j/V_4(x)^2\) at the four distinct real roots, using (7), sum to
\((j+s-1)\mu_{j+1}-(j+2)\mu_j\). Indeed the coefficient at \(t_i\) is
\[
 \frac{j t_i^{j-1}-t_i^j V_4''(t_i)/V_4'(t_i)}{V_4'(t_i)^2}.
\]
At infinity there is no \(x^{-1}\) term for \(0\le j\le6\), so the sum is zero. Hence \((j+s-1)\mu_{j+1}=(j+2)\mu_j\) on precisely those grades, with all recurrence coefficients nonzero by the guards just proved. In particular \(\mu_0\ne0\), since otherwise the four initial moments vanish contrary to the four nonzero barycentric weights.

Return to the actual divided-difference recurrence (4), now in these same scaled clocks. By the compensated kernel above,
\[
                  M_k=\gamma^{-1}(\mu_k-\rho\mu_{k-1}).
\]
Substitute the paid moments into (4) and cancel \(\mu_{k-1}\ne0\) and the nonzero recurrence denominators. Writing \(u=k+1\), the resulting identity holds at six integers \(u=2,\ldots,7\), hence identically as a polynomial of degree at most two:
\[
 (1-ub)((1-\rho)u+1-\rho(s-2))
              =a(u+s-2)((1-\rho)u-\rho(s-3)).
\tag{8}
\]
At \(u=2-s\) the second factor on the left is \(3-s\ne0\); therefore \(b=-1/(s-2)\). Cancel \(u+s-2\) in (8). If \(\rho\ne1\), its linear coefficient forces \(a(s-2)=1\), and its constant coefficient would then give \(1-\rho=0\). Thus \(\rho=1\): the extra must have the fifth's label. Equation (5) at the fifth gives \(Jf(1)=0\), so the displayed formula for \(F(1)\) and \(V_4(1)\ne0\) imply \(s=4\). At this value the \(\mu_j/\mu_0=2/(j+2)\) are exactly the density \(2t\,dt\) moments through degree seven.

The dirty residual at the physical clock \(d\) forces \(R(d)=0\) by (2). At the fifth, if dirty, (2) now forces \(D(d)=0\); if the actual proper clean, \(d=r\) is already such a root. Hence \(d\in(0,1)\). At the first four all heads are \(\gamma t_i^2 V_4'(t_i)\) in scaled variables, because \(\rho=1\). Write \(R(dt)=(t-1)\widehat R(t)\) with \(\deg\widehat R\le1\), or at most zero in the affine cases. Multiplying the \(\mu_j\)'s node weights by \(D(dt_i)\) (or \(P(dt_i)\) in the proper-clean case) and applying (2) gives barycentric numerators proportional to \(\widehat R(t_i)/V_4'(t_i)\) in either \(xD\) or \(xP\) case, and \(t_i\widehat R(t_i)/V_4'(t_i)\) in the \(D\) case. Their sum is zero by four-node interpolation. The paid \(2t\,dt\) moments then give the same impossible integral at the proper root \(d\) as in §2. This excludes the new head-only label, including one at the fifth's own clock.

## 4. The fifth is live, and all proper-clean cases are excluded

Sections 2–3 pay an uninterrupted actual first-five proper prefix. If the fifth head were zero, the [dead-fifth moment derivation](../dirk14-width-twenty-marked-c2-fifth-head-hypergeometric-stop/README.md#1-the-first-four-and-the-dead-fifth-would-force-ordinary-tdt-moments) applies exactly to (1) at these rows: the compensated first-three-zero inputs have only the fourth tap and fifth diagonal remaining at the dead row. It forces the four-node moments of density \(2t\,dt\) after dilation by the fifth clock. The dead fifth is a proper root of \(D\) by (2) if dirty, or by the clean cardinal if clean. Multiplying by \(D(dt)\) or \(P(dt)\) on the four live dirty donors gives the same contradictory integrals of §2. Thus the fifth is live and explicit, and a proper clean, if present, is strictly later.

All hypotheses for the [explicit-fifth resonance derivation](../dirk14-width-twenty-marked-c2-fourteen-live-one-proper-clean-complete/README.md#1-an-explicit-fifth-forces-the-resonance-directly) are now paid. Its four- and five-node recurrences depend only on (1), first five uninterrupted live donors, and the explicit fifth. Write \(d\ne0\) for its absolute clock again. The actual normalized five-node moments with weights proportional to \(t_i/(g_i V_5'(t_i))\) after dilation by \(d\) are \((2)_j/(1-\sigma)_j\) through grade seven, where \(\sigma\ne0,-1,1,\ldots,7\). The exceptional-value guards and seventh moment follow from the same moment relation and Rolle argument in the [late resonance proof](../dirk14-width-twenty-marked-c2-thirteen-live-two-clean-silent-late-exclusion/README.md), using the actual nonzero weights, not a fixed polynomial profile.

If a proper clean exists, multiplication of these five-node weights by \(P(dt_i)\) gives a common multiple of \(R(dt_i)/V_5'(t_i)\), by \(g_i R(dt_i)=dt_i P(dt_i)\), with \(\deg R\le1\). The three moments against \(1,t,t^2\) are zero. This does not divide by \(P\) or \(R\) at a possibly shared root. These are precisely the three polynomial-moment equations of the preceding late-resonance proof; its differential-equation repeated-root argument and positive integral of the fixed \(P\) give a contradiction. This excludes **every** rank-four projected proper-clean placement, with or without later zero-base rows.

There is therefore no proper clean. By the same first-five moment identities, now with either \(gR=\beta xD\) or \(gR=\beta D\), the [uninterrupted fifth flag](../dirk14-width-twenty-marked-c2-uninterrupted-fifth-live-clock-flag/README.md) fixes the fifth's **absolute** clock to one, \(\sigma\in\{-7,-6,-5,-4,-3\}\), and the first-four monic hull to \(U_4=P_4+\alpha P_3\), with \(P_j\) the monic orthogonal polynomials for \(x(1-x)^{-\sigma-1}dx\). This transfer uses the cardinal only at the five actual live dirties; it does not assume anything about additional rows later in the tableau.

## 5. The independent marked comparison excludes every zero-base interposition before the sixth

Write \(V_5=(x-1)U_4\), \(f=xV_5\), and let \(W\in x\mathcal P_4\) be the scalar interpolant matching the five genuine heads on their distinct nonzero clocks and the zero head at the literal origin. Define the primitive multipliers
\[
        Q_f=\operatorname{rem}_{V_5}(Jf/W),\quad
        Q_W=\operatorname{rem}_{V_5}(JW/W),\quad
        Q_{xW}=\operatorname{rem}_{V_5}(J(xW)/W).
\tag{9}
\]
Division is in the monic quotient, valid because the five heads are nonzero. They have degree at most two, by (1) and the actual zero first-five outputs of \(\beta f\), \(g-\beta W\), and \(Cg-\beta xW\). In particular those last two true marked differences have outputs \(gQ_W-\beta JW\) and \(gQ_{xW}-\beta J(xW)\) throughout the array, respectively; the multipliers are uniquely determined by their five earlier zero outputs.

Suppose the first extra after the fifth and before the sixth is a zero-base residual at some actual label \(\rho\). The scalar input \(\beta f\) and its output are zero throughout this prefix including that row, so (1) gives \(Q_f(\rho)=0\). The two marked differences just described have all earlier inputs zero and their own values \(g_\rho,\rho g_\rho\). With its actual diagonal \(\epsilon\) and \(g_\rho\ne0\), their output equations there give \(Q_W(\rho)=\epsilon\), \(Q_{xW}(\rho)=\rho\epsilon\). Finally (2) gives \(R(\rho)=0\). Thus the genuine first extra requires the three common roots
\[
                           R=Q_f=xQ_W-Q_{xW}=0
\tag{10}
\]
at its label, irrespective of how many later residuals remain. The same three conditions hold for an extra **base-live zero** in the no-clean case: \(W(0)=f(0)=0\), all the primitives at zero vanish, its head differs from the literal origin's zero head, and \(gR=\beta xD\) gives \(R(0)=0\). No division by any diagonal is made.

In the no-clean case use the actual quadratic \(R\) of [the quadratic sixth stop](../dirk14-width-twenty-marked-c2-quadratic-sixth-direct-exclusion/README.md). Scale the heads so \(g_i=t_iP_3(t_i)\) on the first four, as paid by the first-four quadrature through degree six on \(P_3 U_4/(x-t_i)\), whose integral is the positive squared norm of \(P_3\). Then \(R=\operatorname{rem}_{U_4}(D/P_3)\), \(R(1)\ne0\) by the actual fifth, and
\[
             W=xP_3+\frac{1/R(1)-P_3(1)}{U_4(1)}xU_4 .
\]
This formulates exactly (9), with \(U_4(1)\ne0\) and both quotient denominators invertible at every admissible actual pencil. The new arithmetic computes the two exact resultants \(\operatorname{Res}_x(R,Q_f)\) and \(\operatorname{Res}_x(R,xQ_W-Q_{xW})\) as rational functions of \(\alpha\). The monic gcds of their numerator polynomials are
\[
\begin{array}{c|ccccc}
 \sigma&-7&-6&-5&-4&-3\\\hline
 \gcd&\alpha+2/21&\alpha+10/91&\alpha+5/39&1&1 .
\end{array}
\]
The linear factors here are nonzero multiples of \(R(1)\). The coefficient denominators of the primitive remainders and resultants are also units whenever \(R(1)\ne0\), as checked directly (or by their true monic-quotient constructions). The Sylvester determinants use generic degrees, so a nonzero specialized determinant rules out a common finite root even at a degree drop. Thus no simultaneous root in (10) is possible for an admissible pencil, and neither a head-only residual nor a base-live zero can intervene.

When the sole clean is origin, the [affine-\(D\) first-five pencil](../dirk14-width-twenty-marked-c2-affine-D-fifth-quartics/README.md) uses only the five true moment/pencil identities and \(g_iR(t_i)=D(t_i)\), \(\deg R\le1\), at these live proper rows. Its one additional moment fixes each of the five quartics, without any assumption about prior numerical labels beyond the paid prefix. Scale \(R\) and the head as in the [affine-\(D\) sixth stop](../dirk14-width-twenty-marked-c2-affine-D-sixth-direct-exclusion/README.md). The respective linear \(R\) roots are \(43/46,151/162,71/77,23/26,7/9\). The values of \(Q_f=\operatorname{rem}_{V_5}(Jf\, R/D)\) there are respectively
\[
             -16119/2420704,\ -121/6075,\ -248/29645,\
                      -4203/1301300,\ -3217/1965600 .
\]
All are nonzero. So even the first two equations of (10) exclude an interposed head-only residual. An extra base-live zero has nonzero head by the local trace, hence would require \(Q_f(0)=0\); the five nonzero exact values in the earlier affine sixth proof exclude it.

It remains possible that the first extra is a base-live proper repeat, not zero. For either profile the two earlier and later unequal heads at that label force \(R=D=0\) there by (2), since the proper labels before sixth are dirty. In the affine case the fixed \(R,D\) are coprime. In the quadratic case the same \(f=xV_5\) has zero actual output at that extra, so \(Jf(v)=0\) at its repeated label \(v\); the previously pinned proper-repeat coprimality in §2 of the quadratic sixth stop excludes it. The hypotheses of that test are exactly the pencil at the first four, nonzero live first-five heads and \(D(v)=0,\ v\) an earlier proper label. In particular \(v=1\) is already impossible since \(D(1)=1\). Thus the sixth distinct nonzero base-live row follows the fifth without any interposition.

## 6. The uninterrupted sixth contradiction

The paid prefix has only the literal origin and the six distinct proper rows. With \(m=0\) the two true sixth comparisons of §3 of the quadratic sixth stop apply to the actual projected matrix and quadratic profile. Their inputs are precisely (9), both genuine marks \(g,Cg\), and the scalar degree-six hull \(xV_5\). Their earlier values match or vanish at **every** retained row before this sixth, as now proved. The nonzero Sylvester resultants there exclude its distinct nonzero sixth clock. A factor of \(R\) at zero or a later repeated row is irrelevant to that argument.

With a sole clean origin, the grade-six supported input in the affine sixth stop is here \(\beta D-gR\), whose scalar model is \(D\), and whose values are one at the actual origin and zero at the six actual proper dirty rows. This follows from the true \(gR=\beta D\) and origin base one and head zero, and is a legitimate scalar-degree-six and affine-mark combination in (1). Thus the two compensated scalar comparisons and two marked comparisons of §§2–3 of that proof are fully paid, with the same primitive remainder formulas. Their exact coprimality contradiction excludes the sixth also in this case.

This contradiction proves the whole forward rank-four live branch. No additional high-grade signed product, deletion of a physical tap, nonzero-base assumption on the remainder of the tableau, or assertion about other invariant ranks is used.

## Replay

The new checks verify the quartic coefficient identities, all 36 proper-card receiver roles (including own root), the quadratic pencil residual gcds by two exact resultant implementations, and the affine residual evaluations by two monic-quotient implementations. The prior direct endpoints are pinned through the shared verifier. This is a mathematical proof with exact arithmetic replay, not a claimed standalone Lean proof or new unrestricted stage bound.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh        | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
