# DIRK14 with one exterior zero-weight abscissa

Here an exterior abscissa is the abscissa of a zero-output-weight stage not shared by a nonterminal stage with nonzero output weight. This note studies the real twenty-stage case with twelve zero weights and exactly one exterior abscissa. The generic exclusion below handles its unpinned part outside a finite exceptional set. The later pinned unit proof also gives the nine-abscissa consequence under forward sixth silence.

## The one-exterior clock gives one seventh-grade reconstruction defect

**Scope.** Let \(Y\) be a diagonal clock over a field. In one coordinate \(o\), the literal reflected origin, every column under consideration reads zero. Apart from \(o\), the live coordinates have exactly seven **distinct** numerical labels \(U\), with one coordinate \(i_u\) per label. Every dead label lies in \(U\cup\{\tau\}\), with \(\tau\notin U\) and at least one actual dead coordinate at \(\tau\). This permits \(\tau=Y_{oo}\); it does not make \(o\) a dead coordinate. A moment is the unweighted sum of \(Y^j\) applied to the column. In real ordinary width-twenty DIRK14 with twelve dead weights and exactly one exterior dead label (\(e=m-1\), with the literal reflected origin excluded from the seven shared-label candidates), these are the actual live/dead distinctness and literal-origin conditions. True \(F_7^-\) pays \(j=0,\ldots,6\); true \(F_6^-\) also pays \(j=7\). No sign, chronological receiver, pinning, or grade-eight injection is used.

Let \(D\) be the dead-coordinate space, \(\rho\) restriction to \(D\), \(Y_D\) its diagonal clock, \(s_\lambda(r)=\sum_{i\ {\rm dead},\,Y_i=\lambda}r_i\), and \(t=s_\tau\). Put \(G(X)=\prod_{u\in U}(X-u)\) and \(L_u(X)=G(X)/((X-u)G'(u))\); the cancelled quotient is a polynomial. Define \(\iota:D\to\mathbb K^{20}\) (or the appropriate ambient coordinate space) by
\[
 (\iota r)_{\rm dead}=r,\qquad(\iota r)_o=0,\qquad
 (\iota r)_{i_u}=-s_u(r)-L_u(\tau)t(r).
\]
This is precisely the inverse of \(\rho\) on the space with literal-origin read zero and all seven moments zero: the cardinal tests \(L_u(Y)\), of degree six, uniquely prescribe each actual live read, and the cardinals span the entire moment test space. The remaining moment \(j=7\) is equivalent to \(t=0\), since the monic \(G(Y)\) has that leading power and
\[
 \sum_i G(Y_i)(\iota r)_i=G(\tau)t(r).
\]
In particular, the lifted reflected sixths have **all** local totals zero, including the exterior block. No individual exterior read is inferred except when that block is a singleton.

On the whole reconstruction space there is the exact advance defect
\[
 Y\iota r-\iota Y_Dr
   =-G(\tau)t(r)\sum_{u\in U}\frac{e_{i_u}}{G'(u)}.
\]
The dead and literal-origin entries of the difference vanish; the \(i_u\) entry is \(-(u-\tau)L_u(\tau)t(r)\), as stated. Hence \(\iota\) is clock-equivariant on \(\ker t\), including the entire spectral hull of \(F_6^-\). A seventh with \(t\ne0\) is not being shifted into another seventh: its defect above is an identity in the ambient space, not a paid eighth-to-dead injectivity statement. Equivalently the eighth clock pool is recorded by \(t\), and the seven actual live corrections are fixed multiples of that same scalar.

**Dead pairing at the tight seam.** Now use the actual DIRK14 tight seam, in which the forward \(V=F_6^+\) is dead of dimension five, \(\dim F_7^-=7\), and \(6+7\) pairs to zero. Thus \(W=\rho F_7^-=V^\perp\) on the twelve dead coordinates. Set \(\chi_\tau\) to be the dead exterior indicator, so \(t(r)=\langle\chi_\tau,r\rangle\). Then
\[
 (W\cap\ker t)^\perp=V+\mathbb R\chi_\tau,\qquad
 t|_W=0\iff\chi_\tau\in V .
\]
There is no loss of ordinary seventh dead injection. Exactly the clock-equivariant part can lose one dimension. If \(t|_W\ne0\), the true \(F_6^-+YF_6^-\) is all of \(\iota(W\cap\ker t)\), of dimension six: both summands lie there by the eighth moment and the equivariance, and rank five would make \(F_6^-\) clock invariant, forbidden by the existing grade-six invariant-enlargement guard. Also \(\chi_\tau\in E_7^+\cap D\) because \(t\) annihilates \(F_6^-\), by the middle seam.

**Pinning and endpoint examples.** For pinned terminal weight \(\sigma=56b_{20}=1\), \(P_1(X)=XD(X)\) in the tracked terminal family, and \(P_1(c)-e_{20}=P_1(1-\tau)\chi_\tau\) is a genuine seventh pure, with nonzero factor. This does not say that \(\chi_\tau\) is a sixth or that any retap vanishes. When \(\tau=0\) in the reflected variable, the literal row \(20\) remains absent from \(t\); the exterior reads are the actual dead numerical unit copies. With only one such copy every reflected sixth vanishes there. In the **unpinned one-exterior** chart the literal forward zero is necessarily dead and is itself at the unique exterior label \(\tau=1\), since \(G_\sigma(1)=\sigma-1\ne0\) in the reflected terminal family. Consequently \(\chi_\tau\notin F_6^+\) (it has nonzero literal-forward-origin read), and the rank-one seventh leakage really occurs. This last conclusion uses the actual terminal-family inventory, not just the linear-algebra lemma.

No case exclusion, count of physical exterior copies, local knot test, or computation is added.

## Leaking one-exterior DIRK14: an eleven-dimensional paid seam

**Result.** In a real ordinary order-fourteen, width-twenty DIRK tableau with twelve dead weights and exactly one exterior dead label, suppose the true reflected seventh has a nonzero total at that exterior label. The true reflected cubic cannot use exactly five numerical clock blocks. Nor can the true forward cubic have exactly five nonzero clock components after the exterior-indicator quotient described below. This needs no fixed-knot test, weight sign, or receiver chronology. The leakage hypothesis is automatic in the unpinned one-exterior chart; it is an actual hypothesis in the pinned chart.

### Exact quotient, with separate pinning cases

Use the reconstruction above: \(D\) is the twelve dead coordinates, \(\rho\) the dead restriction, \(\tau\) the exterior reflected label, \(\chi\in D\) its indicator, and \(t(r)=\langle\chi,r\rangle\). The genuine reflected \(F_7^-\) is injective on \(D\); \(F_6^-\) and its first clock advance have \(t=0\), and reconstruction on \(\ker t\) is equivariant for the diagonal clock. Work with \(C\) as the common clock (the reflected \(Y=I-C\) has the same invariant spaces and gives the same first enlargement). By the tight DIRK14 seams in [dead-weight counts, §1](DIRK14-DEAD-WEIGHT-CLOCK-COUNTS.md#1-the-mask-count-exactly),
\[
 V=F_6^+\subset D,\quad \dim V=5,\qquad
 \rho F_7^-=V^\perp,\qquad
 E_7^+\cap D=(\rho F_6^-)^\perp .
\]
The last space has dimension seven. Its pure part has dimension at least six, since its model is orthogonal to scalar degrees zero through six and has degree at most seven. The exterior leakage assumption is precisely \(\chi\notin V\). Let \(\pi:D\to\bar D=D/\mathbb R\chi\), of dimension eleven. This quotient is clock-equivariant and pairs perfectly with \(\ker t\) by the original dead dot product. Put \(H=F_7^+\cap D\).

* **Pinned.** The actual terminal axis identity \(P_1(c)-e_{20}=P_1(1-\tau)\chi\), where \(P_1(X)=XD(X)\) is the pinned Lobatto nonterminal hull, gives \(\chi\in H\). Its factor is nonzero at this exterior label, including \(\tau=0\). If \(\dim H=6\), then \(H=V+\mathbb R\chi\). This is invariant: \(CV\subset H\) by the genuine seventh advance, and \(C\chi=(1-\tau)\chi\). This is a forbidden invariant enlargement of the actual sixth inside its seventh (the existing grade-six guard). Hence \(H=F_7^+\) has dimension seven and \(\bar H=\pi H\) has dimension six. Any clock-invariant subspace between \(\pi V\) and \(\bar H\), including either endpoint, would have an invariant **full preimage in \(D\)** between \(V+\mathbb R\chi\) and \(H\), since \(\chi\in H\). This would violate the same actual-band guard.
* **Unpinned.** The actual live terminal family does not have a weighted numerical zero: in reflected coordinates \(G_\sigma(1)=\sigma-1\ne0\). The literal forward origin is therefore dead and forces \(\tau=1\). The indicator has read one at literal forward row one; all genuine forward pures read zero there. Thus \(\chi\notin V\), so leakage is automatic. It lies in \(E_7^+\cap D\) by \(t(\rho F_6^-)=0\), but not in its pure part \(H\). Consequently \(H\) has dimension six, and \(\pi\) identifies the entire clock-invariant hyperplane \(\{r\in D:r_1=0\}\) equivariantly with \(\bar D\). This hyperplane contains \(V,H\). Any invariant subspace between their projected spaces therefore lifts inside the **actual** band \(V\subset H\subset F_7^+\), not by adjoining the nonpure \(\chi\). It is forbidden by the same guard.

It follows in either case that \(\bar V=\pi V\) has rank five, and \(\bar V+C\bar V=\bar H\) has rank six: the first shift is genuinely in \(\bar H\), and rank five would make \(\bar V\) invariant. On the reflected side \(F_6^-+YF_6^-\) has rank six because the zero-exterior-total part of \(F_7^-\) has rank six and the true sixth cannot be invariant. In the pairing on \(\bar D\) and \(\ker t\) we have exactly
\[
 (\bar V)^\perp=\rho(F_6^-+YF_6^-),\qquad
 (\rho F_6^-)^\perp=\bar H.
\]
The reflected equivariant lift is the cardinal reconstruction, so an invariant subspace between the genuine dead sixth and its indicated enlargement would likewise lift inside the actual reflected sixth-to-seventh band. No assertion of grade-eight dead injection or pointwise sixth vanishing at repeated exterior copies is needed.

### Exactly five tests would already fill a forbidden invariant band

The reflected cubic \(v\) has all clock totals zero, since it is an actual reflected sixth or lower. A nonzero actual clock component \(v_x\) therefore has nonzero dead restriction, and that restriction lies in \(\ker t\). If it has exactly five nonzero blocks, they give five independent local tests on \(\bar D\) with disjoint clock supports. For any \(f\in V\), the five actual \(6+(3+j)\le13\) pairings, \(j=0,\ldots,4\), separate all five local pairings by Vandermonde. Thus \(\bar V\) lies in the six-dimensional clock-invariant common kernel of those tests. Its first clock advance fills that kernel, now an invariant enlargement forbidden by the proved lifting in either pinning case.

Conversely let \(d\) be the genuine forward cubic (already dead at grade six), and count its nonzero block components **in** \(\bar D\). All components apart from \(\tau\) are unchanged; the only possible lost test is when the exterior cube is proportional to \(\chi\) on its dead fibre. If exactly five projected components are nonzero, their common kernel in \(\ker t\) is again invariant of dimension six. The same five true mixed moments put \(\rho F_6^-\) there, since a lost component pairs identically zero with each reflected sixth. Its first genuine clock advance fills this kernel, whose equivariant reconstruction gives a forbidden invariant enlargement of the true reflected sixth.

These tests concern **exactly five**, not at least five. No scalar comparisons or assumed ranks at specific physical rows are used.

### A support-count corollary for the leaking case

The dead coordinates have at most eight different abscissae: seven shared candidates and one exterior. The paid mixed moments of degrees zero through seven separate all block pairings of the forward and reflected cubics, since those moments cost at most \(3+3+7=13\). Work in the eleven-dimensional pairing between \(D/\mathbb R\chi\) and \(\ker t\). A clock block supporting one effective cubic needs at least one dimension; a block supporting both needs at least two, since their local pairing is zero and the local pairing is nondegenerate. Thus the sum of the two effective support counts is at most eleven. Neither count is exactly five by the preceding argument; at least one count is therefore at most four. In the unpinned case the exterior direction cannot erase a nonzero forward block: its indicator reads one at the literal forward origin, while every forward pure reads zero there. The forward count in this corollary is then the actual count.

These are structural written results. They need no scalar replay and do not change the unrestricted 20–21 stage interval.

## A genuine fourth passive fit excludes three fifth axes with one exterior knot

**Scope.** In the pinned Lobatto forward word of a real ordinary width-twenty DIRK14 tableau, assume there is exactly one numerical label \(\tau\notin\{0\}\cup S\cup\{1\}\), all six proper Lobatto labels \(S\) have their original seeded sites, and the numerical unit is only the literal terminal. This is the forward setting of the genuinely exterior one-clock \(e=m-1\), twelve-dead chart. Then a rank-four fifth cannot contain a three-dimensional invariant clock subspace. No condition on the slot, sign or multiplicity of \(\tau\) is assumed. The reflected pinned argument needs no new knot (every exterior seed is zero), and when the sole exterior is instead numerical unit the old fixed-unit roles suffice. This does not cover an unpinned terminal parameter or exclude an entire exterior chart.

### Pay the whole cuts with genuine fifth axes

Put \(X=C,\ N=A,\ \Delta p=Np(X)g-(Jp)(X)g\) in the actual carried word, where \(Jp(x)=\int_0^x p\). If the putative invariant \(K\subset F_5\) has dimension three, the gain \(F_6=F_5+XF_5\) is already paid by the rank-four fifth and the invariant-enlargement veto. Concentrate \(K\) by the established causal same-clock row echelon, leaving three actual coordinate axes with genuine fifth lifts. This changes no seed at labels outside at most three clocks. By restricting away from those axes (not deleting them), the true passive fifth/sixth are \(z\mathcal P_0,z\mathcal P_1\). At least three proper seeded passive labels occur before the literal terminal.

Take the first three distinct **nonzero** seeded passive labels \(R\) and their actual leading cut. With all three fixed proper/known unit, the old §16.7a test is unchanged. In the only new case \(R=\{a,b,\tau\}\) with \(a,b\in S\). The first fourth distinct nonzero seeded passive label \(c\) exists and is a different proper one, since three proper seeded passive labels exist before the unique unit and \(\tau\) has already been selected. Set \(U=XP_R\) and \(J\) as above. Both \(U(X)g\) and \(XU(X)g\) on the actual third cut have marks only at the three axes. Subtract the discrepancies from advances of matching true fifths. The two resulting true sixths have actual passive reads \(g\,JU,g\,J(XU)\) throughout that cut, including all repeats and seed-zero rows. Thus their passive multipliers of \(z\) are two affine polynomials.

### The third-passive obstruction has a scalar cubic

Let \(A_x=JU(x)\), \(B_x=J(XU)(x)\), \(\ell=A\times B\) in a common chosen order of \(R\), and \(D_x=P_R'(x)\). Put \(s_i\) for the elementary symmetric functions of \(R\). With
\[
 R_x=\tfrac12(XP_R)''(x)=6x^2-3s_1x+s_2,\qquad
 G=\tfrac1{360}\prod_{x\in R}x^3\prod_{i<j}(x_i-x_j)^3 ,
\]
the exact identities are
\[
 \ell_x=\frac{G R_x}{x^3D_x^3},\qquad
 \ell^\top J\left[X\!\!\prod_{y\in R\setminus\{x\}}(X-y)\right]\bigg|_R
               =\frac{G}{2xD_x}.
\]
For direct verification, at \(x\) with other two knots \(y,z_0\),
\(A_x=-x^3[3x^2-5x(y+z_0)+10yz_0]/60\) and
\(B_x=-x^4[2x^2-3x(y+z_0)+5yz_0]/60\); substitute in the two crosses and the degree-three primitive. The \(R_x\) are evaluations of a nonzero quadratic, so \(A,B\) are independent. Their two affine multipliers are independent too. At each actual passive read with seed zero or clock zero they cannot vanish simultaneously, so the true \(z\)-read is zero there.

Write \(q_x=z_i/g_i\) at the selected physical seed at \(x\). On \(R\), \(\ell\) annihilates both \(q\) and \(Xq\), the columns spanning \(A,B\). Exactly one zero coordinate of \(\ell\) would force both other \(q\)-coordinates to vanish by those two tests, contradicting independence. If two \(\ell\)-coordinates vanish, \(\sum_x x\prod_{y\ne x}R_y=0\) holds already. Otherwise all three are nonzero, \(q_x\) is a common nonzero multiple of \(1/(\ell_x D_x)\), and the independent affine multipliers give this same seed-divided value at all repeating seeds in the cut. The anchored cubic \(p_3\) interpolating \(q\) therefore matches all passive inputs on the actual third cut. Restore all axis marks using their actual fifths before advancing the genuine fifth lift of \(z\) and subtracting \(\Delta p_3\). The true compensated sixth requires \(\ell^\top Jp_3|_R=0\). With \(q_x=1/(\ell_xD_x)\) the displayed primitive formula gives \(\ell^\top Jp_3|_R=\frac12\sum_x x/R_x\). Consequently in **every** case the exterior parameter must satisfy the exact cubic
\[
 F(T)=s_1s_2^2-9s_1^2s_3+18s_2s_3,\qquad (s_i=e_i(a,b,T)).
\]
Its coefficient list from constant to cubic is
\((a^2b^2(a+b),\,ab(5ab-7(a^2+b^2)),\,(a+b)(a^2+4ab+b^2),\,a^2-7ab+b^2)\).
The exact prefix units in its entire monic quotient exclude all \(R_x=0\) branches, so from now on rescale the genuine \(z\) to \(q_x=x^3D_x^2/R_x\).

### An actual fourth fit, not an extra seventh

Let \(R_4=R\cup\{c\}\) and \(K_4=XP_{R_4}\). This is degree five, so the same true fifth-axis compensation on the **whole** fourth cut gives a genuine sixth with passive read \(g\,JK_4\). Its affine multiplier \(\alpha\) is fixed by \(JK_4(a)/q_a,JK_4(b)/q_b\). The exact clock units below exclude a root of \(\alpha\) at **any** actual numerical clock \(0,S,1,\tau\), not just the three old knots. Thus all real seed-zero passive coordinates have zero \(z\), including interspersed rows; at numerical zero \(z=0\) by \(JK_4(0)=0\), whether seeded or not. Set \(q_c=JK_4(c)/\alpha(c)\). The degree-at-most-four anchored interpolant \(p_4\) on \(0,R_4\) of these four seed-divided values matches every passive stage through the actual fourth selected read, including its own input. After the genuine fifth-axis values are also matched, advancing the genuine \(z\)-lift and subtracting \(\Delta p_4\) gives passive \(g\,Jp_4\) at a true sixth. Its affine multiplier \(L\) is known from the two old proper ratios \(Jp_4(a)/q_a,Jp_4(b)/q_b\). Its actual fourth read requires
\[
                         Jp_4(c)-q_c L(c)=0 .
\]
No divide by an unknown diagonal or the fourth cube occurs. A nonexistent supplementary row is never used.

### Exact checks

At each of the following splits, use the monic six-root ordered Lobatto algebra with the shared helper. For every unordered proper pair \(a,b\) (15 roles), the cubic leader, gaps from \(T\) to all fixed clocks, each \(R_x\) and each \(q_x\) are units, in that order. For each proper \(c\notin\{a,b\}\) (60 roles), the second line of products checks respectively the \(\alpha\)-values on all actual possible clocks, \(q_c\), \(JK_4(c)\), and the displayed fourth residual:
\[
\begin{array}{c|c|c}
p & \text{15 prefix products} & \text{60 fourth products}\\
1237 &[18,354,409,115]&[745,156,400,269]\\
100279 &[53536,47773,93180,44462]&[41789,56169,1429,58498]\\
100931 &[89587,69067,74710,28889]&[87352,60548,15909,95286].
\end{array}
\]
The rational shape identities and degree bound were proved before reduction. The leading-unit test gives a monic degree-three algebra over the finite-free ordered-root base at the split place. Unit multiplication norms on every split component lift to units over the localized base, by the determinant criterion. An actual real \((a,b,c,\tau)\) would evaluate this algebra at its real ordered roots and a root of the genuine \(F\); it cannot evaluate the residual unit to zero. Pair-order symmetry is exact, and the fourth observation ranges over all remaining proper roots without a chronological ordering constraint.

Canonical assertions-enabled run: \(\texttt{python -B ai-generated/research/dirk14-one-exterior-fourth-passive-replay.py ai-generated/research/dirk14-external-clock-replay.py}\) (repo root). The holder pins the existing external-clock helper (SHA256 \(\texttt{96a5b69898425c135b2d9c89cff5ae32b8a31eb47c92bf5c29872006259e509d}\)). No old selector changes. This is only the actual three-axis obstruction for the specified pinned orientation.

## A singleton exterior leaves only one reflected cubic label

The final subsection closes this pinned case through six distinct zero-weight abscissae. The earlier forward restrictions retained below are alternative subcase analyses, not additional hypotheses for the reflected proof.

**Result.** Keep real ordinary order fourteen at width twenty, twelve zero weights, and the pinned Lobatto live inventory. Suppose \(e=m-1\), with \(m\le6\) numerical dead labels, and the unique exterior label has just **one physical dead occurrence**. It may be a nonliteral numerical unit or a genuinely new clock. Then the reflected cubic has one numerical block and true fifth rank four. In fact \(m\le5\) is impossible; at \(m=6\) the reflected maximal invariant fifth has rank two and its full clock hull has rank seven. No new arithmetic, time ordering of numerical clocks, or general exclusion of \(m=6\) is asserted.

### The exterior site is an actual silent read, not a dropped row

Use the reflected word \((Y,N,g)\) with \(Y=I-C\) in reversed order and \(g=b\). By the one-exterior reconstruction, the degree-seven test \(G(Y)\), \(G=\prod_{u\in U}(Y-u)\) for the seven **nonzero** seeded Lobatto labels \(U=S\cup\{1\}\), kills the exterior total of every true sixth. The literal reflected zero has zero pure read, also when the exterior clock is that same numerical zero. Singleton status therefore gives true \(F_6^-=0\) at the exterior physical site. Its seed is zero. Every sixth has zero total at every clock; the unshared weighted singletons have zero read as well. Thus all actual sixths are supported on the \(m-1\) shared nonterminal clocks. The reflected cubic \(v=\Delta Y^2\) has \(1\le k_-\le m-1\le5\), using its nonzero value at the actual first nonzero seeded clock.

The **two-block** argument transfers unchanged: the two genuine fourth cubic axes are at pinned clocks; their concentration leaves the exterior row untouched. The first four distinct nonzero seeded passives still lie in \(U\). The exterior site cannot be an exceptional raw of the fitted fifth/sixth because its true \(z\)-read and seed are zero, including when its clock is numerical zero. Every full-cut scalar match at that site is thus a true input match. Apply the existing proper/unit fixed checks and the three-axis cap, whose reflected seeded knots are in \(U\).

The **three-/four-block** argument uses the same actual cyclic fourth/fifth. Its first seeded nonaxis comparison excludes the same roles: after concentrating the pinned axes the exterior contributes exactly zero to \(g,v,Yv\), the three inputs for the scalar moments and the two genuine marked primitives. It is not a zero-seed **axis**. The only possible zero-seed axis lies at a genuine cubic support clock in \(U\), so the existing \(3360\)-role formulas still have the correct marked donor, even when it has the same clock as the clean current. The first two nonzero seeds are still actual original 19/18 by the leading-two-seed theorem; there are no new clean, tied-current, or seeded-unit roles.

### Five blocks: the old tests see exactly the same actual paid inputs

The leaking exterior case already fails the [eleven-dimensional seam](DIRK14-ONE-EXTERIOR.md#exactly-five-tests-would-already-fill-a-forbidden-invariant-band). In fact the usual five-support cyclic-bank proof alone transfers here: \(D_0=v\mathcal P_4\subset F_7^-\) consists of five local block columns, with independent nonzero dead components and genuine seventh dead injection. \(F_6^-\cap D_0=v\mathcal P_3\) by noninvariance. If a true fifth \(f\notin D_0\) existed, then \((Y-\theta)f\in v\mathcal P_3\); on the forward dead annihilator of the five \(v\)-blocks, it would define a nonzero one-clock functional by seventh dead injection. The six-dimensional invariant kernel contains the entire forward sixth and its first clock advance by \(6+5,7+5\), impossible. Thus \(F_4^-=v\mathcal P_1,\ F_5^-=v\mathcal P_2,\ F_6^-=v\mathcal P_3+\mathbb Rw\). This proof needs the local totals of the **cubic** blocks, not equivariance of any leaking seventh.

Before the first actual raw, the first silent seed among the first five nonzero seeds loses to the existing short/840/fifth-clean tests with the proper or seeded-unit roles. All earlier physical rows at such a test are seeded, and the first two nonzero seeded rows are actual 19/18. The first raw before five nonzero seeds, if silent, is truly fifth-clean; the degree-zero through degree-four moments kill its taps to every earlier seeded coordinate (at most five including literal zero). The current has seed zero, so all its word reads would vanish. In particular the singleton exterior cannot be this first raw.

If the first raw follows exactly two nonzero seeded clocks \(u,s\), the **next physical row** cannot be a second raw, as follows.

* A silent second raw has its taps to \(0,u,s\) killed by the degree-zero through degree-two scalar moments. Its true zero read of \(Nv\) kills the only remaining strictly earlier tap, to the first active raw. This works at the exterior, including one at numerical reflected zero, and does not claim all earlier raw taps of an arbitrary later row are zero.
* At two distinct active raw clocks the affine \(\Delta Y^3/v\) would take the same value \(u+s\) by the positive scalar moments using only \(u,s\), since both raw seeds are zero. This makes it constant against its value \(3u/2\) at the first seed; the actual \(2s-u\ne0\) is covered by the proper and early-unit guards.
* At a same-clock active second raw subtract the earlier raw at their actual cube ratio by causal similarity, commuting with \(Y\). Both seed entries stay zero; the second is genuinely fifth-clean in the carried word. Apply the preceding silent argument, now using the true transported \(Nv\) and the sole preceding active raw.

Thus the next physical row is the actual third **nonzero** seed, at its distinct pinned clock \(t\). The true degree-four hull \(Y(Y-u)(Y-s)(Y-t)\) has zero input through it including the intervening raw and its current diagonal; its checked nonzero primitive makes that seed active. The old after-two tied/distinct tests now apply at exactly these rows, with neither an extra silent row nor a fictional seed allowed in the fit. The after-three/four tests end at their real first active raw and remove the actual diagonal as before. In all active cases the raw clock is pinned: the exterior has \(v=0\). The proper, seedless-unit, and early **seeded-unit** roles are precisely those in the fully shared release, regardless of whether the actual unit is at physical at most 13 or at 14–19.

It follows that physical 19–15 are the first five contiguous active nonzero seeds, exhausting \(k_-=5\). At physical 14 an active raw must tie one of them, and a seeded row must be one of the two omitted nonzero labels; the earlier proper-only and full seeded-unit norms apply to those actual rows. A silent raw, possibly the exterior at any numerical value, instead has its actual scalar taps on the six earlier seeded labels \(0,I\) on the nonzero cofactor line of degrees zero through four, or would have a zero word row. Its true \(Nv=N(Yv)=0\), with no current cube input, kill the leading two coefficients of the seeded degree-five fit. Thus the usual anchored cubic fit is a monomial by the true cyclic primitive comparison. The same monomial argument deals with the removed prefix factors in the raw and omitted-seed norms: the mismatch \(q=p(Y)g-v/c\) of a recovered monomial with the actual normalized cube satisfies the two global incompatible diagonal equations at its first nonzero read. There is a real omitted seeded label where it is nonzero. Importantly \(q=0\) at **every** numerical reflected zero, since both the literal and any exterior zero have \(v=0\) and the monomial is anchored. This is the only terminal check that formerly used uniqueness of numerical reflected zero. Later exterior rows do not enter a leading probe. No new exact clock role is needed.

### The rank and support consequences

Hence \(k_-=1\). The origin-independent typed one-axis \(1260/27711\) proof gives \(f_5^-=4\): its actual first two nonzero seeds are the same physical 19/18, and every typed knot of nonzero seed lies in \(U\). The exterior row is unchanged by concentrating the pinned cube axis and is zero in \(g,v,Z=N e_u\), since \(Z\) is genuinely fourth after axis concentration. It contributes to none of the actual scalar or cubic-input comparisons, even if its numerical clock is zero. All other seed-zero and tied inputs are just the old paid word cases, not presumed deleted.

The maximal invariant fifth \(K\) contains the cubic and has rank \(r\le2\) by the existing reflected three-axis obstruction. The one-exit fifth/sixth flag therefore has at least \(7-r\ge5\) quotient-clock components (the invariant-enlargement guard used in the fully shared proof). They can only be on the \(m-1\) shared labels. Thus \(m\le5\) is impossible. At \(m=6\), \(r=2\) and all five shared labels occur in the quotient clock support. The actual fifth is \(K+z\mathcal P_1\), and its whole rank-seven clock hull \(K+z\mathcal P_4\) is a genuine subspace of \(F_8^-\): start with the paid fifth \(Yz\) and advance by three clocks. Its dead restriction is injective from its actual block totals, **not** from grade-eight injection for arbitrary columns.

As a further direct consequence in this \(m=6\) residual, the corresponding forward dead annihilator \(W\) has rank five and is invariant. It contains \(F_5^+\) by \(5+8\) and contains the singleton exterior axis. A rank-four forward fifth would give \(F_6^+=F_5^++CF_5^+\subset W\), hence \(F_6^+=W\) invariant, forbidden. Therefore \(f_5^+=3\). The clock hull of the forward cubic is inside \(W\), so \(k_+\le5\), with five possible only if the exterior block is active. In this scope two forward labels already force rank four by the two real fourth axes and the nonzero two-passive primitive determinant on their first two distinct nonzero seeded passives; that determinant needs no fixed-clock restriction. Thus \(k_+\in\{1,3,4,5\}\) is a necessary residual, not an existence claim. This last debit uses neither the new exterior three-axis replay nor any forward actual seventh silence.

Suppliers: \(\texttt{DIRK14-ONE-EXTERIOR.md}\), §18.23 and the reverse-five terminal section of \(\texttt{DIRK14-DEAD-WEIGHT-CLOCK-COUNTS.md}\), and the exact proper/unit/support sections of \(\texttt{DIRK14-SEVEN-SHARED-BOTH-SIX.md}\) (including the combined weighted-zero ingress and terminal). No new replay or clock scan.

### Pinned singleton exterior: the reflected fourth refunds finish m≤6

**Result.** A real ordinary order-fourteen DIRK tableau at width twenty with twelve dead rows and pinned Lobatto live clocks cannot have \(m\le6\) numerical dead labels and exactly one physical exterior occurrence. Here \(e=m-1\), where a shared label is a dead clock at a nonterminal live clock. The exterior may be an extra numerical unit or a genuinely new value. Either literal forward-origin status is permitted. This does not exclude \(m\ge7\), multiple physical exterior copies, or an unpinned terminal. No forward placement, sixth-silence of a pre-averaged tableau, or unrestricted stage conclusion is assumed.

#### The actual reflected carrier

Use the tracked singleton theorem in DIRK14-ONE-EXTERIOR.md. It already rules out \(m\le5\), and at \(m=6\) gives \(k_-=1\), \(f_5^-=4,\ f_6^-=5\), and the actual maximal invariant fifth \(K\) of rank two. In reflection the actual \(F_5=K+z\mathcal P_1\), \(F_6=K+z\mathcal P_2\) have five distinct clock components for \(z\) modulo \(K\). Every genuine sixth is pointwise zero at the single exterior row by the extra scalar moment, and its original reflected seed there is zero. This includes a numerical reflected-zero exterior, independently from the literal reflected zero, where every pure vanishes. No grade-seven localization is needed.

Causally concentrate \(K\) into two actual coordinate axes, first the genuine cubic \(d\), then a complementary invariant fifth axis \(e\) (remove the old head read first if they share a label). This changes seeds only on at most two of the seven fixed nonzero clocks \(U=S\cup\{1\}\) in reflection. In particular at least four of the original six proper seeded labels remain passive. The exterior has no component of \(K\), is untouched, and is still zero in the seed and in every pure through degree six. Throughout, every selected seeded knot is in \(U\) and every possibly active exceptional raw knot is in \(U\), not at reflected zero or the exterior. Any head or passive unit seed remains a real carried row, not a synthetic knot.

If both invariant axes are genuine fourths, the existing measured-unit four-passive argument in DIRK14-SEVEN-SHARED-BOTH-SIX.md applies directly: choose the first four distinct nonzero seeded passive knots and use the same actual fourth-axis lifts. For all-proper measured knots its only extra possible raw clock is the unit; the existing one-unit-raw and unchanged two-root mod-five guards cover it. If one measured knot is the unit, all exceptional clocks are proper and the tracked 80/240/240 measured-unit checks apply. The extra exterior row contributes zero to every marked input and output in these fourth through sixth crops. No assumption of a second active cubic block, or a nonzero seed the first time a clock occurs, is used in this actual carrier client.

Otherwise \(F_4\cap K=\mathbb R d\). Its projection to \(z\mathcal P_1\) has only constant multiplier: advancing a nonconstant affine multiplier would give a quadratic equal to an affine fit on the five genuine quotient clocks. The true fourth has rank at least two, as \(Nd\) at the actual second distinct nonzero seeded reflected clock is nonzero after concentrating the first cubic head (equivalently the ordinary full opposite word excludes a common eigenline \(Nd\in\mathbb Rd\)). Thus the fourth is \(\langle d,Z_4\rangle\), with actual passive profile \(z\) after a common scaling. This argument also works if the second seeded row is the unit. The two true fifths are the paid \(z,Cz\) lifts, not an asserted fourth lift of \(e\).

#### The same local fourth refunds, with the fixed reflected unit included

Let \(R\) be the actual first four distinct nonzero seeded passive knots, \(T\) its first three, \(K_I=XP_I\), and \(J\) the anchored primitive. Matching \(K_R\) at both genuine fifth axes through the actual fourth read pays the sixth with passive read \(g JK_R\); hence \(z_i q(c_i)=g_i JK_R(c_i)\) for a true quadratic multiplier \(q\). All \(JK_R(x)\) on \(R\) are nonzero by the fixed proper/unit tests; the active seed-divided repeats are now exact. An actual exceptional clock is a seed-zero passive with nonzero \(z\), and forces a root outside \(R\). There are at most two, all in \(U\setminus R\). No nonliteral reflected-zero site is treated as a seeded passive, and none is exceptional. Use the direct fourth refunds of the tracked either-origin single-support proof, not its separate forward seventh argument:

* **None.** The genuine fifth lifts \(z,Cz\), their degree-four anchored fits on \(0,R\) and both true fifth-axis compensations give the two older quadratic-fit quartics. The \(JK_R\) sixth gives the old reciprocal row. If the actual \(K_T\) mark at \(e\) is zero or later than the third read, the genuine \(K_T\) fifth supplies the last reciprocal row. This is the already checked all-proper or measured-unit no-raw case. If \(e\) instead occurs between the second and third selected passives, the true fourth of the cubic hull of the first two, with only the real \(d\) mark, gives the same two-read ratio as the old middle refund. Earlier seeded \(e\) has clock \(t\in U\setminus T\). As before the actual cubic hull of \(t\) and the first passive label \(x\) gives the true \(Z_4\) seed-divided value \(\chi z(x)\) at \(e\), where \(\chi=J[X(X-x)(X-t)](t)/J[X(X-x)(X-t)](x)\). The anchored degree-four fit on \(0,T,t\) then pays a genuine fifth (restore only \(d\)). Its affine primitive ratio yields the same homogeneous cubic restriction and rank-33 degree-seven shifts. The rank target still consists of the forms vanishing at the three reciprocal coordinate axes; the exact proof of that vanishing is independent of the numerical knots. All profiles used are actual and nonzero on the selected roots, so the earned monomial gives the same contradiction.
* **One, \(\tau\).** The true fifth with profile \((C-\tau)z\) and its anchored fit through the whole fourth cut pay the genuine primitive sixth. Both that sixth and \(JK_R\) vanish at the actual exceptional site, so the ratios divided by \((C-\tau)z\) are affine on \(R\). The old two reciprocal linear rows and two quartics are exactly the same affine/affine supplier; it never uses a value of the fifth-only head or the numerical value of \(\tau\) in its resulting determinant. The actual \(\tau\) is distinct from the selected \(R\), so the divided values are nonzero there.
* **Two, \(\tau,\rho\).** Normalize the actual passive profile to \(h(x)=JK_R(x)/[(x-\tau)(x-\rho)]\) on \(R\). A zero or later \(K_T\) mark gives the old first-three affine-coefficient test for two genuine fourths, already checked with a measured unit. A mark between the second and third passives gives the exact same two-read fourth ratio as in the none case, now with \(h\). For earlier seeded \(e\) with nonzero mark, \(t\notin T\) and the same actual \(t,x\) cubic hull gives the early fourth fit \(p\) on \(0,T,t\) with value \(\chi h(x)\) at \(e\). The degree-four hull of \(0,t\) and the first two passive seeds has before the third passive read only the \(d\)-mark. Its true fifth is nonzero at the first selected read by the fixed short proper/unit hull guard. Its affine multiplier can therefore vanish at at most one distinct earlier exceptional clock. If there is none, advancing the genuine \(Z_4\) with its actual fit pays the affine \(Jp/h\) test on \(T\). If the earlier active exception is \(\sigma\), use the genuine fifth \((C-\sigma)Z_4\) with the actual degree-at-most-five input \((X-\sigma)p\) on the whole third cut, restoring the remaining \(d\)-mark. Its sixth vanishes at this actual earlier raw, so \(J[(X-\sigma)p]/((X-\sigma)h)\) is affine on \(T\). This is the original masked early fourth refund. No argument assumes \(t\notin R\), as it can be the fourth passive's clock, and no current diagonal is removed from a fit before it is actually matched.

All these word advances include the actual current input. Repetitions with a nonzero seed are handled by the authentic \(q\) relation; seed-zero other sites have zero profile except at the masked exceptional clock(s). The untouched exterior has zero profile and seed even before any cut. No reflected rooted product or entire reflected seventh is used.

#### One exact role adapter

The unchanged fourth-refund suppliers are parameterized only by the numerical role sets. At the split \(100279\), feed \(U=S\cup\{1\}\) to the existing affine/affine, middle and early function. It verifies respectively \(35,210,1680\) roles with products
\([1355,53776,83190], [32148,23832,63073], [4122,67715,17489]\).
For the direct two-exception refunds take \(R\subset U,\ |R|=4\), the two roots in \(U\setminus R\), and for earlier \(e\), all rotated \(T\), \(x\in T\), \(t\in U\setminus T\), and either actual earlier root when masked. At \(100931\) the checked roles are \(630,5040,10080\), products \([27415,61782,64376]\), and hull/profile/cubic denominator products \([57641,59343,95305,27049]\). The second prime is genuinely needed for this compact uniform receipt: the broad \(100279\) two-exception masked table has a zero reduction; no conclusion is drawn from it. Existing proper/seeded-unit suppliers cover all late \(K_T\) rows and the short hull values in the early cut.

The adapter reads the exact tracked source bodies, retaining the original polynomial identities and fixed guards. Only the two-exception prime/ordered fixed role set changes there, with literal reflected zero removed from the exceptional possibilities. The characteristic-zero transfer is the ordinary finite-free ordered-root lift for the proper Lobatto polynomial, with the rational unit held fixed. Every intended component is covered: the first two axes can occur at any physical clocks, but no used denominator or pivot depends on a tableau coefficient. The rank-33 supplier is a full original characteristic-zero membership argument, not a modular comparison of tableau unknowns.

Assertions-enabled replay from the repository root: python -B ai-generated/research/dirk14-pinned-singleton-reflected-closure-replay.py ai-generated/research (in-memory stdin also works). No tracked supplier or legacy selector is changed. These three cases contradict the accrued reflected rank-two invariant fifth when its second axis is only fifth; the genuine-fourth case was already excluded above. Together with the preceding singleton support theorem this proves exactly the asserted \(m\le6\) closure, independent of any forward early-exterior analysis.

## The top endpoint of the actual fifth-invariance guard

**Result.** Three **global numerical** cubic blocks cannot fill a rank-three fifth in either real DIRK14 word orientation. This is the top endpoint of the published invariant-enlargement argument, proved directly here so that it does not rely on interpreting strict inclusion notation. In the leaking one-exterior chart it also excludes an actual two- or three-block cubic opposite six effective cubic blocks. No knot pinning, receiver position, or replay is used.

### Two projected primitive reads

Let \(N\) be a real lower triangular matrix in chronological order, \(X\) a real diagonal clock, \(g\) the seed, and \(S\) the output row. Write \(Jp(x)=\int_0^x p\) and \(\Delta p=Np(X)g-(Jp)(X)g\). Assume the scalar moments \(SX^j g=1/(j+1)\) for \(j=0,1,2,3\). Let \(K\) be \(X\)-invariant, with \(SK=0\), and assume \(\Delta(\mathcal P_4)\subset K\). We prove that the induced image of \(NK\) modulo \(K\) has dimension at least two.

Split \(K\) into its numerical clock blocks. Within each block retain the earliest sequentially independent coordinate reads on \(K\) as pivots, and clear every dependent row using earlier same-clock pivots. Let \(\pi\) take the remaining reads after clearing, and let \(E\) reinsert zeros at the omitted pivots. Thus \(\ker\pi=K,\ \pi E=I\), and both maps intertwine the original and retained diagonal clocks. They follow physical order: the \(i\)-th retained row of \(\pi\) reads only its original coordinate and earlier pivots. In particular \(N'=\pi NE\) is lower triangular. Put \(X'\) for the retained diagonal, \(g'=\pi g\), \(S'=SE\), and \(P=I-E\pi\). Then \(P\) has image in \(K\), so \(SP=0\) and the retained scalar moments are unchanged:
\[
                  S'(X')^jg'=S E\pi X^jg=SX^jg,\qquad j\le3 .
\]
There are at least two distinct **nonzero** clocks with nonzero retained seed. Otherwise \(X(X-a)^2\), with \(a\) the sole such label (or zero if none), would give zero quadrature and positive integral on \([0,1]\).

For any \(p\in\mathcal P_4\) the actual projected defect satisfies
\[
 N'p(X')g'-(Jp)(X')g'
     =\pi\Delta p-\pi NP\,p(X)g \in \pi NK .
\]
No exact row-sum or second-order primitive of \(N'\) is assumed. Let \(a,b\) be the first two distinct nonzero seeded clocks in the retained chronology; choose the first physical retained read at each with nonzero seed. For \(p=X(X-a)(X-b)\mathcal P_1\), its marked input vanishes through the second selected read, including the current diagonal. The defect therefore reads minus the two primitives times their nonzero seed factors. Those two linear measurements have rank two: a joint-kernel \(Jp\) would have double roots at \(0,a,b\), impossible for a nonzero polynomial of degree at most five. Thus \(\dim\pi NK\ge2\).

### Apply only to a true global fifth

For exactly three genuine numerical support blocks of \(d=\Delta X^2\), the columns \(d,Xd,X^2d\) are independent and their span is invariant. They are actual fifths. If \(f_5=3\), set \(K=F_5=d\mathcal P_2(X)\); this is global, not a crop or measurement image. Word order pays \(SK=0,\ \Delta(\mathcal P_4)\subset K\), and the true advance \(NF_4\subset F_5\). Also \(f_4\ge2\) from \(d,Xd\), so \(F_4\subset K\) makes \(\dim\pi NK\le\dim K-f_4\le1\), contradiction. This uses only the genuine word grades. In particular a global three-support cubic forces \(f_5=4\) at the DIRK14 tight seam. The old first-clean role when four global axes have just three preceding seeded axes is **not** covered by this argument.

For comparison, an actual two-support cubic also forces \(f_5=4\) without any knot arithmetic: the two cubic block columns are genuine fourths; causal concentration makes them physical axes. On the first two distinct nonzero seeded passive labels use \(X(X-a)(X-b)\) and its first clock shift, matching each actual hidden mark by those fourths. The two compensated fifth primitive reads are independent by the same double-root test, in addition to the two axes. The required passive labels exist because the DIRK14 live quadrature already gives at least seven nonzero seed labels in either orientation, and a two-axis concentration changes seeds at at most two distinct clock labels.

### A leaking one-exterior application

In the published eleven-dimensional dead pairing, six active local cubic tests in one direction (six **effective** tests if the direction is forward) annihilate the actual opposite fifth individually by its six true \(5+(3+j)\le13\) pairings. Their invariant annihilator has dimension five. If the opposite fifth had rank four, its actual sixth would be its first clock enlargement by the one-gain \(5\to6\) guard. It would fill this invariant five-space, impossible by the established quotient lift into the true sixth-to-seventh band. Thus the opposite fifth has rank at most three and its actual cubic cannot have two or three global blocks, by the preceding arguments. In the unpinned one-exterior chart leakage is automatic and the effective forward cubic count is the actual count. This excludes \((2,6),(3,6),(6,2),(6,3)\) there, not the other support pairs.

## The singleton-exterior fifth hull pays the original rooted square

**Scope.** Use the exact pinned twelve-dead singleton-exterior \(m=6\) residual, with the rank-seven actual reflected fifth clock hull \(B_-=K_-+z_-\mathcal P_4(Y)\subset F_8^-\) from the singleton-exterior proof. Its quotient cyclic representative has all five shared clocks and no exterior component; \(K_-\) is a true invariant fifth of dimension two. The result concerns the original forward rooted square, not a product computed after any coordinate change.

Let \(D\) be the original twelve dead coordinates and \(W=(B_-|_D)^\perp\). This is an invariant five-dimensional direct sum over the numerical clocks. It contains \(F_5^+\) by the genuine \(5+8\) pairings (the forward fifth is already pointwise dead from grade six). At the exterior singleton \(B_-\) has zero read, so its unit vector lies in \(W\), leaving only four dimensions of \(W\) across the five shared clocks. Hence \(W_x=0\) for at least one shared clock \(x\). The actual \(d_x\) vanishes there on every dead row (and already vanishes at its weighted mate).

The **original** rooted square \(d^{\odot2}\) has grade six, is actually dead, and annihilates every local component of \(K_-\) by true \(6+5\) pairing. Each such component is itself a genuine fifth because \(K_-\) is invariant. The five original block sums
\[
                  \lambda_t=\langle (d^{\odot2})_t,(z_-)_t\rangle
\]
have their four moments through degree three zero: \(z_-\mathcal P_3(Y)\subset F_7^-\), since \(z_-,Yz_-\) really are both fifths. Thus \((\lambda_t)\) is on the single constant cofactor line on the five distinct shared labels. One component is zero at the above actual \(d_x=0\), so the entire line is zero. There is no exterior sum because \(B_-\) vanishes at that site. Therefore \(d^{\odot2}\in W\). No other sixth was assumed to have these local zero pairings.

In fact \(F_6^+\cap W\) has dimension four. The true rank-six space \(K_-+z_-\mathcal P_3\subset F_7^-\) is six-dimensional on the dead mask (all these vectors have zero block totals), so its annihilator has dimension six and contains both \(F_6^+\) and \(W\). Their intersection has dimension at least four. If it had dimension five, the actual \(F_6^+\) would equal invariant \(W\), forbidden by the grade-six guard.

If \(k_+=4\) or \(5\), the genuine \(d\mathcal P_3(C)\) has rank four and lies in that intersection by the actual clock advances and invariance of \(W\). Thus
\[
                    d^{\odot2}=d\,h(C),\qquad \deg h\le3 .
\]
All original nonzero cube values agree within each label. Since \(f_5^+=3\) from the singleton-exterior reduction, the actual fourth and fifth are the cyclic \(d\mathcal P_1,d\mathcal P_2\). The result is arithmetic-free and neither assumes nor proves a position for the exterior site.

### The exterior stage occurs by physical stage six

If the exterior first occurs **after** physical 6, every one of physical 2–6 has clock in \(\{0\}\cup S\); numerical unit can only be the literal terminal before any exterior encounter. Their original forward seeds equal one. The uniform-cubic head of \(\texttt{DIRK14-SEVEN-SHARED-BOTH-SIX.md}\) then has exactly its old leading proper clock domain, despite the missing shared block:

* Stop at the earliest deviation from literal zero and distinct active proper stages. A new silent proper row is genuinely fifth-clean, so the actual old short/840/720 comparisons apply. At an equal proper repeat or a silent numerical zero, subtract its earlier same-clock mate (literal origin for zero); the resulting seedless fifth-clean row has all strictly earlier scalar taps killed by the true moments through degree four. Subtracting its earlier same-clock mate makes an unequal proper repeat an active tied raw and falls in the old proper §18.23 tied tests with at most four earlier seeded proper clocks.
* At a nonzero-cube numerical zero the subtraction from the literal origin gives an actual active seedless zero. If there are fewer than two preceding proper seeds, its two positive moments make its cube zero. After three or four proper seeds, the genuine compensated numerical-zero tests end at this raw, so no exterior row enters. After two, this actual raw would be physical 4 and its next actual site physical 5 is still strictly before the exterior. A second zero is made silent seedless by subtracting from the original literal row if silent or by the simultaneous original-row difference if active (the two original nonzero zero-cubes are equal by the just-proved rooted square). An equal proper repeat gives a silent raw; a silent proper repeat becomes an active raw of another clock, impossible since both actual affine cube ratios would equal \(u+s\). In the silent cases true \(Ad=0\) kills the only prior raw tap after scalar separation of \(0,u,s\). Hence physical 5 must be the new actual proper seed, active by the true anchored marked hull. This pays the old after-two numerical-zero comparison without assuming any seed beyond the cut.
* It follows that all five actual physical 2–6 rows are distinct active proper seeds. The true scalar uniform fifth test uses \(Xh(C)\mathbf1\) through that very fifth, \(h\) fixed by the first four proper cube values. The known \(720\)-role marked fifth excludes it. The removed monomial profiles still yield two incompatible actual diagonal equations; the mismatch vanishes at every zero because the original identity \(d^2=dh(C)\) then forces \(d=0\) there, and is nonzero at an actual weighted proper seed. A later exterior read is not used in this cut or in the polynomial recovery.

This puts the exterior by physical 6 for \(k_+=4,5\). The old exact modes already include every required proper tuple; no new calculation. This chronology uses the original square identity and the earlier exact proper-clock tests. It does not close early exterior or the one-/three-forward cases.

## Neither uniform four nor uniform five permits the singleton exterior at physical six

**Scope/result.** Real ordinary order-fourteen DIRK at width twenty, twelve dead weights, the pinned Lobatto live clocks, exactly six dead numerical labels, and exactly one physical exterior site. In the residual \(k_+\in\{4,5\}\) of four or five actual forward cubic support labels, the exterior is **not** physical six. The separately reviewed late-head argument then requires physical two through five. This does not exclude any earlier position, the one-support branch, multiple physical exterior copies, or an unpinned terminal.

Use the already-paid genuine \(F_4^+=d\mathcal P_1,\ F_5^+=d\mathcal P_2\), \(d^{\odot2}=d\,h_*(C)\) with \(\deg h_*\le3\). The square is in the original coordinates. If the exterior is physical six, the first four nonzero stages at physical 2–5 are consecutive distinct active **proper** seeds \(r,s,w,x\), by the reviewed fixed-head first-deviation argument restricted to that cut. In its only after-two active numerical-zero interposition, the raw would be physical four and the genuine next seeded proper comparison physical five, both before the exterior. The after-three zero and proper ties end at the actual earlier raw. No late-exterior state is inserted as a calibration node. Normalize \(\widetilde d=d/(r^3/6)\), and let \(h=h_* /(r^3/6)\), determined by the four actual proper cubes. All original forward seeds through physical six are one. The exterior clock \(\tau\) is active for \(k_+=5\) (the exterior axis belongs to the invariant five-space forcing that support) and silent for \(k_+=4\) (all four support labels have already occurred).

Use the same degree-twelve leading-four profile of §18.24, with \(U=\widetilde d_s\), and the exact monomial removal of §18.50. At an excised root the actual first-four cubes determine \(h\) to be an anchored nonzero monomial. The genuine cyclic fourth/fifth then determine the two global incompatible diagonal ratios for \(h(C)\mathbf1-\widetilde d\) from their first matching seeds. This mismatch is zero at every numerical-zero site and nonzero at a genuine omitted proper seed. The same exact degree-six monic profile \(P_6\) is valid for both cases below.

The literal forward zero lies among the pinned nonterminal labels, so the exterior abscissa is nonzero. It may be a repeated numerical unit before the literal terminal or a different exterior value; the exact gap test includes the unit.

### Two real exterior equations from the same leading-four calibration

**Active exterior, \(k_+=5\).** The actual \(A(C\widetilde d)-\Delta(Xh)\) is a true fifth. Its inputs match through the actual exterior, including the current diagonal, and at literal zero because \(Xh\) is anchored. It reads \(J(Xh)\) on each of the five actual nonzero seeds, where \(J\) is integration from zero. Its quadratic multiplier \(Q_2\) of \(\widetilde d\) is determined by \(J(Xh)/h\) at \(r,s,w\). Thus \(R=J(Xh)-Q_2h\) of degree at most five vanishes at \(r,s,w,x,\tau\). Exact division by the four fixed proper roots gives \(R=(a+bX)P_{\{r,s,w,x\}}\). The explicit affine coefficients are \(b=[X^5]R\) and \(a=[X^4]R-[X^3]P_{\{r,s,w,x\}}b\). A checked whole-quotient unit \(b\) gives \(\tau=-a/b\), since \(\tau\) is distinct from those four proper roots. Its recovered nonzero gaps and \(h(\tau)\) are checked. This requires only a monic linear clock extension of the first-four algebra.

**Silent exterior, \(k_+=4\).** Let \(p_A\) be the degree-four fit of \(h\) on the four active seeds and zero at literal zero; explicitly \(p_A=h-h(0)P_{\{r,s,w,x\}}/P_{\{r,s,w,x\}}(0)\). Let \(p_C=Xh\). The actual exterior is genuinely fifth-clean. At it the degree-four scalar moments and true \(A\widetilde d=A(C\widetilde d)=0\) give
\[
                      Jp_A(\tau)=\delta_\tau p_A(\tau),\qquad
                      Jp_C(\tau)=\delta_\tau p_C(\tau),
\]
since the two scalar fits match every **strict** input and the actual current cube is zero. Eliminating the actual diagonal, without division, yields \(F(\tau)=0\) for \(F=p_CJp_A-p_AJp_C\). As both fits have degree at most four, the coefficient of \(X^9\) cancels: integration divides both leading coefficients by five. Both fits are anchored, so the lowest possible term is cubic, and its coefficient also cancels (the two linear coefficients are each divided by two after integration). Thus **exactly as a degree bound**, \(F/X^4\) is a polynomial of degree at most four. The exterior \(\tau\ne0\), so it is an actual root of this quotient. The checked fourth coefficient is a unit in the *whole* monic \(P_6\)-algebra; this gives a monic quartic extension. It does not require \(h(\tau)=0\), a vanishing sixth read at the exterior, or \(\delta_\tau\ne0\).

In both cases all exterior gaps from \(0,S,1\) are checked in the resulting monic algebras. Thus an exterior numerical unit is already excluded by the gap from \(1\); there is no assumption that it could not be nonliteral.

### The same two actual terminal determinants

The next stage is the actual physical seven. A repeat can only be at an earlier proper clock or at numerical zero (the exterior is singleton). Subtract the actual earlier same-clock seeded mate causally, using the literal origin for zero. This changes the seed of only the current to zero, transports the true flags and leaves its actual diagonal. An equal active repeat has silent cube after subtraction by the original uniformity; an original zero-cube proper repeat can become an active tied raw. Numerical zero is cubic-silent, since all support labels were spent. Otherwise physical seven is one of the two omitted proper clocks, with seeded zero cubic (no assumption on its output weight). All five preceding nonzero seeded sites really occur before this stage.

If the resulting first raw is silent, the six earlier actual seeded slots \(0,r,s,w,x,\tau\) give the nonzero cofactor line by the five scalar moments; a zero cofactor would give a zero word row. The actual zero \(A\widetilde d,A(C\widetilde d)\) reads kill both leading coefficients of the anchored degree-five fit \(p\) to the predecessor cubes, including its active or silent exterior value. Thus \(\deg p\le3\). The true fourth \(A\widetilde d-\Delta p\) makes \(Jp/p\) affine on the active preceding seeds. If the exterior is silent, it additionally gives \(Jp(\tau)=0\) at the **actual** exterior because \(p(\tau)=0\) and the true fourth is cyclic. In either case \(Jp-(a+bX)p\) has five distinct nonzero roots and degree at most four, hence is identically zero. Comparing its lowest term and then each coefficient gives a nonzero anchored monomial. In the silent-exterior case this contradicts its actual nonzero root \(\tau\). In the active case use the usual two incompatible diagonals at the first nonzero read of the mismatch, which is nonzero on an actual omitted proper seeded site and zero at every numerical zero.

For the other two cases use the rank-five true \(F_6=\widetilde d\mathcal P_3+\mathbb Rw_*\). For \(Q\in\mathcal P_2\) take its anchored degree-five fit \(p_Q\) to \(Q(C)\widetilde d\) at the actual six preceding seeded sites. Thus \(p_Q\) fits \(Qh\) at the four proper seeds and fits \(Q(\tau)h(\tau)\) or **zero** at the exterior according to its actual cube. The genuine sixth \(U_Q=A(Q(C)\widetilde d)-\Delta p_Q\) has actual read \(Jp_Q\) on these six stages (including the silent exterior, whose own scalar input now matches). Define \(L_Q\) as follows:

* In the active-exterior case \(L_Q\) is the degree-four divided difference of \(Jp_Q/h\) on the five nonzero active seeded clocks, killing the cyclic cubic part.
* In the silent-exterior case \(L_Q=Jp_Q(\tau)\) is the actual earlier silent sixth read, not a fitted cubic coefficient. Since \(\widetilde d_\tau=0\), this kills the cyclic part even if \(w_*\) at the exterior vanishes.

Each \(L_Q\) is therefore a common scalar times the \(w_*\)-coefficient of the corresponding true sixth. At an active tied raw of clock \(t\), use \(Q_j=(X-t)X^j\), \(j=0,1\), whose marked current input matches even after subtraction. The true \(U_{Q_j}\) read is zero at the actual raw. The difference of its raw and earlier seeded mate ratios removes the cyclic part; hence the determinant of the rows \(Jp_{Q_j}(t)\) and \(L_{Q_j}\) must vanish. With next omitted seeded proper \(\xi\), use \(Q_j=X^j\), \(j=0,1,2\). Its actual current reads are \(Jp_{Q_j}(\xi)-A_{\xi\xi}p_{Q_j}(\xi)\), because all strict fitted inputs match and its true cube is zero. The determinant with rows \(L_{Q_j},Jp_{Q_j}(\xi),p_{Q_j}(\xi)\) is then zero. No unknown diagonal, exterior cube in the silent branch, or \(w_*\) read is ever divided. No later physical stage enters.

### Shared exact holder

Run \(\texttt{python -B ai-generated/research/dirk14-singleton-exterior-physical-six-replay.py ai-generated/research/dirk14-six-proper-current-repeat-replay.py}\) from repo root. The holder pins the old current-repeat provider and its external-clock helper, uses the actual leading-four and \(P_6\) routines once per ordered proper quadruple, and evaluates both terminal tests in their monic linear/quartic extensions. The modular splits are not used to justify any degree or common factor. At \(100931\) the prefix has 360 roles, guards \([28433,28433,55619,28433,28433]\), deflation products \([59814,45244]\). Both cases check \([360,1440,720]\) pivot, tied and omitted roles; the active products (leader, gaps, active value, tied, omitted) are \([17995,85591,74941,49126,66791]\), and the silent products (quartic leader, gaps, tied, omitted) \([30797,87445,70493,3618]\). The split ordered-root algebra and its two monic towers are finite free at the checked prime; the multiplication norms lift to units there. A real solution would evaluate an actual terminal unit to zero. No existing replay file or selector is changed.

## One moving-knot ingress for the unpinned (4,6) and (4,7) pairs

**Result.** In the real ordinary order-fourteen, width-twenty, twelve-dead mask with exactly one exterior label and unpinned terminal weight \(\sigma/56=b_{20}\), the support pairs \((k_+,k_-)=(4,6),(4,7)\) are impossible **outside a finite algebraic subset of the terminal parameter line**. The same generic parameter region also has no exact three-block cubic in either orientation, and seven cubic blocks in one direction force the opposite fifth rank to be at most three. This does not exclude the exceptional parameters. The uniform proof is common to both pairs; it uses one complete split specialization of the moving terminal family and existing local polynomial identities, not a pinned Lobatto ingress for the actual tableau.

### The common uniform carrier

The tracked eleven-dimensional seam identifies the forward effective space with the **actual** dead hyperplane of zero literal-origin read: the sole exterior label is forward zero and its dead indicator reads one at literal row one. No forward cubic component drops. Let \(v\) be the reflected cubic, supported on \(\ell=6\) or \(7\) distinct clock blocks. Its nonzero blocks have nonzero dead restrictions by actual zero totals; their local functionals \(\Pi(f)_x=\langle f,v_x\rangle\) are independent on this eleven-dimensional space and intertwine the original clock. The kernel is invariant of dimension \(11-\ell\).

The forward cubic \(d\) has four blocks, and \(d\mathcal P_3(C)\) is a genuine sixth of rank four in \(\ker\Pi\): the actual \(3+(3+j)\) moments separate its local cubic pairings, and clock advances preserve the local zero. Assume \(f_5^+=4\), so \(F_6^+=F_5^++CF_5^+\) by the true one-gain guard. At \(\ell=6\), its six \(5+(3+j)\) tests would put the fifth, then its first clock advance, in the invariant five-dimensional kernel, impossible. At \(\ell=7\), the fifth's image is at most the constant cofactor line. A zero image forces \(F_6^+\) into an invariant four-space; a nonzero image and its first advance are independent, giving \(\dim(F_6^+\cap\ker\Pi)=3\), contrary to \(d\mathcal P_3(C)\). Thus \(F_5^+=d\mathcal P_2(C)\). The actual \(CF_4^+\subset F_5^+\), on four distinct active labels, gives \(F_4^+=d\mathcal P_1(C)\).

In both cases \(F_6^+\cap\ker\Pi=d\mathcal P_3(C)\): rank five would be either too large for the kernel or an invariant sixth. Every nonzero image of \(F_6^+\) has at least six nonzero components, by its five genuine mixed moments. The **original** rooted square \(d^{\odot2}\in F_6^+\) is supported on only four labels and therefore belongs to this kernel. Consequently \(d^{\odot2}=d\,h(C)\), \(\deg h\le3\), and all original nonzero cubes are equal within each individual clock. Only the cyclic bands and this uniformity are used below.

### The actual first deviation

All numerical clocks except forward zero and the unique literal terminal \(1\) are among the seven distinct real roots of
\[
          P_\sigma(X)=\sigma XD(X)+(1-\sigma)L_7(X),
          \qquad D=L_7'/56 .
\]
They differ from \(0,1\) in the actual unpinned chart. No interval or chronological ordering of these roots is assumed. The first two nonzero clocks, at actual physical \(2,3\), are distinct by the leading two-seed theorem. The physical \(2\) cube is \(r^3/6\ne0\). If physical \(3\) were cubic-silent, its true \(Ad=0\) would kill the only earlier nonzero-clock tap, and the first and second scalar moments would give incompatible diagonals. Thus both are active.

Consider the first departure from distinct active nonzero-clock rows after literal zero. If there is no departure through physical \(6\) there would be five active clocks, impossible. An equal active repeat or a silent numerical-zero copy becomes seedless and fifth-clean by a causal same-clock subtraction from its earlier mate. Up to four preceding nonzero seeds plus literal zero occur; the true scalar moments through degree four kill all older taps at the changed row. Its zero seed then makes the whole word row zero, impossible. An initially nonzero-clock cubic-silent row after just two active labels, whether tied or new, has true \(Ad=A(Cd)=0\). They separate the two nonzero old cubes and kill their individual taps; its two positive scalar moments then give incompatible diagonals. No rooted product is taken after any shear.

The remaining proper-silent types are as follows.

* **After three distinct active labels, tied.** For the actual clean row, the true degree-four marked input \(X(X-r)(X-s)(X-w)\) is zero on the entire cut, including the current copy. Its integral at that tied label is forbidden by the short triple guard, evaluated at every selected label.
* **After three, new.** At the true fifth-clean row \(y\), the degree-four cardinals on \(0,r,s,w,y\) give its actual taps. The two zero reads \(Ad,A(Cd)\) put the three typed cubic taps on the constant cofactor line. This line is nonzero: otherwise all three old nonzero-clock scalar taps vanish (their cubes are nonzero) and just \(0,y\) could not integrate degree two. Therefore the second and third cubes are recovered from \(d_r=r^3/6\) and the three nonzero cardinal/cofactor factors. Reconstruct the actual \(s,w\) rows from their first three/four scalar moments, with the fourth-discrepancy ratio and \(Ad/d\) affine, including the true current \(w\)-tap. The genuine \(Ad(w)\) residual is exactly the first-clean check of §15.10. This argument uses no pinned cardinal assertion for the actual moving tuple.
* **After four, tied or new.** Apply the preserved symbolic first-copy/clean-row calculations of §§15.11–12 and 15.23. A fifth-clean **tied** row has its scalar pools on the five earlier labels \(0,r,s,w,x\) fixed by their actual degree-four primitive. Its true \(A(C-y)d=0\) removes both same-clock taps without assigning a pooled coefficient to the diagonal. At \(y=x\) the prescribed pivot gives an affine third cube and the two padded Sylvesters; at the other three ties the quartic projections use the genuine mixed degree-seven target and its exact tangent relation (the monomial \(T^3 Z^2 W^2\) retained). A **new** fifth-clean row has older taps \(JL_i(y)-\delta_y L_i(y)\), so the two true marked rows eliminate only their common actual diagonal. The fourth-cube equation \(q_0=q_1 d_x\) gives the same finite necessary polynomial even if \(q_1=0\). Its degree-12 norm uses the **exact** \(t^3F_2\) division and one-ghost retention of §15.12, so a finite actual common root above \(F_2=0\) is not discarded. All these polynomial bounds, cancellations and tangent identities are independent of the fixed proper roots; the unit checks below use the moving family.

An active numerical-zero copy at the first deviation must be after **two or three** proper active labels: after four the four true support labels would already be spent. Subtract literal row one to give a genuinely active raw of seed zero. For an after-two raw at physical \(4\), the **next physical row** cannot be another raw. A second active numerical-zero copy has the same original nonzero cube by uniformity, so simultaneously subtract literal row one from the first and the original first from the second, making the second silent and seedless. A silent numerical zero or an equal proper repeat similarly becomes silent seedless by subtracting the literal/matching seed. A silent proper repeat instead becomes a distinct-clock active raw; the affine \(\Delta X^3/d\) takes the same value \(r+s\) on both raws from their positive scalar moments with the two old proper seeds. This would make it constant against \(3r/2\) at the first seed and the checked \(2s\ne r\). At a silent second raw the scalar moments kill its taps to \(0,r,s\), and the true \(Ad=0\) kills its sole remaining earlier raw tap. Thus physical \(5\) is the actual next distinct proper seed \(w\); its genuine degree-four anchored hull has no input through that row and nonzero primitive, so it is active.

* **Actual zero after two.** The affine fourth ratio of \(\Delta[X(X-r)(X-s)]/d\) vanishes at the raw, giving \(H_s=r\,JK(s)/(s\,JK(r))\), where \(K=X(X-r)(X-s)\) and the cube is normalized by \(d_r=r^3/6\). At the zero raw the \(\Delta X^3,\Delta X^4,A(Cd)\) ratios are fixed by the true moments on \(0,r,s\) and the marked \(Cd\) tap (its raw input is zero). Thus the fourth/quadratic ratios are fixed by \(0,r,s\). At \(w\) the three positive moments determine the scalar taps on \(r,s,w\), and the two actual \(\Delta X^4,A(Cd)\) comparisons give the old linear/quadratic resultant in \(H_w\). Its tested nonzero value requires no division by the linear coefficient.
* **Actual zero after three.** The fifth ratio of \(\Delta[X(X-r)(X-s)(X-w)]/d\) is zero at the raw. In the actual normalized older cubes \(1,U,V\), evaluation of that quadratic ratio at zero gives \(b_rUV+b_sV+b_wU=0\), with checked \(b_w\ne0\). The genuine masked scalar input \(X\bar h\), where \(\bar h\) interpolates \(1,U,V\) on the three original proper labels, matches \(Cd/d_r\) on that whole cut. The compensated fifth consequently gives the second zero-ratio equation at the raw. The other retained equation is the true first-three \(Ad\) residual. Substitute \(V=-b_w U/(b_s+b_rU)\), whose denominator is nonzero at any actual \(U\ne0\). Both equations before this substitution are mixed cubics in the three cubics, so after clearing the squared denominator they have degree at most four and exact factor \(U\). Only this actual nonzero factor is removed. The padded cubic Sylvester is the same as the tracked early-zero proof; it does not require a fourth active proper row. The replay's unused fourth proper label is just a formal argument to the prefix provider; only its genuine three-row start is evaluated.

This exhausts the chronological types before the first five distinct active proper rows, without importing an after-four active-zero or fifth-active test.

### A common three-passive moving norm

A rank-four fifth with three genuine invariant fifth axes would have its true sixth equal to the first clock enlargement. Causal same-clock echelon concentration changes seeds at at most three numerical labels and pays the three genuine fifth axes. In the **forward** orientation at least four of the seven moving nonzero nonunit seeded labels survive untouched before the literal terminal, which is the only numerical unit and cannot appear among the first three selected passive knots. In the **reflected** orientation numerical unit comes from the forward exterior zero, whose rows all have seed zero. Same-clock concentration cannot create a seed there, since every contributing row in that block has zero seed. Literal reflected zero is not a nonzero knot. Thus in either orientation the first three distinct nonzero seeded passive knots are actual moving labels, with no premature seeded unit in this unpinned mask. No restrictions on their relative orders or on seedless passive rows are added.

The [universal three-passive calculation](DIRK14-ONE-EXTERIOR.md#the-third-passive-obstruction-has-a-scalar-cubic) uses only three distinct nonzero knots. Its two whole-cut compensated sixths, including its zero-cross branches, give
\[
                    F(a,b,c)=s_1s_2^2-9s_1^2s_3+18s_2s_3=0,
                     \qquad s_j=e_j(a,b,c).
\]
The two additional scalar guards are the ordered-triple multiplication norms of \(F(a,b,c)\) and \(F(1-a,1-b,1-c)\) on the **forward** moving-root family. At the same split specialization the seven roots are symmetric under reflection, and all 35 unordered triple values in either orientation have product \(85155\ne0\). Thus neither norm vanishes identically, and adjoining their zero divisors forbids three invariant fifth axes outside the enlarged finite set. For exact global cubic support three, \(d\mathcal P_2\) already gives three genuine invariant fifth axes; rank three is separately impossible by the [actual top-endpoint guard](DIRK14-ONE-EXTERIOR.md#the-top-endpoint-of-the-actual-fifth-invariance-guard). This excludes exactly three blocks in either orientation, not a strict-prefix count.

Seven opposite cubic blocks put the opposite fifth image on just the constant cofactor line (six mixed moments); its invariant kernel has dimension four. If an actual rank-four fifth had zero image, the first clock enlargement could not grow. If it had nonzero image, the first enlargement has rank-two image, so the common fifth/sixth kernel is an **actual** invariant rank-three fifth, forbidden by the new norm. In the unpinned forward case the quotient lifts inside the literal-origin-zero hyperplane, and in reflection the sixth reconstruction is clock equivariant. Seven blocks therefore force the opposite fifth rank at most three in this same generic region. In particular a two-block opposite cubic, which needs a rank-four fifth by the genuine two-axis double-root test, is impossible there.

### One exact specialization, and the finite qualification

Work over \(\mathbb Z_{(101533)}[\sigma]\), inverting the leading coefficient \(429(8-7\sigma)\), the discriminant of the monic \(P_\sigma\), and \(\sigma-1\). The finite free ordered-root algebras are obtained by successive exact division by each adjoined linear factor. At the **test specialization** \(\sigma=0\), the polynomial is the shifted Legendre \(L_7\), which splits simply at \(101533\) on
\[
         [18761,42331,49697,50767,51837,59203,82773].
\]
None is \(0\) or \(1\); this point need not be an admissible tableau. The holder checks the roots and prime and uses all ordered roles. For the short/prefix/new types it checks 42 ordered pairs, 210 triples, 840 real-role first-clean quadruples, 840 fourth prefixes, and 2520 distinct fifth tuples. The guard/residual products are \([42317,81654,56336,86060,93685,41549,69316]\); the three first-copy Gram determinants and the two final-tie Sylvester products are \([80131,77066,83636,83765,8682]\) on 840 roles each. The two active-zero tests use 210 triples each, with products \([33919,33919,81654,82354,89837]\) and \([44451,63149,42483,80131]\).

For each projected first-copy matrix \(M\) of size \(32\times35\), use just \(\det(MM^{\mathsf T})\). Over the reals it vanishes exactly when \(M\) drops row rank: it is a sum of squares of all maximal minors by Cauchy–Binet. No assertion of that equivalence or of protection at untested nonreal fibres is used. The exact split replay verifies that these three Gram determinants, like the other scalar guards, have nonzero multiplication norms at the test specialization. Hence every such norm is a nonzero rational function of \(\sigma\). An explicit exceptional **divisor description** is the union of the zeros of the numerators and denominators of those scalar norms (including all necessary scalar pivot norms and the two moving triple norms), together with the base leading/discriminant/\(\sigma-1\) denominators. A bad actual ordered tuple makes its corresponding scalar factor zero. The replay does not expand this divisor or identify its roots. No uniform modular pivot, sampled-parameter exclusion, or empty exceptional set is claimed. The old exact profile divisions commute with reduction because their required leading/scalar guards are included; the finite-root retention inside each profile quotient is still the characteristic-zero proof above.

The holder reads the pinned original providers without changing any legacy CLI or evaluating their large unrelated modes. Run \(\texttt{python -B ai-generated/research/dirk14-unpinned-moving-uniform-four-replay.py ai-generated/research}\) from the repository root (or provide the exact holder on stdin). These are generic moving-clock restrictions only; the excluded support pairs and invariant-axis corollaries do not change the unrestricted stage interval.

## The moving one-axis typed scalar test

**Result.** For real ordinary order-fourteen width-twenty DIRK with twelve dead weights, one exterior clock, and the **unpinned** terminal family, an actual single-block forward cubic forces fifth rank four outside a finite algebraic terminal-parameter set. Combined with the generic uniform-four and three-axis proofs, this removes **all** reflected support \(6,7\) in that generic region. Reflected support eight is not excluded here. The proved one-axis test is a forward word calculation; no reflected rooted square is used.

### The physical axis and the real projected rows

The true initial rows \(0,u,v\) are consecutive, seeded and distinct in the forward direction, with \(u,v\) nonzero moving knots. The true cubic \(d\) is nonzero at \(u\), with value \(u^3/6\), and by hypothesis supported on that one clock. Apply the causal same-clock subtraction to concentrate it on its first read (physical two) with no change to the first three real seeds. Carry the actual word and output, not an ordinary rooted product. Write \(N\) for the carried primitive, \(Z=Ne_u\) so \(Z\) is a genuine fourth, and \(g\) for the carried seed. The fourth has rank at least two and cannot plateau at the fifth, so \(f_5\ge3\). If \(f_5=3\), then \(F_4=\langle d,Z\rangle\): \(Z\) cannot be proportional to \(d\), for that would give a pure common invariant line annihilated by the full opposite word, and equality \(F_4=F_5\) is the same forbidden plateau. The actual \(v\)-row first two positive moments give
\[
                       Z_v=-v^3/[6u(u-v)]\ne0,\qquad Z_u=u/2.
\]
These use the real third-row diagonal, not a presumed scalar tap from a later copy.

If \(CZ\) were already in \(F_4\), then \((C-v)Z\in\mathbb R d\). Take the first actual nonzero seeded passive label \(x\ne v\); it may equal the dirty-axis clock \(u\) at a different physical site. There are six untouched moving labels, all before the unique terminal unit. At this passive read \(Z_x=0\). The degree-three \(Q=X(X-v)(X-x)\) has only the possible head mark through the whole cut, so the true fourth discrepancy at \(x\) would force \(JQ(x)=x^3(2v-x)/12=0\), excluded by the moving half-clock guard below. Thus
\[
       F_5=\langle d,Z,CZ\rangle,\qquad
       \Delta X^3=\alpha Z,\quad \Delta X^4=L(C)Z,\quad NZ=T(C)Z
       \quad\text{off the dirty head},
\]
where \(L,T\) are affine and \(\alpha=u(u-v)(2u-v)/2\ne0\) by the actual \(v\)-row and the same half-clock guard. These are identities of true off-head profiles, not ratios at hypothetical donors.

Take the first **three distinct nonzero seeded passive** labels in chronological order, \(v,w,x\). Before/through this cut, every numerical-zero passive or seed-zero passive has \(Z=0\). With at most two distinct earlier nonzero seeded labels the true positive moments one and two kill their seeded tap pools at such a row: its current model terms are zero (by numerical zero or seed zero), and the actual cubic is zero off the head. Thus its cubic monomial discrepancy \(\Delta X^3=\alpha Z\) vanishes. With three earlier nonzero seeded types they are \(u,v,w\), where \(u\) is distinct from the two passive labels and the **only** seeded read at \(u\) is the dirty head (else the third distinct passive label would already have occurred). Use \(Q=X(X-v)(X-w)\). It leaves just the head scalar mark through that row, and its primitive model is zero there by numerical zero or seed zero. Its true discrepancy is \(\alpha Z\) off the head because lower discrepancies vanish there. Hence \([Q(u)-\alpha]Z=0\); \(Q(u)-\alpha=u(u-v)(v/2-w)\ne0\). A seeded numerical-zero copy is not deleted or declared seedless; it can be pooled with the literal zero in the scalar rows since its true \(Z\)-read is zero.

On a selected or repeated nonzero passive seeded row \(i\), normalize each scalar donor tap by \(N_{ij}g_j/g_i\). The dirty head is a separate column of weight \(Z_i/g_i\), since its carried seed is one. All other readings are pooled only across passive rows of the same clock. Through the first passive type \(v\), the scalar degrees zero through two on \(0,u,v\) yield the old row, also at its seeded repeats. Through the second passive type \(w\), the four moments on \(0,u,v,w\) subtract \(\alpha\) in the degree-three row's dirty-head column. The typed determinant is a unit in the moving family away from its tested divisor. Thus the seed-divided \(Z\)-read on each passive label is fixed by its clock, including repeats and also \(w=u\) when the head and passive columns have the same clock. This uniqueness gives the original \(v\)-read even if one reuses its matrix with a fourth column of value zero. The two true affine ratios \(L,T\) are now determined from the actual \(v,w\) reads (their computed nonzero \(Z/g\) is checked).

At the actual \(x\) read, the degree-four row subtracts \(L(x)\) in the dirty-head column, in addition to the earlier \(\alpha\) subtraction. The current scalar tap retains its actual diagonal: \(N_{ii}g_i/g_i=N_{ii}\). In particular at \(x=u\) the literal-head column is **not** combined with the physically current passive column. The computed \(Z_x/g_x\) is the dirty-head tap; earlier raw/zero passives contribute zero to the genuine \(NZ\) comparison, and the other terms use only the already earned per-type seed-divided \(Z\). The checked nonzero residual against \(T(x)Z_x/g_x\) is precisely the old typed-scalar test of §§15.15/16.10. No claim follows about products of carried words.

### Exact moving role cover and the remaining support eight

The holder reuses the exact existing typed solver on the seven distinct moving nonzero clocks, including \(w=u\) and \(x=u\), with no fixed node substituted for an actual head. At the same split Gauss \(P_0=L_7\) specialization \(p=101533\), the receipts are \([42,252,210,210,840]\), guard products \([52519,99877,89870,22915]\), final scalar determinant product \(25932\), and last residuals \([9327,9327,41598]\). In particular the ordered-pair \(\alpha\) unit includes all directed half-clock factors used above. The characteristic-zero ordered-root norm is the same finite-free argument as for the moving uniform-four proof. The additional exceptional divisor only adds the zero/pole sets of these **scalar** guard norms, including the true scalar determinant and last-residual factors; the replay does not expand or classify the roots. The holder is a strict append of the common moving runner and does not change its prior output lines or old suppliers.

At six reflected blocks the actual low-side fifth rank is at most three from the eleven-dimensional invariant annihilator. At seven the moving three-invariant-axis guard gives the same conclusion outside its divisor. Thus a single forward block is impossible in each, and the earlier moving/exact support cuts remove all other forward counts for reflected \(6,7\) in the generic region. At eight reflected blocks the nonzero mixed image of a rank-four forward fifth may have dimension **two**: its first clock advance then gives rank three and a genuine invariant fifth of rank two, not three. The rank-one image would give three invariant axes and fail the moving guard, but rank two survives this argument. No claim \(f_5\le3\) or exclusion of \((1,8)\) is made.

## A moving two-block cubic already pays both fourth axes

**Result.** For real ordinary order-fourteen, width-twenty DIRK with twelve dead weights, exactly one exterior abscissa and unpinned terminal weight, the true forward cubic cannot have exactly two numerical clock blocks outside a finite algebraic terminal-parameter set. No opposite support premise is needed; in particular this excludes \((2,8)\) generically. The same consumer excludes the \((1,8)\) case in which both maximal invariant fifth axes are already genuine fourths. It does not pay a fifth-only axis, exclude that remaining case, or say the exceptional parameters are impossible.

### Why the two invariant axes are genuine fourths

Let \(C\) be the forward clock, and let \(K\) be the maximal invariant subspace of the actual forward fifth \(F_5\). The moving three-passive norm in the preceding proof rules out rank three in \(K\) when \(f_5=4\), outside its finite divisor. A fifth of rank four cannot itself be invariant by the actual one-gain guard.

If \(d\) has exactly two nonzero blocks at \(u,v\), their actual block columns are
\[
         d_u=(C-vI)d/(u-v),\qquad d_v=(C-uI)d/(v-u).
\]
These are independent **genuine fourths**, and their two-dimensional span is invariant. To earn \(f_5=4\), concentrate these two axes causally; the first two distinct nonzero seeded passive labels exist because at least five of the seven moving nonterminal labels are untouched. The inputs \(X(X-a)(X-b)\) and its first clock shift match through the leading cut by the two true fourth axes. The resulting compensated fifths give independent primitive reads on \(a,b\), by the degree-five double-root test, in addition to the two axes. Thus \(f_5=4\). The generic cap gives \(K=\mathbb R d_u+\mathbb R d_v\subset F_4\). This is the only step needed to apply the consumer to an actual two-block cubic; it uses neither a reverse block count nor a rooted square.

More generally, suppose \(f_5=4\), \(\dim K=2\), and **\(K\subset F_4\)**. The true sixth is \(F_5+CF_5\) by the invariant-enlargement guard. The fifth modulo \(K\) has dimension two, one clock exit and no invariant line, so it is \(\bar z\mathcal P_1(C)\) and the projected sixth is \(\bar z\mathcal P_2(C)\). Indeed the kernel of the single exit is one line; a nonzero generator and its clock shift are independent, else their line lifts to an invariant enlargement of \(K\). Use a causal same-clock echelon similarity to make \(K\) two genuine fourth coordinate axes, and denote the passive fifth/sixth profiles after restriction by \(z\mathcal P_1,z\mathcal P_2\). This carries the true forward word only; it neither deletes a row nor assumes a transformed rooted product.

### The three exceptional-clock cases of the actual fourth cut

The sole exterior abscissa in the unpinned forward orientation is numerical zero. Every other nonunit clock is one of the seven distinct moving nonterminal roots; the unique physical unit is the literal terminal. A two-axis concentration changes seeds at at most two numerical labels. Thus the first four distinct nonzero seeded passive labels \(R\), with first three \(T\), are all actual moving knots, before any unit. Even if an axis has a later coordinate or a passive seed repeats, use whole leading cuts.

Set \(K_R=X\prod_{x\in R}(X-x)\) and \(K_T=X\prod_{x\in T}(X-x)\). Their full marked inputs vanish on passive coordinates through the respective current reads. Restore every hidden mark by the true axes. The corresponding compensated sixth and fifth have passive reads \(gJK_R\) and \(gJK_T\). Thus, **through that fourth-passive cut**, the sixth relation is \(z_i q(c_i)=g_i JK_R(c_i)\) with \(q\) genuinely quadratic or lower. Its tested \(JK_R\) values are nonzero on \(R\), so there \(q\ne0\) and \(z_i/g_i\) is constant among all seeded repetitions. A passive nonzero \(z_i\) at numerical zero or at a seed-zero row forces a root of \(q\) outside \(R\). Call these **actual exceptional clocks of this cut**; their fixed role domain is \(\{0\}\cup(U\setminus R)\), \(U\) the seven moving labels. There are at most two. Numerical zero can thus be exceptional even with nonzero carried seed.

* **None.** Fit \(z\) and \(Cz\) on all passive inputs through the fourth read by anchored degree-four scalar interpolants, and restore the two hidden inputs by genuine fifths. Their compensated sixths give the two quadratic-ratio quartics of [the shared four-passive test, §18.42](DIRK14-DEAD-WEIGHT-CLOCK-COUNTS.md#1842-the-shared-four-passive-read-test). Separately \(JK_T/z\) is affine on \(T\) and \(JK_R/z\) is quadratic on \(R\), using seed-divided \(z\)-values. These are precisely the two linear reciprocal rows before the padded Sylvester. The polynomial degrees and clearance of the nonzero \(z\)-reads are the unchanged local identities.
* **One, \(\tau\).** The true fifth \((C-\tau)z\) admits its anchored degree-four passive fit through that whole cut. Its compensated sixth has zero read at the actual exceptional site: its seed is zero, or its clock is zero and the primitive is anchored. Thus both this multiplier and \(q\) vanish at \(\tau\). The two primitive ratios divided by \((C-\tau)z\) are affine on \(R\); the earlier \(JK_T/z\) affine condition is unchanged on \(T\). The checked cofactor row gives the common reciprocal line in the three linear conditions (all four minors nonzero); the actual affine primitive then fails the two tested coefficients. The construction works unchanged at \(\tau=0\), with no division by the seed of the exceptional row.
* **Two, \(\tau,\rho\).** Now \(q\) is a nonzero multiple of \((X-\tau)(X-\rho)\). The earlier genuine fifth \(gJK_T\) gives the exact affine condition
\[
       \sum_{x\in T}\frac{(x-\tau)(x-\rho)\,JK_T(x)}
                              {JK_R(x)P_T'(x)}=0.
\]
Here \(P_T(X)=\prod_{x\in T}(X-x)\). The multiplier of \(q\) drops as a common nonzero scalar. This cofactor comparison includes numerical zero among the two possible roots. It is checked directly, not by importing the older pinned mod-five coefficient.

All primitive compensations here match the actual current diagonal inputs. At the first three passives the compensation is a true **fourth** advance, which is why the theorem cannot apply to a merely fifth-only second axis.

### Exact moving roles and the conditional high-support consequence

The common moving runner adds one shared four-passive test, leaving its first four receipt lines unchanged. It reuses the same field and pinned scalar solver, adding numerical zero to the one-exception selector and directly checking the two-root cofactor. At the same Gauss-seven split \(p=101533,\sigma=0\), the zero/one-exception rows give
\[
 (140,[26424,13353,98342,47175]),\qquad
 (560,[41494,15458,3380,91754,17729]).
\]
The two-exception direct comparison gives 840 roles, product 21782, and the hull denominator product over all fourth sets is 20920. The possible orders are all choices of \(R\) and its last label (the earlier constraint uses only the unordered set \(T\)), with all admissible one- or two-exception labels including zero. The exact finite-free moving-family argument uses the additional scalar \(JK\), pivot and comparison multiplication norms; their nonzero split reductions show their numerators are not identically zero. Add those zeros and their denominator poles to the earlier exceptional divisor. The split is not an actual tableau parameter. Run the same \(\texttt{python -B ai-generated/research/dirk14-unpinned-moving-uniform-four-replay.py ai-generated/research}\) from the repository root.

For the **conditional** \((1,8)\) client, the moving typed proof gives \(f_5=4\) outside its divisor. The eight opposite cubic block tests on the actual eleven-dimensional forward dead, literal-origin-zero space have invariant kernel of rank three. Their six genuine fifth moments give an image of dimension one or two (the cofactor-affine two-space). Rank one would give an independent shifted cofactor in the sixth, making the same rank-three kernel in the fifth and sixth, a forbidden invariant rank-three fifth outside the moving cap. In rank two, the next genuine clock enlargement gives an image of rank three, so the common kernel in \(F_5,F_6\) is invariant of dimension two, hence it is the actual \(K\). It contains the forward cubic, but this does **not** earn the second axis at grade four. If both axes really belong to \(F_4\), apply the proved consumer; if \(K\cap F_4\) has only the cubic line, the fifth-only case survives this proof. Nothing here takes a rooted product in reflection.

## A rank-three one-block forward fifth needs a free knot by physical five

**Result.** In real ordinary width-twenty DIRK14 with one global forward cubic block and true forward fifth rank three, the first five actual physical clocks cannot all lie in the fixed Lobatto set \(\{0\}\cup S\cup\{1\}\). This is a local fixed-head consequence, regardless of later clocks, weights, or diagonals. In particular the exact pinned singleton-exterior residual with \(k_+=1\) excludes a numerical-unit-only exterior, and a genuinely new exterior would have to occur by physical five. No new replay; this is a chronology transfer of the established genuine typed bank, not an assumption that early actual rows are already distinct seeds.

By the leading two-seed lemma the original first three physical clocks are \(0,u,v\) with \(u,v\) distinct nonzero seeded Lobatto labels. Either may be unit, and both are actually available before any normalization. The true \(d_u=u^3/6\ne0\) makes the global cubic clock \(u\). Causally concentrate the actual \(d\)-block at that first head using its same-clock row differences, and normalize all surviving nonzero seeds. This is word and clock transport only. The first three physical seeds remain one. Write \(N,X,g\) for the carried forward word, and \(Z=N e_u\) for the genuine fourth lift from the head coordinate. The actual degree-two row at \(v\) gives \(Z_v=-v^3/[6u(u-v)]\ne0\). Thus \(F_4=\operatorname{span}(d,Z)\) (rank three would equal \(F_5\) and violate the zero-gain fourth guard). The fourth cannot be invariant under \(X\) because the gain to the fifth is one, so \(F_5=\operatorname{span}(d,Z,XZ)\). Off the actual head, the genuine \(\Delta X^3\) is \(\alpha Z\) with
\(\alpha=u(u-v)(2u-v)/2\) by the true row at \(v\); both \(\Delta X^4\) and \(NZ\) have affine ratios to \(Z\).

At any later physical row with zero seed and zero taps to its strict past, all actual word reads vanish, independently of the diagonal. Also, when a seeded repeated row has the same tap vector as its earlier same-clock mate **after pooling only its own diagonal coefficient with that mate's column**, subtraction of the actual earlier mate produces precisely such a zero row: the conjugation adds the current diagonal into that same old column, and subtracts the earlier actual tap row. Earlier rows are unchanged. This is used only at the leading physical rows specified next, not as a general claim that equal-clock rows agree.

**Physical four.** If its seed is zero, the true three scalar moments through degree two on the older distinct physical inputs \(0,u,v\) kill all its strict taps. If it is seeded and its clock is zero or \(v\), its degree-two pools on those same three types agree with the literal-zero row or the actual earlier \(v\)-row (padded by zeros); the preceding exact subtraction kills it. The remaining clock \(w\) is a seeded nonzero Lobatto label different from \(v\); it can equal the head clock \(u\). The four physical types \(0,u,v,w\) give the checked through-\(w\) scalar matrix with the \(\alpha\)-correction in the cubic equation of the **head** column. The nonaxis column at \(w=u\) is kept separate and uncorrected. This actual cubic moment solve determines the \(w\)-row and has its old nonzero determinant and nonzero \(Z_w\).

**Physical five.** If its seed is zero, the same genuine cubic moment system on the four earlier **physical** types is homogeneous. The only correction is again \(\alpha\) on the known head tap \(Z_i=N_{i,u}\), since the actual \(d_i=0\); the current seed contributes nothing. The checked four-column determinant therefore kills all strict taps. If its seed is nonzero and its clock is zero, \(v\), or \(w\), pool the actual current diagonal with the literal zero or the corresponding earlier **nonaxis** mate, including with \(w\) and not the head when \(w=u\). The right side of the same degree-zero through three typed system is the earlier mate's actual right side. That earlier row padded by zeros satisfies the system (its own head correction is identical), so uniqueness gives exactly the pools required for the causal subtraction. The only remaining case is a seeded nonzero label \(x\) distinct from \(v,w\); it may equal \(u\) if \(w\ne u\).

Now the actual \(0,u,v,w,x\) are exactly the earlier checked typed carrier. The affine degree-four scalar correction and \(NZ\) ratio are determined from their true values at \(v,w\); the fourth-degree solve at \(x\) includes the actual current diagonal, and its contribution to \(NZ\) is the diagonal times \(Z_x\), not an older padded read. The existing §15.15 exact \(1260/27711\) final test ranges over **all seven** nonzero fixed Lobatto labels for \(u,v,w,x\), including an early unit and both allowed marked-head repeats. It excludes this remaining row, using the same through-\(w\) pivot. No later exterior clock or weight is read.

Therefore if the live eight-clock family has a single nonliteral numerical unit and no other exterior, the \(k_+=1,f_5^+=3\) singleton branch is already impossible; it is not necessary to treat unit as an arbitrary free value. This does not cover \(k_+=4,5\), an actual earlier new clock, or a rank-four forward fifth.

## The numerical-unit singleton is impossible through six dead labels

**Result.** A real ordinary order-fourteen DIRK tableau of width twenty with twelve zero weights, pinned Lobatto live clocks, and \(m=e+1\le6\) cannot have its sole exterior **physical** site at numerical unit. Here there is exactly one nonliteral unit, and it is dead; \(e\) counts sharing with the seven nonterminal live labels, not with the literal terminal. No other exterior, \(m=7,8\), multiple nonliteral units, or unrestricted width is excluded.

The tracked singleton-exterior result already excludes \(m\le5\). At \(m=6\) it gives \(k_-=1,\ f_5^+=3\), and \(k_+\in\{1,4,5\}\) after the genuine global-three endpoint veto. All actual clocks are now in the fixed set \(\{0\}\cup S\cup\{1\}\); unit is allowed at any early physical position. The independently cleared fixed-head typed argument excludes \(k_+=1\), including an early numerical unit. In the two other cases the singleton-exterior fifth hull pays the **original** square \(d^{\odot2}=d\,h(C)\), \(\deg h\le3\), and the actual \(F_4^+=d\mathcal P_1,F_5^+=d\mathcal P_2\). All original nonzero cubes at a clock agree, and no rooted product is asserted after a shear.

### Actual seeded unit in the forward first-five argument

Start at literal forward zero with seed one. Stop at the first departure from distinct active nonzero sites before or at the fifth such seed. “Nonzero” here includes the actual unit. The initial actual clocks at physical 2 and 3 are distinct from each other and zero by the leading seed lemma. At any new cubic-silent nonzero read, its actual fifth is clean. Use the already verified short, 840, 720 and 1800 first-clean roles: the actual zero and preceding nonzero seed labels and the current clean node are the same proper/unit tuples as in the fully shared seeded-unit ingress. That computation uses only the real scalar taps and true \(Ad,A(Cd)\) and not reflected rooted products or a prescribed output weight.

For an equal active repeat or a silent zero copy, subtract the earlier same-clock seeded row, using literal row one at zero. Its resulting seed and true cubic are zero, hence its true fifth is zero. The genuine degree-zero through four scalar moments kill all strictly earlier taps to the at most five actual distinct earlier seeded sites. This would be a zero word row. For a proper or unit repeat with originally silent cube, subtract its earlier nonzero-cube mate. It becomes a true active seed-zero tied raw. The existing proper and seeded-unit tied comparisons of §18.23 and the completed seeded-unit ingress apply to the same actual prefix: the local equations use only the cyclic fourth/fifth and real matched inputs. They require no unknown weighted read. Case-specific direct ties use the actual seeded mate, not an inverse numerical-gap to the tied clock. Thus no such deviation survives.

It remains an **active numerical zero**. Subtract literal row one to obtain a genuine raw with \(g=0\), clock zero and nonzero cubic. With fewer than two earlier nonzero seeds the two positive scalar moments make its cubic zero. With three or four earlier nonzero seeds the established numerical-zero ratio proofs end at that raw and use only genuine \(A(Cd)\), whose own raw input is zero. If the earlier seeds include 1, exactly the fixed role substitutions below are needed. There is no missed later signal.

With exactly two earlier seeded nonzero clocks \(u,s\), the next physical row must be the next seeded distinct nonzero clock \(t\), even when \(t=1\). If that next site is another active zero, uniformity gives equal original nonzero cube at zero; simultaneously subtract literal row one from the first and the **original** first from the second, so the second is silent and seedless. If it is a silent numerical zero or an equal proper/unit repeat, use the ordinary same-clock subtraction. A silent nonzero repeat instead becomes a distinct-clock active raw, impossible because the two genuine affine \(\Delta X^3/d\) ratios would both equal \(u+s\) from the positive moments on \(u,s\), against \(3u/2\) at the first seed and the pinned \(2s\ne u\). At a silent second raw, genuine scalar degrees zero through two kill taps to \(0,u,s\), and the actual zero \(Ad\) read kills the sole previous raw tap. This deletes the entire word row. Thus there really is a third seeded \(t\); its genuine degree-four marked hull through \(0,u,s,t\) has zero input through that stage (including the one seed-zero raw) and nonzero primitive, so it is active. The old after-two numerical-zero computation may now use this **actual** \(t\). The new roles include \(t=1\), not only \(u=1\) or \(s=1\).

The three numerical-zero detectors use exactly the old algebra. After two, the anchored fourth ratio fixes the second normalized cube, the zero raw fixes the quadratic ratios with \(C d\) masked, and the actual third row has the old padded linear/quadratic residual. After three, the two true fifth zero reads give the same fixed planar comparison and exact factor of the nonzero cubic parameter; no fourth physical row is read. After four, the cubic \(h\) is already the true fit on the four older nonzero labels, and \(X h\) masks the actual zero raw; the old monic first-four norm applies. All roles without a seeded unit are the tracked proper-only checks. Every check containing 1 changes only the fixed assignment of a nonzero numerical knot.

It follows that the first five nonzero rows **actually are** five contiguous distinct active seeds. This alone excludes \(k_+=4\). For \(k_+=5\), \(h\) is the cubic fit of the first four true cubes, with the actual fifth value given by \(h\). Its genuine \(A(Cd)\) comparison has no current-diagonal mismatch against \(X h\) on the whole actual cut. The old dense uniform fifth comparison and exact monomial deflation apply. If the five seeded labels are proper, the original 720-role supplier suffices. If one is unit, the adapter below tests every possible ordinal of that unit and every ordered proper assignment. At an excised monomial parameter the two global genuine cyclic diagonal ratios again disagree at the first nonzero mismatch \(h(C)\mathbf1-d\), which is zero at every numerical zero and nonzero at an actual omitted proper seeded label. This uses no weight sign or placement of the actual weighted zero.

### One exact adapter

Run \(\texttt{python -B ai-generated/research/dirk14-singleton-numerical-unit-replay.py ai-generated/research/dirk14-six-proper-current-repeat-replay.py}\) from the repository root. It pins and composes the existing uniform-cyclic numerical-zero holder, its current-repeat provider and its external helper; no legacy file or selector changes. At split \(100931\), the genuinely new roles are 90 each after two/three (all three actual nonzero labels include 1), and 480 after four. The respective products are
\([37607,37607,71373,54894,91802]\),
\([96690,100674,77778,87184]\) and \(53126\).
The dense uniform fifth has 1800 roles, inherited profile guards \([11877,11877,9945,11877,11877]\), recovery units \([76679,43931,84869,1,1,99385]\), and exact deflation/marked-norm products \([7931,43839,55024]\). The fixed rational node 1 and the ordered proper split-root algebra give the same unit lift as the tracked proofs. Every Laurent degree, homogeneous padding and monomial removal is the old exact local identity before reduction; no polynomial in unknown tableau entries is inferred from a modular fit.

### Seven and eight dead abscissae

Keep the sole exterior physical occurrence at numerical unit. Now let \(m=7\) or \(8\), so the \(e=m-1\) shared labels carry eleven dead sites. The singleton reconstruction gives pointwise reflected sixth silence at the exterior and at unshared live sites, not seventh silence there. The earlier reflected exclusions of \(k_-=2,3,4,5\) use only that silent exterior and the fixed proper/unit clock roles. At \(k_-=1\), the typed ingress earns \(f_5^-=4\). Its invariant fifth \(K\) has rank one or two; the preceding reflected fourth refunds still exclude two (they only require at least five quotient clocks and a silent exterior). Thus either \(k_-=1\) with \(K\) rank one and \(F_5^-=K+z\mathcal P_2(Y)\), or \(k_-=6,7\). In the first case \(F_6^-=K+z\mathcal P_3(Y)\) and its quotient has six or seven shared clocks by the actual invariant-enlargement guard.

**Six reflected components.**
* If the one-block quotient sees six clocks, \(B=K+z\mathcal P_5\) is invariant of rank seven in the true eighth, and \(W=(B|_D)^\perp\) has rank five. The smaller \(K+z\mathcal P_4\subset F_7^-\) gives a rank-six ambient annihilator containing \(F_6^+,W\). Thus \(F_6^+\cap W\) has rank four, as rank five would make the sixth equal to invariant \(W\). The original square \(d^{\odot2}\) annihilates the true local fifth \(K\). Its six quotient pools against \(z\) have five zero moments from \(6+(z\mathcal P_4)\), grades \(6+7\le13\). Since the exterior indicator lies in \(W\), the shared rank is only four, leaving a shared quotient clock with \(d=0\). The one cofactor line is therefore zero and \(d^{\odot2}\in W\).
* If \(k_-=6\), instead use \(B=v\mathcal P_5\subset F_8^-\); its six actual local tests give invariant \(W\) of rank six. The true \(v\mathcal P_4\subset F_7^-\) gives a rank-seven ambient annihilator containing \(F_6^+,W\). The whole sixth cannot lie in \(W\): its genuine clock enlargement within the seventh would either stay invariant or fill invariant \(W\). Thus the intersection again has rank four. The local mixed cubic tests vanish by the genuine moments \(3+3+j\le13\). A common active clock needs two dead dimensions, so at most \(11-e\le5\) shared clocks can be common active. The original square's tests against \(v\) are consequently separated by the five actual moments \(6+3+j\le13,\ 0\le j\le4\), and \(d^{\odot2}\in W\).

Both dead restrictions above are injective for their actual blocks by the zero totals, not by a general eighth-injection claim. The true \(5+8\) pair puts \(F_5^+\) in \(W\); rank four would put its whole first clock enlargement \(F_6^+\) there, which was just excluded in either rank of \(W\). Thus \(f_5^+=3\).

**Seven reflected components (only at \(m=8\)).** If \(k_-=7\), use the seven local \(v\)-tests on \(D\) itself (kernel \(V\) of rank five). If the one-block quotient sees seven clocks, instead restrict to the annihilator of the true local \(K\) and use the seven local \(z\)-tests there (kernel \(V\) of rank four). In the latter case the tests are independent modulo \(K\) by the seven actual quotient components and block-total injection. In both versions the six genuine moments on \(F_5^+\) put its image in the one cofactor line (use \(v\mathcal P_5\) or \(z\mathcal P_5\)). If \(f_5^+=4\), zero image would put the whole sixth in the invariant kernel of rank at most five, impossible. Nonzero image and its clock advance have rank two, so \(F_5^+\cap V=F_6^+\cap V\) is a true invariant rank-three fifth, barred by the fixed proper/unit cap. Hence \(f_5^+=3\).

The forward cubic lies in \(V\), by seven local moments against \(v\mathcal P_6\) or the genuine \(z\mathcal P_6\subset F_9^-\) (and \(K\)). Its original square lies there as well. For the \(v\)-tests only \(11-e=4\) clocks can be common active; for the \(z\)-tests the invariant rank-four \(V\) already bounds the cubic to at most four blocks. The five \(6+3+j\) or \(6+(z\mathcal P_4)\) moments thus kill all square pools. When \(k_+\ge4\), \(d\mathcal P_3\) fills \(F_6^+\cap V\): the rank-four kernel directly gives this, and rank five in the rank-five kernel would make the sixth invariant.

In every case \(k_+=1\) fails the fixed proper/unit typed relation, and two or three blocks fail the actual two-axis or invariant top-endpoint tests. For \(k_+\ge4\), \(d\mathcal P_3\) fills the earned rank-four sixth intersection by genuine shifts. In particular \(d^{\odot2}=d\,h(C)\) for a cubic \(h\) in the original coordinates, and the fourth/fifth are \(d\mathcal P_1,d\mathcal P_2\). The unit-aware first-five proof above now applies verbatim: its true first deviations and marked uniform fifth use these identities, not the bound \(k_+\le5\). This excludes the numerical-unit singleton at \(m=7,8\) without new arithmetic. A genuinely new exterior or multiple exterior copies are not covered.

### Separate averaging corollary

This earlier necessary repetition count is superseded by the [nine-abscissa result below](#averaging-and-exact-source-scope); its argument is retained.

Suppose an original real ordinary width-twenty DIRK14 tableau has at most eight distinct numerical clocks and all genuine forward sixth pures vanish at every original nonzero-weight row. Then **at least two preterminal physical stages have abscissa one**. The tracked latest-live averaging preserves the ordinary identities and sixth silence, keeps the literal terminal weighted, and leaves eight positive Lobatto pools. No preterminal unit would be fully shared, already excluded. With exactly one, that stage would be the sole physical exterior and \(m\le8\), now impossible by the singleton results. Nonnegative weights guarantee the original sixth silence by the rooted square. The [earlier seven-repeat necessary condition](https://github.com/dzhang314/RKResearch/blob/b71028469617832c4c562c46cbafd2e6e4218b80/ai-generated/research/DIRK14-ONE-EXTERIOR.md#separate-averaging-corollary) remains pinned; the proof does not exclude multiple unit copies or change the unrestricted interval.

## One actual cubic axis: a universal three-passive scalar relation

**Scope.** In an actual real twenty-stage order-fourteen DIRK word in the tight stage-count case, suppose the true cubic \(d=\Delta X^2\) has one numerical block and the true fifth has rank three. The first two nonzero seeded head/observer clocks \(u,v\) are distinct; after concentrating \(d\) at its actual first head, \(v\) is the first nonzero seeded passive clock. Assume that three distinct nonzero seeded passive clocks \(v,w,x\) exist, and choose their first actual occurrences in this order. Then
\[
                 \Xi(x)=vw(v+w)+(v^2-4vw+w^2)x=0.
\]
Neither \(w=u\) nor \(x=u\) is excluded. No assumption on intervening unseeded sites, numerical-zero rows, repeats, current diagonals, weighted sites, or fixed knots is needed. This gives a common analytic replacement for the final typed local calculation in the fixed and moving consumers below.

### Actual flags and the entire strict match

Write \(C,N,g\) for the carried clock, primitive and seed, \(\Delta p=Np(C)g-(Jp)(C)g\), \(Jp(X)=\int_0^X p\). Concentrate the initial nonzero \(d\) at the first actual seeded \(u\) by causal same-clock subtraction at its later copies, and normalize surviving nonzero seeds. The strict early rank gains through the fifth grade give \(f_2=0,f_3=1,f_4=2\) in the rank-three-fifth case; this is the stage-rank input to the scalar second-order identity, not an assumption that arbitrary DIRK tableaux have stage order two. The clock-commuting similarities preserve word/exact scalar flags and all actual diagonals; no rooted product is transported. Earlier nonzero seeded clocks before the head can only be numerical zero, so its scalar \(X\)-moment gives \(N_{uu}=u/2\) and its cubic is \(u^3/6\ne0\). Before the first passive \(v\), the only seeded positive-power donor is the actual head \(u\). For \(Z=N e_u\), the actual first and second scalar moments at \(v\) give
\[
 Z_v=-v^3/[6u(u-v)],\qquad
 \alpha=(\Delta X^3)_v/Z_v=u(u-v)(2u-v)/2 .
\]
Here and below the head subscript on a coordinate means the particular physical head row/column, not a numerical pool.

The fourth contains \(d,Z\). A rank-three fourth would be invariant because it would equal the fifth; an invariant rank-two fourth is likewise excluded by the actual grade-four enlargement guard (gain one is below two, [dead-weight counts §3](DIRK14-DEAD-WEIGHT-CLOCK-COUNTS.md)). Thus \(F_4=\langle d,Z\rangle\) and \(F_5=\langle d,Z,CZ\rangle\). On every passive site \(\Delta X^3=\alpha Z\), and the genuine \(\Delta X^4,NZ\) have affine multipliers of \(Z\). Write \(T\) for the affine multiplier of \(NZ\).

Set
\[
 a=u(u-v),\quad s=v+w,\quad m=vw,\quad \ell=v-2w,\quad r=2v-w,
 \quad R=X^2-sX+m,\quad q=XR,\quad k=q(u)-\alpha=a\ell/2.
\]
Strictly before the actual \(x\), **every** seeded passive site has clock in \(\{0,v,w\}\) by the choice of the first three passive labels. The only possibly nonzero input of \(q(C)g\) is therefore its actual head mark, even if \(w=u\) (in which case this mark is zero). Its true degree-three discrepancy gives the single identity
\[
                kZ_i=g_i Jq(c_i)
\]
at every strict passive site. In particular \(kZ_w=Jq(w)=w^3 r/12\). If \(\ell=0\), then \(k=0\) but \(r\ne0\), a contradiction. If \(r=0\), then \(Z_w=0\), yet the true \(\Delta(Xq)\) at that same actual \(w\) would force \(J(Xq)(w)=w^4(5v-3w)/60=0\), which is false. Hence \(\ell r\ne0\) without a half-clock estimate. The anchored degree-two interpolant \(P\) of \(Z_v,Z_w\) on \(0,v,w\) now matches \(Z\) at **all strict passive sites** in the form \(g_iP(c_i)\): at numerical zero or seed zero the identity gives zero, and at repetitions it gives the same seed-divided read. This also covers arbitrary interspersed passive rows physically, with no deletion or assumption \(\alpha\ne0\).

### Earn and eliminate the actual current reads

Let \(L\) be the affine multiplier of the genuine \(\Delta(Xq)\) on passives: it is the multiplier of \(\Delta X^4\) minus \(s\alpha\). Put \(B=J(Xq)-XJq\), \(D(X)=(u-X)q(u)+X\alpha-L(X)\), and \(M=T-Z_u+P(u)\) (so \(Z_u=u/2\)). The genuine degree-three and fourth scalar inputs at the actual current \(x\), with its normalized seed one and diagonal \(\delta=N_{xx}\), give
\[
        kZ_x+\delta q(x)=Jq(x),\qquad D(x)Z_x=B(x).
\]
The latter is the other primitive equation minus \(x\) times the first; the current diagonal cancels. For \(NZ\), the scalar \(P\) matches the entire strict passive cut and has true scalar primitive \(JP(x)\) (degree at most two, \(d_x=0\)). The only differences are the actual head \(Z_u-P(u)\), whose tap is \(Z_x\), and the actual current \(Z_x-P(x)\), whose tap is its own diagonal. Hence
\[
                  \delta(Z_x-P(x))=M(x) Z_x-JP(x).
\]
The same paid reads at \(v,w\) give \(D(y)Z_y=B(y)\) and \(M(y)Z_y=JP(y)\), since \(P(y)=Z_y\). These identities do not assign the head correction to another physical copy at the same clock.

For direct verification the three interpolants and factorization are
\[
\begin{split}
P&=\frac{X[ms+(3m-s^2)X]}{6a\ell},\\
D&=-\frac{a[ms+(4s^2-21m)X]}{10r},\\
M&=\frac{s^3-3sm+3(s^2-6m)X}{6\ell r},\qquad \Xi=ms+(s^2-6m)X,\\
DJq-kB&=-aX^2R\Xi/(20r),\\
MB-DJP&=X^2R(s-3X)\Xi/(120\ell r),\\
B-DP+qD(s-3X)/(6a\ell)&=X^2R\Xi/(10\ell r).
\end{split}
\]
These follow by substituting \(Z_v=-v^3/(6a),Z_w=w^3r/(6a\ell)\), integrating \(q=X^3-sX^2+mX\), and using \(\ell r=2s^2-9m\). In particular the two true equations for \(\delta\) and \(D Z_x=B\) imply
\[
0=\left[(DJq-kB)(B-DP)-qD(MB-DJP)\right](x)
 =-\frac{a x^4 (x-v)^2(x-w)^2\Xi(x)^2}{200\ell r^2}.
\]
No division by \(D(x),Z_x,\delta,\alpha\), or by a gap from \(x\) or \(w\) to \(u\) is used. The constants actually divided by have already been paid. This proves the claimed relation.

### Fixed knots and the moving nonidentity without a new replay

The six proper pinned Lobatto clocks are the roots of
\(D_6(X)=1-27X+225X^2-825X^3+1485X^4-1287X^5+429X^6\).
At a place above \(5\) write \(\pi^6=5\). The polynomial \(D_6(3+X)\) is Eisenstein at \(5\) up to its unit leader: every lower coefficient is divisible by five and its constant is \(99955\), not divisible by \(25\). All normalized roots \(\xi_y=(y-3)/\pi\) are integral units and have the six distinct reductions \(\mu_6\) in \(\mathbb F_{25}\): \(\pi^{-6}D_6(3+\pi X)\) reduces to \(4(X^6-1)\). In particular, for three distinct proper roots,
\[
      \Xi(x)=9\pi(\xi_v+\xi_w-2\xi_x)\pmod{\pi^2}.
\]
If \(b_v+b_w=2b_x\) for their reductions in \(\mu_6\), the fifth power gives \(b_v^{-1}+b_w^{-1}=2b_x^{-1}\), hence \(b_vb_w=b_x^2\) and \(b_v=b_w=b_x\), impossible. Thus \(\Xi\ne0\) on distinct proper triples. With one fixed unit and two proper roots, \(\Xi\equiv1\pmod5\) in each slot. With one zero it is also a unit (\(vw(v+w)\) if \(x=0\), and \(xw^2\) or \(xv^2\) otherwise). These statements concern numerical roles; no zero role is an admissible nonzero passive.

Consequently any orientation whose first three distinct nonzero seeded passive knots lie in \(S\cup\{1\}\) excludes a one-axis rank-three fifth, once the above actual ingress is paid. For the unpinned forward one-exterior chart, the exterior clock is numerical zero, the seven distinct live moving knots are the roots of \(P_\sigma=\sigma XD_6+(1-\sigma)L_7\), and numerical unit is only terminal. The causal concentration changes seeds at only \(u\), so at least six untouched nonzero seeded moving labels are available before terminal; the leading-two-seed theorem gives the true \(u,v\) in physical 2,3. The scalar multiplication norm of \(\Xi\) on the finite-free ordered distinct triple algebra is nonidentically zero by the test specialization \(\sigma=1\), whose simple roots are \(0,S\), all checked analytically above. Form the algebra before removing \(\sigma=1\), inverting only the leading coefficient and discriminant; the actual unpinned domain then omits \(\sigma=1\). Outside the finite zeros of this norm (and its denominators), the same relation excludes \(k_+=1,f_5^+=3\). This is generic only, preserves every historical exact receipt, and neither excludes any exceptional parameter nor supplies a fifth-only axis.

### Exact pinned singleton early consequence

For a genuinely new singleton exterior in the pinned \(m=6\) mask, suppose \(k_+=1\), hence \(f_5^+=3\) by the prior singleton theorem. The actual first physical rows are \(0,u,v\) with \(u,v\) distinct nonzero. In carried coordinates physical four cannot be seedless: its first three scalar moments would kill every earlier tap on \(0,u,v\), so its entire word row vanishes. A seeded zero or \(v\)-copy similarly has its exact degree-two pools equal to that real earlier row; pool its actual diagonal with that mate and subtract the mate causally to get the same zero row. Thus physical four supplies the next genuinely seeded passive \(w\ne0,v\), possibly \(u\). For physical five the true degree-zero through degree-three typed system on the four earlier physical columns has determinant, up to sign, \(k\,vw(w-v)\), nonzero by the proved \(w\)-read: subtract the lower scalar rows from the cubic to obtain the \(q\)-row with only its head correction. A seedless current is therefore a zero word row. At a seeded \(0,v,w\) repeat, pooling the current diagonal at its actual earlier nonaxis mate gives exactly the mate's padded solution; uniqueness and causal subtraction again kill the word. Full \(E_{11}\) forbids all such zero rows. Thus the actual \(x\) is physical five. This reasoning does not treat a repeated head and a repeated passive \(u\) as the same typed column.

If the exterior were outside physical 3–5, the three passive \(v,w,x\) would all be proper fixed Lobatto clocks (there is no second exterior unit), contrary to the fixed guard. Thus the singleton genuinely new exterior is at physical 3, 4, or 5, and its value is a root of the displayed relation with the other two passive labels fixed proper. This is linear in a free \(x\), quadratic in a free \(v\) or \(w\). All physical 2–5 are dead: the head and \(v,w\) are detected already; for \(x\), the following guards also give nonzero \(Z_x\).

At \(\Xi(x)=0\), \(D(x)=0\) would imply \(s^2=5m,\ x=s\), because \(D=-a[\Xi+3(s^2-5m)X]/(10r)\). If \(x\) is free, fixed \(v,w\) have \(s^2\equiv1\pmod5\); otherwise the other fixed proper \(z\in\{v,w\}\) and fixed \(x\) would satisfy \(x^2-5xz+5z^2=0\), also impossible modulo five. So \(D(x)\ne0\), and the actual first displayed factorization gives \(D(x)\delta q(x)=0\), hence the **actual physical five diagonal is zero**. If \(Z_x=0\), the cubic equation forces \(Jq(x)=0\). Here \(\Xi=0\) has \(s\ne0\), \(m=s^2 x/(6x-s)\); substituting in \(12Jq(x)/x^2=3x^2-4s x+6m\) gives \((3x-2s)(6x-5s)=0\). The first case forces \(\{v,w\}=\{s/3,2s/3\}\), already forbidden. The second gives \(24m=5s^2\), impossible modulo five for fixed \(v,w\), or \(10z^2-12xz+3x^2=0\) for fixed \(z,x\), also impossible modulo five. Thus \(Z_x\ne0\). The actual fourth is dead by the sixth mask; the carried fourth still has zero weighted reads since the causal concentration used the original dead \(d\) and the seed normalization is diagonal.

The last paragraph uses only this genuine singleton \(k_+=1\) mask; it does not rule out physical 3–5, assert a nonzero exterior tap, or change any unrestricted interval.

## The moving fifth-only refund closes reflected support eight

**Result.** In real ordinary order-fourteen, width-twenty DIRK with twelve dead weights and one exterior abscissa in the unpinned terminal family, suppose the forward cubic has one numerical block, \(f_5=4\), and the maximal invariant actual fifth \(K\) has dimension two. This combination is impossible outside a finite algebraic terminal-parameter set. The proof needs no opposite support count; it completes the generic \((1,8)\) case left by the genuine-fourth proof. Thus outside the enlarged finite set the reflected cubic has at most five numerical blocks. No exceptional parameter or unrestricted tableau is excluded.

### Pay the true fourth and localize the original products

Use the established unpinned seam: the exterior forward label is \(0\); the seven moving nonzero nonterminal labels \(U\) are distinct; numerical unit is only the literal terminal. The full forward sixth is dead, and \(H=F_7^+\cap D=F_6^++CF_6^+\) has rank six on the twelve dead coordinates \(D\). The physical word still matters on every leading cut.

The single cubic \(d\) is at the actual nonzero head \(u=c_2\). The paid fourth \(Z=Ad/d_2\) is independent of \(d\), since at the leading distinct third seed its read is \(-v^3/[6u(u-v)]\ne0\). Write \(K\) for the two invariant fifth axes, including \(d\). If \(K\subset F_4\), the existing moving four-passive proof applies. Otherwise the second axis is a true fifth only. Indeed \(F_5/K=z\mathcal P_1\) and \(F_6/K=z\mathcal P_2\) by the one clock exit and no invariant line; \(H/K=z\mathcal P_3\). There are at least five numerical components of \(z\) in the quotient: with at most four, its whole shift hull would already equal \(H/K\), lifting to forbidden invariance of \(H\) between the actual sixth and seventh. The image of any genuine fourth has constant multiplier, because its clock shift is still in the passive affine fifth and at least five numerical components detect degree two. Hence \(F_4=\langle d,Z\rangle\) and we can take \(Z\) itself as the cyclic representative. Choose a clock eigenvector \(e\) of label \(t\) for the second line of \(K\), independent of \(d\).

The only single-clock columns of \(H=K+Z\mathcal P_3\) belong to their local \(K\)-block: the multiplier must vanish at at least four other quotient labels. In **original coordinates**, the genuine products \(d^{\odot2}\) (sixth) and \(d\odot Z\) (seventh) are dead and single-clock. When \(t\ne u\) they are therefore multiples of \(d\). In particular every nonzero original dirty \(d\)-read equals \(d_2\), and \(Z\) is constant on those dirty copies. Causally concentrate \(d\) and then \(e\) to physical coordinate axes, removing the head read of \(e\) first if their clocks agree. When \(t\ne u\), subtracting the head from its dirty \(u\)-copies makes both their carried seed and their carried \(Z\)-read zero. The two operations change seeds only at labels \(u,t\). Thus any passive seed-zero site with nonzero \(Z\) now has clock \(t\), whether or not the axes have the same clock. This claims no rooted product after similarity, and uses no reflected rooted product.

### Use the existing four-passive bank with its true fourth refund

Take the first four distinct nonzero seeded passive labels \(R\), with first three \(T\). They are in \(U\): at least five of the moving labels are untouched before the unique unit. Write \(K_I=XP_I\), \(P_I=\prod_{y\in I}(X-y)\), and \(J\) for the anchored primitive. Matching \(K_R\) with the two true fifth axes through the actual fourth passive read pays a sixth with scalar reads \(g JK_R\) on passives. Thus on that cut \(z_i q(c_i)=g_i JK_R(c_i)\) for a quadratic multiplier \(q\). All \(JK_R(x)\) on \(R\) are nonzero (the tracked moving check), so seeded repetitions have exactly the same seed-divided \(z\)-values. An exceptional clock has an actual passive \(z_i\ne0\) with seed zero or clock zero, forcing a root of \(q\) outside \(R\). The localization above gives the crucial role reduction: **if there are two exceptional clocks, they are exactly \(\{0,t\}\)**, and in particular \(t\in U\setminus R\).

Use the genuine fourth-refund cases from [the either-origin single-support argument](DIRK14-SEVEN-SHARED-BOTH-SIX.md#the-single-support-chart-without-a-seventh-seam), with these actual moving knots. All scalar fits below include the actual current input.

* **No exception.** Fit the genuine fifths \(Z,CZ\) by degree-four anchored polynomials on \(0,R\); restore both actual hidden marks with true fifths. Their genuine sixth ratios give the two old reciprocal quartics after imposing the \(JK_R\) row. If the \(K_T\) mark at \(e\) is zero or later than the cut, use only \(d\) for \(K_T\), which earns the old fifth affine row and the already checked moving zero-exception test. With a nonzero mark between the second and third passives, the genuine fourth of \(Q=X(X-x)(X-y)\) at the first two passives \(x,y\), with only \(d\) compensation, gives \(JQ(x)/z(x)=JQ(y)/z(y)\). This is the standard middle refund. With a seeded earlier \(e\) at \(t\notin T\), the first two distinct nonzero seeded **non-dirty** labels through the later of \(e\) and the first passive \(x\) are \(t,x\). Their true fourth hull \(X(X-t)(X-x)\) measures the seed-divided \(Z\)-read at \(e\): it equals \(\chi z(x)\), with \(\chi=J[X(X-t)(X-x)](t)/J[X(X-t)(X-x)](x)\). Fit the genuine fourth \(Z\) on \(0,T,t\) with this actual marked input, correcting only \(d\). Its genuine fifth gives the early affine primitive row. The old degree-seven shifts of the cubic and the two quartics fill the rank-33 space of forms vanishing at the three reciprocal coordinate axes, which contains a mixed monomial in the nonzero reciprocal coordinates.
* **One exception \(\tau\).** The genuine fifth \((C-\tau)Z\) has its anchored degree-four fit through every passive on the fourth cut; restore both actual fifth axes. At the exceptional site its scalar primitive vanishes by its zero seed or numerical zero, as does \(g JK_R\). The two quadratic multipliers therefore have the common actual root \(\tau\). The ratios \(JK_R/((X-\tau)z)\) and the fitted primitive divided by the same profile are affine on \(R\). These are exactly the affine/affine reciprocal rows and quartics of §18.46; their test depends only on \(R\), not on \(\tau\) or an unearned value of \(e\).
* **Two exceptions.** Normalize the true seed-divided profile on \(R\) by \(h(x)=JK_R(x)/[x(x-t)]\). If the \(K_T\) mark is zero or later, the earlier moving two-root affine test applies. If the nonzero mark is middle, the same real fourth ratio on the first two passives is tested directly with \(h\). For an earlier seeded \(e\), if no exception has occurred through the third passive read, the anchored fourth fit \(p\) on \(0,T,t\) uses the same actual \(\chi h(x)\) at \(e\); its compensated fifth requires \(Jp/h\) affine on \(T\). If **any** actual exceptional clock \(\sigma\) has occurred through that cut, a shorter refund avoids fitting the earlier raw. The degree-five \(Q_5=XP_T(X)(X-t)\) matches on the whole cut using only the genuine \(d\)-mark, since it masks \(e\) and all actual seeded passive clocks there. Its compensated true sixth has \(gJQ_5=0\) at that exception, so its quadratic multiplier has root \(\sigma\), like the true \(K_R\) sixth. For the last \(l\in R\setminus T\), subtract \(Q_5-K_R=(l-t)K_T\), where \(l-t\ne0\) is already earned. Dividing on \(T\) shows
  \[
     \left.\frac{(X-\nu)JK_T}{JK_R}\right|_T\ \text{is affine},
     \qquad \{\sigma,\nu\}=\{0,t\}.
  \]
  This degree-two cofactor is checked directly. It needs neither an at-most-one earlier exception argument nor a scalar value of the fifth-only axis at an exceptional raw. The raw at numerical zero may be seeded.

### Exact guards and the scope of the union

The common moving holder reuses the pinned \(\_one\_active\_fifth\_refunds\) and rank supplier, enabling its existing early branch at the existing split place \(101533,\sigma=0\). Its affine/affine, middle and early receipts are respectively \(35/[91593,52542,50444]\), \(210/[99815,28138,32155]\), and \(1680/[46362,93633,8662]\). In the two-root case choose \(R\subset U\), \(t\in U\setminus R\), then either the first-two pair, or the last of \(R\), the first \(x\) in \(T\) for the unmasked early fit, and either other root for the direct sixth. The counts are \(630,1260,840\), with products \([42367,74592,78375]\) and hull/profile/short-cubic denominator products \([20920,25630,72173,95963]\). These may include harmless extra chronological roles; no assumed numerical ordering is used. The five old receipt lines remain a literal prefix.

Add the numerator zeros and denominator poles of these scalar norms to the earlier finite divisor. For the early rank-33 row one may use the real Gram determinant on the 33 nonaxis homogeneous monomials, after the standard degree-seven simplex evaluation. At \(\sigma=0\) every ordered characteristic-zero tuple is real and has rank 33 by its exact split reduction, so that Gram determinant is nonzero there; no claim is made that the Gram itself must reduce to a unit. The rank target and all homogeneous clearances are the old characteristic-zero identities. The resultant, denominator and direct cofactor tests are nonzero at the split as stated. Hence the finite description uses these nonzero algebraic norms, not sampled admissible terminal weights.

Finally, in the eight-opposite-block case the actual eleven-dimensional pairing gives the invariant rank-three annihilator of the eight block tests. The six paid fifth moments allow an affine cofactor image. Zero image is impossible for a rank-four fifth; rank one would yield an invariant rank-three fifth after the actual first clock enlargement, excluded by the earlier moving cap. Rank two earns an invariant rank-two \(K\). The moving typed ingress pays \(f_5=4\) for a one-block forward cubic. The checked two-block consumer and global three-block guard handle the other possible forward counts, since the sum of the effective block counts is at most eleven and the forward cubic is nonzero. This finishes \(k_-=8\), with \(6,7\) already handled by the earlier sections. The earlier [exact five-label exclusion](#exactly-five-tests-would-already-fill-a-forbidden-invariant-band) also applies here, since the unpinned case necessarily has reflected leakage. Thus \(k_-\le4\) outside the combined finite exceptional set. No exceptional parameter is ruled out by this calculation.

#### Independent structural consequence for a finite exceptional analysis

In the hypothetical rank-two **fifth-only** \((1,8)\) flag before the scalar refunds, each block of the effective eleven-dimensional pairing has dimension at least \(\dim K_x+1\). Indeed the actual fourth \(Z\) has a nonzero block pairing \(\mu_x\) with the opposite cubic \(v_x\): seven paid fourth moments put these pairings on the nonzero eight-point constant cofactor line. Exactly one dimension remains beyond those eight local directions and the two axes, at a single clock \(\theta\). On the zero-exterior-total reflected space annihilating \(K\), take the local ratios \(\langle Z_x,w_x\rangle/\mu_x\). Their kernel is the single \(\theta\)-line, genuinely clock-local also in physical reflection by the exact equivariant reconstruction. For \(w\in F_j^-\), \(3\le j\le6\), the \(4+j\) mixed moments through \(9-j\) make the ratios polynomial of degree at most \(j-3\), by the cofactor basis on eight labels. The actual \(v\mathcal P_{j-3}\) supplies the full image, so \(F_6^-=v\mathcal P_3+\mathbb Rw_\theta\) with a true single-clock sixth, \(F_5^-=v\mathcal P_2\) or \(v\mathcal P_2+\mathbb Rw_\theta\), and the zero-exterior-total reflected seventh is \(v\mathcal P_4+\mathbb Rw_\theta\). The leaking seventh is not shifted in this claim. This structural consequence uses none of the new scalar guards.

## The reflected two-block mirror pays the numerical-unit raw

**Additional generic result.** In the same unpinned one-exterior chart, the reflected cubic cannot have exactly two numerical blocks. This is the genuine-two-fourth-axes argument, not a reflection of an ordinary rooted product or of the fifth-only square localization.

With the actual reflected clock \(Y=1-C\), primitive \(N\) in reflected order and seed \(g=b\), the two cubic components at \(\alpha,\beta\) are the genuine fourths \((Y-\beta)v/(\alpha-\beta)\) and \((Y-\alpha)v/(\beta-\alpha)\). Concentrate them by the causal same-clock similarity. The seven originally seeded nonzero moving labels are \(U'=1-U\), with at least five untouched. The unique numerical reflected zero is the literal terminal in forward order and is pure-clean. **Every physical exterior row has numerical reflected unit and seed zero.** Its seed remains zero under the same-clock similarities, even if a true cubic axis is there. Its higher pure reads need not be zero: repeated exterior rows are allowed, not treated as a silent singleton.

The two genuine fourth axes match \(X(X-a)(X-b)\mathcal P_1\) through the first two distinct nonzero seeded passives including the current input. The same three-double-root primitive argument earns \(f_5^-=4\). The checked reflected three-invariant-fifth-axis cap leaves exactly these two invariant axes. The actual passive fifth and sixth are \(z\mathcal P_1,z\mathcal P_2\), and the four-passive proof uses precisely the same genuine fourth compensation of \(XP_T\) and \(XP_R\). For its first four seeded passives \(R\subset U'\), every actual exceptional clock is a seed-zero nonzero-\(z\) read in \((U'\setminus R)\cup\{1\}\). It forces a root of the actual quadratic multiplier, so there are at most two distinct roles. Numerical zero is not a possible exceptional clock here. All zero-, one-, and two-exception fits and reciprocal comparisons are the existing genuine-fourth identities; when present, the numerical unit is only an exceptional **raw** label.

At the same Gauss-seven split \(101533,\sigma=0\), \(1-U\) has exactly the old residue set, by shifted Legendre symmetry. This equality is for the **test place**, not assumed at an actual parameter. The no-exception and all-moving exception roles are already paid. The additional one-exception unit gives \(140/[13353,81797,57644,45539,53000]\); the two-exception pair of unit and one moving label gives \(420/23247\). No \(\{0,1\}\) pair is used. The shared moving runner routes the extra roles to their own receipt, preserving the six previous output lines byte for byte. Add the corresponding reflected ordered-root norm zeros and poles to the same finite exceptional divisor.

On the complement of that enlarged divisor, the reflected cubic has **one or four** numerical blocks: zero is impossible at the true first nonzero seed, two is excluded here, three by the moving invariant cap and top-endpoint guard, exactly five by the automatic unpinned leaking seam, and six through eight by the preceding moving bounds. This is a generic census, not a contradiction in either surviving support or at any exceptional parameter.

## A genuine pinned singleton exterior through eight dead labels has only finitely many possible values

**Result.** For real ordinary order-fourteen DIRK at width twenty with twelve dead rows and the pinned Lobatto live inventory, suppose there is exactly one physical exterior stage, at a genuine numerical abscissa \(\tau\notin\{0\}\cup S\cup\{1\}\), where \(S\) is the proper Lobatto set. For \(m=7,8\) dead labels (hence \(e=m-1\) shared labels), its \(\tau\) must belong to a finite algebraic exceptional set. Below is one divisor description using existing exact gates, with no new arithmetic. The prior \(m\le6\) arbitrary-singleton and \(m=7,8\) numerical-unit singleton exclusions remain distinct. This does not give the roots of the divisor or exclude an actual exceptional \(\tau\).

### The already paid reverse to forward argument has no fixed exterior input

The one-exterior reconstruction pays the extra degree-seven scalar moment for true reflected sixths. It annihilates the exterior total, hence the actual read at the singleton, which is a single physical site. This argument used distinctness from the seven nonzero reflected live knots, not the exterior's numerical value or origin status. Hence neither the original reflected seed nor any true reflected read through grade six sees this stage. The reflected first-four refund argument and the exclusions of reflected supports two through five keep exactly their old fixed proper/early-unit **seeded** roles and fixed possibly active raw roles; the free exterior is silent, not a new raw root.

Apply the structural portions of the audited \(m=7,8\) unit analysis, stopping before its forward fixed-knot contradiction. The cases are:
* \(k_-=6\): \(v\mathcal P_5\) gives six independent actual dead local tests at grade eight, with invariant annihilator of rank six and an earned rank-four intersection with the actual forward sixth. Among the eleven shared dead sites, at most \(11-e\le5\) clocks are common active, so the five \(6+3+j\) mixed moments separate all original square tests.
* \(k_-=7\): the seven local \(v\)-tests give invariant kernel of rank five. The six fifth moments give at most the cofactor line; a rank-four fifth would lead to an invariant rank-three fifth or invariant sixth. The fixed three-axis obstruction here is replaced by the already tracked **pinned one-genuinely-exterior** three-axis obstruction, which covers only this actual root situation and uses its own fourth passive check. The square tests again see at most \(11-e\le4\) active shared labels.
* \(k_-=1\): fixed reverse typed ingress, the true invariant-fifth cap and the already paid reverse fourth refunds leave rank-one \(K\). The actual \(F_5^-/K=z\mathcal P_2\) has six or seven quotient components on the shared labels. At six, \(K+z\mathcal P_5\) is a rank-seven true eighth clock hull; the forward invariant annihilator has rank five, with rank-four true sixth intersection. It contains the exterior axis, leaving only four shared dimensions; a missing \(d\)-block kills the five-moment square cofactor line. At seven, the annihilator of local \(K\) and the seven \(z\)-tests has rank four. The six true fifth moments against \(z\mathcal P_5\) yield the same cofactor/three-axis debit (use the pointed pinned one-free-knot cap as above), and the true \(z\mathcal P_6\) pairing puts the cubic in this rank-four kernel. Five true square moments then suffice.

Here \(k_+=2\) needs two **genuine fourth** cubic axes, hence forces \(f_5^+=4\) by the two-passive primitive rank test; \(k_+=3\) cannot give a true rank-three invariant fifth. In each surviving forward case \(f_5^+=3\), and either \(k_+=1\) or \(k_+\ge4\) with
\[
            F_4^+=d\mathcal P_1,\qquad
            F_5^+=d\mathcal P_2,\qquad d^{\odot2}=d\,h(C),\quad \deg h\le3.
\]
These are original square and actual word statements. The three-axis cap invoked with \(\tau\) free is the tracked fourth-passive **one free exterior knot** theorem in DIRK14-ONE-EXTERIOR.md, not a specialization of the fixed-knot cap (the former is unconditional at genuine \(\tau\)). It needs the six originally seeded proper labels, exactly one additional value and the unique literal unit, which are all present. The reflected cap remains fixed because the exterior seed is zero.

### One specialization pays a finite set of genuine scalar clock guards

In the one-forward-block case, the true three-passive relation \(\Xi=0\) is earned from the actual first two distinct nonzero seeds and first three distinct nonzero seeded passives after causal head concentration. Before the literal terminal, at least five surviving seeded proper labels are untouched, so the required passives are available. Their first three distinct values are in \(S\cup\{\tau\}\). If they are all proper, the fixed three-passive guard already forbids them. Otherwise the scalar polynomial \(\Xi\) of that ordered role is nonzero at the **test** value \(\tau=1\) by the fixed proper/unit three-passive guard. This gives finitely many possible values without assuming a fixed half-clock identity for the actual free knot.

In the cyclic uniform case use the same first-five forward argument as the pinned numerical-unit proof, with its actual nonzero seed labels in \(S\cup\{\tau\}\). A nonliteral unit is not present in the actual genuine-exterior case. Every required leading chronological type is a tuple of distinct nonzero labels (plus zero and perhaps one specified tied copy); no tuple ever uses both \(\tau\) and a separate early numerical unit. To specify a nonzero divisor in the free variable, take the following existing rational clock guards for every actual numerical role, replacing the unit role by a formal \(T\). If the exterior has not yet appeared, use the already fixed all-proper role.

1. **Short and first-clean.** Clock gaps, the directed half factor \(2s-u\) in the after-two raw comparison, the anchored short primitive reads, and the first-clean scalar/two true marked comparisons of §§15.10 and 15.23. The first clean after four uses the actual degree-four cardinals and removes only its current diagonal; the \(q_0=q_1D\) elimination needs no \(q_1\) inverse. Its degree-12 prefix quotient and the retained finite branch over \(F_2=0\) are exactly the tracked \(t^3F_2\) division and padded one-ghost comparison, proved algebraically for distinct knots in the moving uniform proof. The exact proper/unit specialization receipts include \(840/90187\) and \(1800/44698\), as well as the proper-only \(720/64359\). The half factor is also nonzero at the unit specialization: proper roots are not \(1/2\), since \(D_6(1/2)=-5/64\), and are not \(2\).
2. **First tied silent copy.** Use the genuine first-copy comparison with its actual reused clock and pooled current diagonal, not the disjoint-clock fit. The untouched first-copy projective mode has all 840 ordered four-tuples (its 720/120 split) and five relevant fixed rank/Sylvester tests. For a rank test one can choose the real Gram determinant of the same projected 32 by 35 coefficient matrix as in the common moving proof. It is nonzero at the proper/unit specialization by the old exact original-matrix full-rank test; it need not reduce to a unit as that same Gram. Its homogeneous degrees, clearance and tangent relation are insensitive to replacing one distinct unit knot by \(T\).
3. **Actual numerical zero after two or three.** Keep exactly the existing local provider with the true third seed after two; the after-three provider stops at the raw itself, with no extra fourth active row required. The simultaneous original-row shear and true \(Ad\) remove at most one intervening raw. The old linear/quadratic and cubic Sylvesters, their actual coefficient guards and exact nonzero factor removal use only the earlier distinct nonzero labels and the matched current reads. Each proper/unit specialization is covered by the old proper roles and the two 90-role mixed-unit arrays.
4. **After four and the marked fifth.** The true cubic fit \(h\) is determined on the four preceding cube values, and \(Xh\) masks the actual zero raw or matches the actual fifth input as appropriate. Use the existing monic first-four profile, its exact anchored-monomial deflation, and the corresponding quotient norm. The discarded profiles are justified by the original rational identities of the shifted monomials, with multiplicities \(1,2,3\) proved before reduction, not by assuming \(T=1\). The length-six retained quotient, denominator nonzero guards, and both the 480 mixed-unit after-four roles and 1800 mixed-unit marked-fifth roles are precisely the fixed specialization of the same local polynomial comparisons. No later raw, receiver clock, or omitted-seed tap is used by the uniform marked fifth. In particular the dummy omitted proper label in the shared profile routine enters no such scalar comparison.

The ordinary untouched proper and unit-aware exact holders already show every chosen scalar guard nonzero at \(T=1\) for its proper-root assignments. Their analytic degree and exact division arguments precede numerical specialization; where an actual leading coefficient is used, include it among the guards. For each clock-role evaluation, view these guards as rational functions over the splitting field of the fixed proper Lobatto polynomial. Include numerator zeros and denominator poles, including all fixed leading and pivot guards, of their product. Every factor is nonidentically zero by the unit specialization (for a real Gram, by real nonzero rank there). This is a finite algebraic divisor; if desired take the field norm to get a rational-coefficient numerator. This argument does not substitute an arbitrary tableau parameter into a finite field. No new exact evaluator is required.

### Apply the actual chronology outside that set

Outside the divisor, stop at the first deviation through the fifth distinct nonzero seed. At an equal active repeat or silent zero, the genuine scalar moments kill the true zero-seed, zero-cube row after the exact same-clock subtraction. At a tied silent nonzero copy or new silent nonzero row, its real cyclic fourth/fifth read pays the first-copy/first-clean comparisons above. At an active numerical zero the actual earlier matched seeds and—only in the after-two case—the genuine next nonzero seed satisfy the same ratio gates; none of these proofs orders the real clock values. Therefore the first five nonzero sites are contiguous distinct active seeds. Their true cyclic marked fifth is impossible by the last guard: \(Xh\) matches it including the actual current input. At an excised nonzero anchored monomial the mismatch is zero at numerical zero and nonzero at an actual weighted proper site (the forward pure is dead); the two global true primitive diagonals disagree at its first nonzero read, as before. The argument is independent of the total number of active forward cubes once the original true square and cyclic flags are paid.

The one-forward-block and cyclic cases exhaust the true fifth rank-three bank above. Thus a genuine singleton exterior with \(m=7,8\) can survive only on the specified finite algebraic set. No genuinely new exterior abscissa in that set, multiple physical exterior copies, other masks, or unrestricted width conclusion is claimed.

## The generic unpinned \((4,1)\) pair uses the existing uniform-four test

**Scope.** In real ordinary order-fourteen width-twenty DIRK with twelve dead weights and exactly one exterior abscissa in the unpinned family, \((k_+,k_-)=(4,1)\) is impossible outside the finite divisor below. This reuses the existing moving forward uniform-four comparisons; there is no new residue calculation, exceptional-weight exclusion, or general one-reflected-block closure.

Let \(D_0=d\mathcal P_3(C)\) for the original forward cubic with four labels. It is an invariant rank-four genuine sixth. If \(f_5^+=4\), either the fifth equals \(D_0\) and is invariant with one gain, or \(F_6^+=D_0+\mathbb R f\) for a true fifth \(f\) outside \(D_0\). In the latter case the genuine \(Cf\in F_6^+\) makes the whole sixth invariant. Both are forbidden by the actual band guards. Thus \(F_5^+=d\mathcal P_2\) and \(F_4^+=d\mathcal P_1\), by the actual clock lifts and strict fourth-to-fifth growth.

On the reflected side the leading actual two nonzero seeds and the first three distinct nonzero seeded passives of the single-cubic typed test are all in \(1-U\), where \(U\) is the seven moving forward knots. Reflected numerical unit is exterior and seed zero, including after same-clock concentration. Apply the universal \(\Xi\) relation to these reflected knots. Its ordered-triple multiplication norm for \(\Xi(1-a,1-b,1-c)\) is nonzero at the **test** value \(\sigma=1\): the actual test set becomes \(1\cup S\), by reflection symmetry of the six proper Lobatto roots \(S\), and all its distinct triples were proved nonzero by the five-Eisenstein argument. Form this norm before deleting \(\sigma=1\), with the leading coefficient and discriminant inverted. Its numerator zeros and denominator poles, together with the prior moving three-axis and uniform-four divisor, are the precise additional qualification here. Consequently \(f_5^-=4\) outside that divisor.

The reflected maximal invariant fifth \(K\) contains the one-block cubic and has rank \(r=1\) or \(2\) by the existing moving three-axis bound. Its cyclic fifth modulo \(K\) is \(z\mathcal P_{3-r}(Y)\), \(Y=1-C\), and its genuine sixth is the first clock enlargement. The quotient support has at least \(7-r\) labels: with at most \(6-r\), the sixth or its next clock enlargement would already be invariant inside the genuine sixth-to-seventh band. Thus the reflected clock hull \(B\) of the fifth has rank at least seven. Every block has zero total and the literal reflected origin remains zero, because the actual fifth has these properties and each local clock component preserves them. The equivariant dead restriction therefore identifies \(B\) with a rank-at-least-seven subspace of the dual of the **actual** eleven-dimensional forward dead hyperplane (literal-origin read zero).

Use the original forward \(d\) and \(d^{\odot2}\), of grades three and six. Both kill every local \(K\)-component by their actual mixed pairings with the genuine reflected fifth. For \(d^{\odot2}\), the actual consecutive reflected columns \(zY^j\) through \(j=5-r\) are paid: the shifts through \(3-r\) already belong to the true fifth and two further shifts are true sevenths, giving \(6+7\le13\). These are at least four moments on the at most four supported clock blocks of the square, so all its local \(z\)-pairings vanish by Vandermonde. The same grades, with \(d\) in place of \(d^{\odot2}\), kill all local \(d\)-pairings. In particular, their annihilation is of the whole clock hull, not only of its first few genuine shifts. The invariant annihilator \(B^\perp\) contains \(D_0\) and \(d^{\odot2}\); its rank is at most \(11-7=4\). Therefore \(d^{\odot2}=d\,h(C)\), \(\deg h\le3\), in the original forward coordinates.

This is exactly the original uniformity and the two cyclic bands used by the tracked moving uniform-four actual first-deviation proof. That local proof reads only those forward columns and fixed moving-root units: with four total active labels it excludes each true deviation before or at the fifth distinct nonzero seed, which would otherwise be active. Neither its proper/tied/numerical-zero role tests nor their divisor depend on whether the opposite cubic has one, six or seven blocks once the uniformity is paid. There is no reflected rooted product.

## Generic unpinned \((1,1)\) fills all eight dead labels

**Necessary condition only.** In the real width-twenty ordinary DIRK14 twelve-dead unpinned one-exterior chart, outside the already used moving divisors including the reflected \(\Xi\)-norm, a \((1,1)\) pair forces \(m=8\). If such a pair exists, there are exactly two or three original physical numerical-zero rows, all dead. This does not exclude \(m=8\) or an exceptional terminal weight. No new arithmetic.

The one-axis typed relation in each orientation gives \(f_5^\pm=4\), using the reflected test specialization \(1\cup S\) as in the generic \((4,1)\) proof. Both maximal invariant actual fifth spaces \(K_\pm\) contain their own cubic and have rank at most two by the moving three-axis cap. The true forward two-fourth and fifth-only refunds exclude rank two on the forward side. Thus \(r_+=1\) and \(r_-=\dim K_-\in\{1,2\}\).

Work in the actual eleven-dimensional dead pairing: forward literal-origin-zero hyperplane against reflected zero-exterior-total dead restrictions. Reflection is clock-equivariant on that subspace; all reflected fifths and their local clock components are there. The possible block labels in the common forward clock are \(U\cup\{0\}\); the true literal terminal contributes no block. The one-exit argument gives \(F_5^\pm=K_\pm+z_\pm\mathcal P_{3-r_\pm}(C)\). The quotient spectral support has at least \(7-r_\pm\) components: otherwise the actual sixth or its first clock enlargement would be invariant within the actual seventh. Both complete clock hulls therefore have rank at least seven in the paired spaces.

Each local \(K\)-component is a genuine fifth and pairs to zero with the opposite fifth at its own label. For the genuine cyclic representatives let \(\mu_x=\langle(z_+)_x,(z_-)_x\rangle\). The \(5+5+j\le13\) tests with \(0\le j\le3\), together with the clock shifts already within the actual two fifths, give all moments through \(9-r_+-r_-\). This uses only real mixed word tests. If \(\mu=0\), the two full clock hulls are locally orthogonal, impossible since their ranks sum to at least fourteen in dimension eleven. If \(r_-=1\), the eight moments already force \(\mu=0\). Hence \(r_-=2\). The seven moments then put the nonzero \(\mu\) on the **full-support** eight-point cofactor line. In particular no effective dead clock block is missing.

Write \(n_x\) for the effective dead block dimension and \(r_{\pm,x}\) for the local \(K_\pm\)-ranks. Nonzero \(\mu_x\) means \((z_+)_x\) is independent of the local \(K_+\); both annihilate the local \(K_-\). Thus \(n_x\ge r_{+,x}+r_{-,x}+1\). Their sum is exactly \(1+2+8=11\), so equality holds in every block. The forward cubic clock and reflected cubic clock both correspond to nonzero forward moving labels (their first genuine nonzero seeds). Hence \(r_{+,0}=0\) and \(r_{-,0}\) is zero or one according to whether the second reflected invariant axis has forward label zero. The effective exterior dimension is \(n_0=1+r_{-,0}\). Its actual physical size is \(n_0+1\), because the literal forward zero read is omitted in the effective hyperplane. This gives the count two or three; every other moving label has at least one actual dead row, so \(m=8\).

## Four reflected cubic labels fail outside a finite moving divisor

**Result.** In real ordinary order-fourteen width-twenty DIRK with twelve dead weights and exactly one exterior abscissa in the unpinned terminal family, the genuine reflected cubic cannot have exactly four numerical support labels outside the finite divisor below. There is no opposite support or singleton-exterior assumption. This is an actual reflected word proof, with no reflected rooted product. It does not address the exceptional parameters or a count of dead labels.

### True cyclic grades and the first actual clean seed

Use the reflected order, clock \(Y=1-C\), primitive \(N\), and seed \(g=b\); put \(v=\Delta Y^2\). Four support blocks make the invariant \(v\mathcal P_3(Y)\) a genuine rank-four sixth subspace. If the actual fifth has rank four, it is either this invariant space (forbidden one-gain invariant fifth) or has a genuine \(f\) outside it. Then \(F_6^-=v\mathcal P_3+\mathbb R f\) is invariant, since \(Yf\in F_6^-\), also forbidden. Thus \(F_5^-=v\mathcal P_2\), and \(F_4^-=v\mathcal P_1\) by the two independent true fourths and strict fourth-to-fifth growth.

Causally concentrate each of the four actual cubic blocks at its first nonzero read. The similarity commutes with the clock and transports the primitive, seed and genuine word flags. It is not a claim about any rooted product. All original nonzero nonliteral seeds are at \(U'=1-U\), the seven reflected moving labels. Numerical reflected zero is unique and literal. Every physical exterior row has numerical reflected unit and seed zero. This remains true under the similarity, **however many physical exterior unit rows** occur. If the exterior block is active, exactly one of them is now its genuine zero-seed cubic axis; before it or after its concentration, every other exterior row has zero \(g,v,Yv\). Such rows may have other word reads. No row is deleted.

At least three moving seeded labels are untouched, so take the first actual nonzero seeded nonaxis row \(y\). It is truly fifth-clean. Before it, the only nonzero seeds away from literal zero are the genuinely seeded cubic axes. A seed-zero nonaxis, exterior or not, has zero in each marked input \(g,Y^j g,v,Yv\). The first two nonzero seeds are the real physical \(19,18\) by the leading-two-seed theorem; their different clocks and earlier chronology leave their seeds unchanged. Normalize all surviving nonzero seeds. Short anchored hulls through the clean \(y\) (degree at most four, including its own input) rule out seeing at most three distinct nonzero seed labels through it. The one-, two- and three-label primitive guards are the analytic one-label value and the already checked moving short tables. Thus at least three earlier axes are seeded; if there are exactly three, \(y\) differs from all their numerical labels. The actual first cube is \(u^3/6\) at the first nonzero seed \(u\).

### The old three local branches, with a genuinely raw unit role

Use the established [either-origin four-support proof](DIRK14-SEVEN-SHARED-BOTH-SIX.md#the-three--and-four-support-reflected-cases-for-either-origin) and its exact grade and homogeneous factor identities.

* **Three earlier axes.** All are seeded. The five physical input types \(0,u,s,w,y\) have the genuine degree-four cardinals at the clean seed. The actual \(Nv,N(Yv)\) rows there fix the two older cubes relative to \(u^3/6\), and the true third-axis read fails the earlier first-clean residual. A fourth axis after the cut contributes nothing.
* **Four earlier axes, all seeded.** The actual first clean \(y\) is either tied to a seeded axis or new. The tied test uses the same-clock pooled diagonal and actual \(N(Y-y)v=0\), as in the existing first-copy Gram/Sylvester cases. The new test removes only the true current diagonal from its two marked rows, retaining the old padded finite degree-12 branch even when its recovery pivot is zero. All selected nonzero knots in these two all-seeded cases lie in \(U'\). No unit is a selected seed.
* **Four earlier axes, one seed zero.** It is the third or fourth *axis in chronological order*, not necessarily an immediate physical row, since the actual first two axes were seeded. Let \(\xi\) be its numerical label. Here \(y\) is distinct from all three seeded axes but can equal \(\xi\) if \(\xi\) is a moving label. It cannot equal exterior unit, since the unit is seed zero. The scalar cardinals at \(y\) use only the real seeded inputs including its current one. The paid \(N(Y-\xi)v=0\) removes the one zero-seed marked tap, including in the tied role \(y=\xi\), without a diagonal or unknown-pivot inversion. The established zero-seed third-axis elimination and zero-seed fourth-axis padded degree-\((2,3)\) Sylvester apply to these inputs. Other raw exterior unit copies have zero marks, not extra active axes and not fictional seeded donors.

All identities act on the whole actual strict cuts and the genuine current row. Seed-zero sites can be absent only from the indicated marked inputs. The tests never assert a full zero state at such a site, and do not need a uniformity hypothesis on original cube values.

### One exact shared role enlargement

At \(\sigma=0\) the shifted Legendre seven roots give the same residue set in either orientation at \(p=101533\). The earlier moving short, first-clean and first-copy receipts check all of the required all-seeded roles on this split, including the 840/2520 first-clean tuples and the actual projected Gram/Sylvester rows. The corresponding **reflected** ordered-root norms are nonidentically zero at that same test value; no numerical symmetry at a different \(\sigma\) is assumed.

For the two zero-seed comparisons, the shared runner extracts the unchanged polynomial bodies of \(\texttt{reverse\_four\_axis\_seed\_guards}\). It chooses three ordered seeded axes from \(U'\), the distinct zero-seed axis from \(U'\cup\{1\}\) outside those three, and the true \(y\) from the four remaining moving labels. Each branch has \(210\cdot5\cdot4=4200\) roles; products are \(55687,97187\) at the same split. At the unpinned actual parameter the fixed role \(1\) is distinct from all moving knots. Include zeros and poles of the required clock-only pivots, denominators, degree leaders and nonzero comparison norms, with the existing base leading/discriminant guards. Real first-copy rank can use its earlier scalar Gram; all relevant Gram and resultant tests were paid at the split. No unknown tableau coefficient is specialized to the residue field.

The canonical moving runner is a literal append to its predecessor, with seven prior stdout lines byte-identical and one new receipt. This section excludes only the specified four-block case on the complement of the enlarged divisor.

## The moving reflected fifth-only refund excludes generic (1,1)

**Result.** In the real ordinary width-twenty order-fourteen DIRK twelve-dead unpinned one-exterior chart, the true reflected fifth cannot have an invariant rank-two part when its cubic uses one numerical clock, outside a finite algebraic terminal-parameter set. The same conclusion on the forward side was already proved. Together the two exclusions rule out \((k_+,k_-)=(1,1)\) outside the enlarged divisor. They do not rule out a reflected one-block cubic against an arbitrary other forward count, or any actual exceptional terminal weight. The earlier generic occupancy proof remains true on its weaker divisor complement.

### Actual reflected bank and the full two-exception transfer

Use the actual reflected clock \(Y=1-C\), primitive \(N\), and seed \(g=b\). The seven originally nonzero seeded moving knots are \(U'=1-U\). The literal reflected zero is unique and genuinely pure-clean, and **every** physical exterior row is a reflected numerical-unit copy with seed zero. These rows can have active raw reads; their seed is still zero after causal same-clock similarity. No reflected rooted product or pointwise reflected seventh localization is used.

With one cubic block, the reflected \(\Xi\)-norm pays \(f_5^-=4\), and the actual moving three-axis cap gives invariant rank one or two. In rank two, \(K\) contains the cubic \(d\) and is causally concentrated into its true cubic head and a second invariant fifth axis \(e\). This leaves at least five originally seeded moving labels untouched. The actual \(F_5/K=z\mathcal P_1(Y)\), \(F_6/K=z\mathcal P_2(Y)\) have at least five quotient clock components by the degree-six invariant-enlargement guard. If both axes lift at grade four, run the already verified moving reflected four-passive test; it uses only these two actual fourth axes, not two independent cubic blocks. Otherwise the true fourth is \(\langle d,Z_4\rangle\), with passive profile \(z\) after scaling. Indeed a projected fourth multiplier must be constant when its clock shift is still affine on at least five labels, and the actual nonzero fourth \(Nd\) at the next distinct seeded clock earns the second dimension.

Take the first four distinct nonzero seeded passive knots \(R\subset U'\) and their first three \(T\); put \(K_I=XP_I\). The true \(K_R\) sixth after both actual fifth compensations has passive read \(g\,JK_R\). Its actual quadratic multiplier is nonzero on \(R\) by the checked clock integrals. Hence the real seed-divided repeats agree and there are at most two distinct exceptional clocks: zero-seed passive sites with nonzero \(z\), at labels in \((U'\setminus R)\cup\{1\}\). The literal reflected zero is not exceptional. These statements do not assume singleton exterior or that earlier exterior unit raws are silent.

Zero and one exception use exactly the same affine/affine, middle and early fourth-only refunds already paid in the forward moving and pinned reflected single-support proofs. A nonzero \(K_T\) mark at the fifth-only axis \(e\) must come from an actual nonzero seed, hence its clock \(t\) is in \(U'\setminus T\), not the exterior. In the early case the actual two-read fourth hull of the first passive \(x\) and \(e\) earns its seed-divided read \(\chi z(x)\). The degree-four fit on \(0,T,t\) matches the real strict passive inputs when there is no earlier exception and restores the remaining cubic mark before advancing. The no-exception rank-33 membership uses the old exact vanishing at the three reciprocal coordinate axes. One exception masks by its genuine root and uses the same two affine ratios; that detector is independent of the exceptional knot's value after the actual fit is matched. If the \(K_T\) mark is absent or late, the ordinary reflected four-passive bank already pays its available fifth and sixth.

#### Two exceptional clocks: a shared strict-prefix proof

The two-exception case in either orientation needs no specialization or norm. It applies both to the two genuine fourths and to a cubic axis with a genuine fifth-only lift.

Put \(K_I=X\prod_{x\in I}(X-x)\). Match the true \(K_R(X)g\) input through the fourth selected row, restoring both true fifth coordinate lifts at their actual physical inputs. The compensated sixth reads \(gJK_R\) on the passives through that row. **Separately, match \(K_T(X)g\) on the entire strict prefix before that same fourth row, not just through the third selected read.** Every nonzero seeded passive label in this strict prefix belongs to \(T\); the numerical-zero input is masked by \(X\), and the seed-zero input vanishes. The two true fifth lifts match the actual hidden marks throughout this larger prefix, so its compensated sixth reads \(gJK_T\) on the passive strict prefix. Both alleged exceptional physical reads are strictly before the fourth selected row, which itself has nonzero seed and nonzero clock.

At either exceptional row the corresponding scalar primitive read is zero (seed zero, or anchored primitive at numerical zero), while the actual \(z\)-read is nonzero. The two genuine quadratic multipliers of \(z\) thus have the same two distinct roots. They lie in one line of polynomials, including the possibility of a zero polynomial. On the three actual seeded reads \(T\), dividing only by their nonzero seed factors, this makes \(JK_T|_T\) and \(JK_R|_T\) linearly dependent. Yet a nonzero linear combination is the anchored primitive of
\[
                     [\,a+b(X-y)\,]K_T .
\]
If it vanished on \(T\), it and its derivative would both vanish at the four distinct numbers \(0,T\). That is impossible in degree at most six. This contradiction uses no division by a cube, by an earlier fitted ratio, or by the actual fourth diagonal. In particular an exceptional raw is not assumed to have a numerical label outside \(R\).

### Same exact providers; only a new specialization receipt

At the Gauss-seven split \(101533,\sigma=0\), the reflected moving roots coincide as a set with the forward moving roots. This is only a test specialization. The prior common holder checks zero/one exceptions, short proper-moving hulls, affine/affine, middle and early no-exception refunds with those roots, plus the reflected unit-raw roles for the true two-fourth bank. Use those same numeric checks for the reflected numerator norms, without identifying the two moving root sets at actual parameters.

The earlier two-exception specialization receipt and replay are retained
for historical reproducibility, but neither is needed for the
strict-prefix argument above. The unchanged generic result below may
continue to use the previous, possibly larger, finite divisor.

Add numerator zeros and denominator poles of these reflected ordered-root scalar guards to the previous finite divisor. The previous exact rank-33 tests, if represented by a real Gram norm of the 33-dimensional target, are nonzero at the characteristic-zero \(\sigma=0\) by actual original-matrix rank at the split, not by a mod-prime Gram assumption. All roots are simple and real at that specialization; the same finite-free ordered-root norm lift applies. This verifies reflected invariant rank two impossible generically.

### The paired one-block consequence

If \(k_+=k_-=1\), outside both moving typed norms the true fifths have rank four, and their two genuine invariant parts now each have rank one. The actual one-exit cyclic fifth shapes are \(K_\pm+z_\pm\mathcal P_2\). Their quotient spectral supports have at least six labels, hence both complete clock hulls have rank at least seven on the actual eleven-dimensional paired seam (forward literal-origin-zero dead hyperplane against reflected zero-exterior-total restriction). Each local invariant \(K_\pm\) component is itself a true fifth, orthogonal to all opposite local fifth reads by the actual pair. The remaining cyclic local mixed pools have the eight true scalar moments through degree seven, using the two intrafifth clock powers in each direction and three further paired advances (\(5+5+3\le13\)). On at most eight actual block labels these separate every pool. The two full clock hulls would therefore be mutually orthogonal despite their ranks summing to at least fourteen. This contradiction excludes only the generic \((1,1)\) pair, not the rest of the one-reflected-block chart.

## The reflected one-block cubic is generically impossible in the unpinned one-exterior chart

**Scope/result.** Real ordinary order-fourteen DIRK at width twenty, twelve dead rows, exactly one numerical exterior label, and an unpinned terminal: outside the union of the audited moving divisors, the reflected cubic cannot have one numerical support block. The exterior may have multiple physical copies. No new replay or exclusion at an exceptional parameter is asserted. The prior generic census \(\{1,4\}\) for reflected support is thereby narrowed to \(4\); this note does not remove \(4\).

Indeed, under \(k_-=1\), the reflected universal typed relation outside its norm forces \(f_5^-=4\). The fixed actual moving three-axis bound and the reflected genuine fourth/fifth-only refund leave its maximal invariant fifth \(K_-\) of rank **one**. Thus \(F_5^-=K_-+z_-\mathcal P_2(Y)\), and the first clock enlargement and grade-six band guard give at least six nonzero quotient clock components. Its entire invariant clock hull \(B_-\) has rank at least seven. Its blocks have actual total zero including the exterior, so its dead restriction is equivariant and injective, taking values in the paired eleven-dimensional reflected zero-exterior-total space. The opposite partner is the actual forward dead literal-origin-zero hyperplane. No whole grade-seven equivariance is needed.

Take the genuine forward cubic \(d\), which belongs to that hyperplane. Every local component of \(K_-\) is a true reflected fifth and annihilates \(d\). Crucially \(z_-,Y z_-,Y^2 z_-\) are all genuine fifths, so advancing the last by up to five clocks pays **every** \(Y^j z_-\), \(j=0,\ldots,7\), by grade ten. Their actual pairing with the grade-three \(d\) is paid since \(3+10\le13\). At most eight actual numerical block labels occur; these eight mixed moments separate all local \(d\)-pairings with \(z_-\). Consequently \(d\in B_-^\perp\), an invariant subspace of dimension at most four in the real eleven-dimensional pairing. The clock hull of \(d\) lies there too, forcing \(k_+\le4\).

The leading two-seed lemma gives nonzero forward cubic, so the four cases are exhaustive: \(k_+=1\) is the newly proved generic both-one exclusion (both invariant ranks one, and the two full hulls cannot be orthogonal in eleven dimensions); \(k_+=2\) is the generic genuine two-fourth-axis test; \(k_+=3\) is the generic three-axis/top-endpoint exclusion; and \(k_+=4\) is the independently audited \((4,1)\) uniform-four transfer. All their required fixed/ordered-root norms belong to the finite union. The actual nonlinear products used in some of those suppliers are original forward products, never presumed in reflection.

## Generic exclusion of the unpinned one-exterior case

**Theorem.** For real 20-stage DIRK of ordinary order at least 14 with exactly twelve zero output weights and a single numerical zero-weight abscissa not shared by a nonterminal nonzero-weight stage, the unpinned terminal-weight parameter must lie in a finite algebraic exceptional set. Any number of physical copies at the exterior abscissa is allowed in this statement.

The reflected support census leaves only one or four nonzero cubic blocks on its generic domain. On the complement of the union of the finite divisors described above, the four-block proof excludes four blocks. The reflected fifth-only refund forces a one-block candidate to have a rank-one invariant fifth, and the grade-three by grade-ten pairing rules that candidate out as well. This uses only actual reflected word tests; ordinary rooted products are used on the forward side only.

The existing verifier now replays all moving guards in one invocation from the repository root:

```sh
python -B ai-generated/research/dirk14-unpinned-moving-uniform-four-replay.py ai-generated/research
```

The seven preceding stdout lines are unchanged. The new four-block and fifth-only receipts give a 1,199-byte stdout with SHA-256 `2620cc7c3198d91aed1e6da99843d293335f215abd7013e16f5f251709d571eb`. This is a written proof with exact arithmetic checks, not a Lean theorem. The exceptional values, pinned terminal family and unrestricted stage-count interval are not settled by this theorem.

## Fixed Lobatto four-passive refunds with a measured unit and a numerical-zero raw

**Result.** Consider either actual order-fourteen DIRK word at real width twenty, with fifth rank four and sixth rank five, with all numerical clocks in \(\{0\}\cup S\cup\{1\}\) and six originally seeded proper labels \(S\). The true maximal invariant fifth cannot have dimension two **if** both its axes are genuine fourths, or if one axis is the one-block true cubic and the other is fifth-only. This local result allows any number of physical numerical-zero or numerical-unit rows, any seed-zero exterior read, and an early seeded unit. It uses no original or reflected rooted product. It does not claim anything about a rank-two invariant fifth with neither of the stated actual grade carriers.

Causally concentrate the two invariant axes, using only same-clock word conjugacy; if the cubic is one of them keep its first nonzero read and clear it first. At least four of the six proper seeded labels remain passive, because only at most two clocks are changed. The actual one clock exit and no invariant quotient line give \(F_5/K=z\mathcal P_1\) and \(F_6/K=z\mathcal P_2\), with at least five quotient components by the grade-six band guard. In the fifth-only case the true fourth is \(\langle d,Z_4\rangle\) with passive profile \(z\): its multiplier must be constant since its advance stays affine on at least five labels, and the real \(Nd\) at the second genuinely seeded distinct nonzero clock supplies the independent fourth. The first two seed hypothesis is satisfied in the tight pinned words where this is applied. No fourth lift of the second axis is being paid in that case.

Choose the first four distinct nonzero seeded passive labels \(R\subset U=S\cup\{1\}\) and their first three \(T\); \(K_I=XP_I\). Restoring \(K_R\)'s hidden inputs with both genuine fifth lifts and advancing gives the true sixth with passive reads \(g JK_R\) over the whole cut, including the current diagonal. The quadratic multiplier of \(z\) is nonzero on \(R\) by the exact primitive guards. Thus every actual seeded repeat there has the same seed-divided profile. Every actual nonzero \(z\)-read at a seed-zero site or numerical zero is an exceptional clock, forcing a root outside \(R\); in particular a **seeded** numerical zero is allowed because the primitive is anchored. There are at most two such clocks, in \(\{0\}\cup(U\setminus R)\). This role set allows both a measured unit and a genuine zero exception, the simultaneous case not covered by the older one-at-a-time variants.

If both axes are genuine fourths, the true \(JK_T\) fifth uses their actual full-cut compensation. The existing four-passive no/one-exception reciprocal rows and double-root direct \(JK_T/JK_R\) comparison then use precisely this \(R\)/exception domain. No raw with zero read is deleted; it simply matches the genuine scalar input.

For a fifth-only second axis \(e\), use the old local fourth refunds (DIRK14-SEVEN-SHARED-BOTH-SIX.md, direct fourths in the either-origin single-support proof). At zero exceptions, two entire scalar fits of the genuine fifth lifts pay the two quadratic-fit reciprocal quartics, and \(JK_R\) pays its fixed linear row. A zero/late \(K_T\) mark uses the ordinary \(JK_T\) fifth; a middle mark pays the genuine fourth ratio at the first two passives with only the \(d\)-compensation; an earlier seeded \(e\) pays the actual fourth read \(\chi z(x)\) from the two-seed hull of \(t,x\), then the usual degree-four fit and affine fifth. Here \(t\in U\setminus T\) because the mark is truly nonzero, so neither \(t=0\) nor a seed-zero hidden site is used as an interpolation node. The old rank-33 proof uses its exact original characteristic-zero homogeneous membership, not merely finite-field values. At one exception, mask that actual clock in the genuine fifth and its full fit; the two compensated sixths vanish at the exceptional read, also if it is seeded zero. Their two ratios are affine after the paid mask. This is the exact old affine/affine solver, independent of the exceptional value after masking.

At two exceptions \(\tau,\rho\), normalize the active profile to \(h(x)=JK_R(x)/[(x-\tau)(x-\rho)]\) on \(R\). The zero/late mark has the existing two-root affine condition, the middle mark the actual two-read fourth ratio, and an earlier \(e\) with no prior exceptional clock the original unmasked affine \(Jp/h\) from the genuine fourth fit on \(0,T,t\). For an earlier \(e\) and an actual earlier exceptional clock \(\sigma\), with \(l\) the last of \(R\), split by \(t=l\). If \(t\ne l\), the true degree-five \(Q_5=XP_T(X-t)\) is matched over the whole third cut by the cubic only, since it masks \(e\) and each real seeded passive input. Its compensated sixth and the \(K_R\) sixth both have actual root \(\sigma\) in their quadratic multipliers. Subtract \(Q_5-K_R=(l-t)K_T\). On \(T\), division by the paid \((X-\sigma)h\) gives \((X-\nu)JK_T/JK_R\) affine for the other root \(\nu\). This costs a true sixth and no fictitious masked grade-four input. If \(t=l\), use the old actual masked fit: the degree-four hull of the first two passives and \(t\) pays an affine genuine fifth, allowing at most one exceptional clock before the third. At that one, the genuine fifth \((X-\sigma)Z_4\) matched by \((X-\sigma)p\) pays the actual sixth and the masked affine row on \(T\). This argument includes a seeded zero exception and requires neither all exceptions after the hidden axis nor a separate numerical gap to a repeated clock.

**Exact guards.** At the same pinned split \(p=100931\), the unchanged providers with \(R\subset U\) and exceptional roots in \((\{0\}\cup U)\setminus R\) give:
* Both fourth axes, none/one: \(140/[10228,15196,71911,58235]\), \(560/[5715,77630,79137,37324,6088]\). Two exceptions: \(840/79214\).
* Fifth-only affine/affine, middle, early: \(35/[46719,49319,59017]\), \(210/[82126,48418,41924]\), \(1680/[76945,53501,36474]\).
* Fifth-only two-exception middle, unmasked early, masked \(t=l\): \([1260,10080,5040]/[97921,24291,99499]\), guards \([57641,96625,60473,100513]\). The \(t\ne l\) genuine sixth variant is \(560/68316\). No fully masked off-last table is asserted.

The common adapter retains the old polynomial bodies and brings only these fixed role sets to the same split. Under the finite-free ordered proper-root lift with rational 0 and 1 fixed, they prove the claimed real conditions. The same combined holder contains a separate numerical-zero reflected fourth-axis retap, which is not used in this local refund result. No clock chronology, hidden tableau coefficient or rooted product is reduced.

## Numerical-zero reflected retaps finish the pinned repeated-unit exterior

**Result.** Real ordinary order-fourteen DIRK at width twenty with twelve dead weights, pinned Lobatto live clocks and numerical unit as the only exterior dead label is impossible, regardless of how many physical nonliteral unit stages occur. Below \(r\ge2\) is the number of such dead stages; the separate singleton and fully shared proofs already cover \(r=1,0\). This excludes neither a genuinely new exterior nor arbitrary signed width-twenty DIRK. Under original pointwise forward sixth silence, including nonnegative weights, at least nine distinct abscissae are necessary.

Use the actual reflected \(Y=1-C,N,g=b\), \(v=\Delta Y^2\). Each exterior is a physical nonliteral reflected numerical-zero row with seed zero. The literal reflected origin is separately pure-zero. Every true reflected sixth has zero block totals; this is not assumed pointwise at the exterior. There are \(e\le7\) shared labels and **\(12-r\)** shared dead sites. Their fixed nonzero reflected seed labels are \(U=S\cup\{1\}\). Write \(d\) for the original forward cubic and \(D\) for all twelve dead coordinates.

### Rank and square census (independent of the zero-raw comparisons)

The independent fixed proper/unit measured, numerical-zero-raw refund excludes a rank-two invariant fifth with two genuine fourth axes, or with one true cubic and a second fifth-only axis. A two-block reflected cubic supplies two genuine fourths and earns rank-four fifth by the whole-cut two-hull primitive test; the fixed invariant cap then forces the forbidden rank two. Three reflected blocks fail the fixed invariant-three-axis or genuine rank-three top-endpoint test. A one-block reflected cubic gives \(f_5^-=4\) by the fixed typed relation and must have invariant rank one by the new refund. In that case \(v\) vanishes at the exterior, because its sole support is the actual first nonzero seeded clock.

Use a common cofactor debit when \(n=7,8\) invariant local tests act on an invariant part of \(D\) containing the true forward fifth and sixth. Their invariant kernel \(W\) has rank at most \(12-n\). Six actual fifth moments put the image in a constant or affine cofactor space. If \(f_5^+=4\), then \(F_6^+=F_5^++CF_5^+\). Zero image forces the rank-five sixth into invariant \(W\) of rank at most five, impossible. A rank-one cofactor image necessarily grows by one under \(C\) (it sees several clocks), giving the same rank-three actual kernel in the fifth and sixth, a forbidden invariant three-axis fifth. Rank two is possible only at \(n=8\), and its full affine cofactor image grows to rank three. The common fifth/sixth kernel is then a true invariant rank-two fifth. If \(d\in W\), it contains \(d\mathcal P_2\), forcing at most two cubic blocks. In that case the genuine cubic or the two genuine fourth axes meet the new fixed refund, again impossible. This pays \(f_5^+=3\) wherever invoked below.

* **Six reflected cubic blocks.** True \(v\mathcal P_5\subset F_8^-\) gives invariant \(W\) of rank six on \(D\), containing \(F_5^+\) by \(5+8\). The actual sixth cannot fit there: its genuine first enlargement inside the seventh would be invariant (either equal to the sixth or filling \(W\)). This gives \(f_5^+=3\) and, by the ambient rank-seven annihilator of true \(v\mathcal P_4\subset F_7^-\), a rank-four intersection \(F_6^+\cap W\). True mixed linear cubic tests separate each block. Hence there are at most \(12-r-e\) common active shared labels (each costs an extra dead site), plus at most one common exterior test. Five original square moments \(6+3+j\le13\), \(j=0,\dots,4\), suffice except possibly at \(r=2,e=5\). There \(v\) is active at the exterior with opposite actual reads \((a,-a)\); the local linear pair forces the original \(d\)-reads equal there, so the exterior square pool is already zero. Thus \(d^{\odot2}\in W\).
* **Seven or eight reflected cubic blocks.** Use their actual \(n\) local tests on \(D\), kernel \(W\) of rank \(12-n\). The six \(5+3+j\) moments pay the cofactor debit, with \(d\in W\) by the genuine \(3+3+j\) tests through \(j=7\). At least six labels are shared, and the count \(12-r-e\) plus possible exterior is at most five. The original square belongs to \(W\) by the five \(6+3+j\) moments. If \(k_+\ge4\), \(d\mathcal P_3\) fills the true rank-four \(F_6^+\cap W\): rank five would make the sixth invariant, and a rank-four \(W\) already gives the exact bound.
* **One reflected cubic, invariant rank one.** In \(F_5^-=K+z\mathcal P_2\) the quotient sees six, seven or eight clocks by the true degree-six invariant band. For six, the invariant true eighth \(B=K+z\mathcal P_5\) gives a rank-five annihilator \(W\), and true \(K+z\mathcal P_4\subset F_7^-\) gives the rank-four sixth intersection. Rank-four fifth would make that sixth invariant. The exterior part of \(W\) has dimension at least \(r-1\ge1\), since \(K\) is the cubic, invisible there, and \(z\) costs at most one local test. Thus \(W\) supports at most four shared blocks, while at least five of the six quotient blocks are shared. At a missing \(d\)-block the square pool vanishes; the genuine five moments against \(z\mathcal P_4\) kill the six-component cofactor line, with the original square also annihilating the true local \(K\). For seven or eight, take the annihilator of actual local \(K\) and the \(n\) local \(z\)-tests there; these are independent modulo \(K\), by the quotient support and block-total injectivity. Kernel rank is four or three. The six true fifth moments come from \(z\mathcal P_5\subset F_8^-\); \(d\in W\) from \(z\mathcal P_6\subset F_9^-\) or \(z\mathcal P_7\subset F_{10}^-\) and the local \(K\) test. Apply the cofactor debit. At rank three the forward cubic has at most three blocks, already impossible at \(f_5^+=3\). At rank four the five original-square moments \(6+(z\mathcal P_4)\) separate the at most four occupied \(d\)-labels, so \(d^{\odot2}\in W\).

In these cases one forward block at \(f_5^+=3\) fails the fixed typed relation, and two or three fail the true two-axis or invariant top-endpoint test. At four or more, \(d\mathcal P_3\) fills the earned rank-four space containing the original square. Thus \(F_4^+=d\mathcal P_1,F_5^+=d\mathcal P_2\) and original \(d^{\odot2}=d\,h(C)\), \(\deg h\le3\). The old forward unit-aware first-five contradiction uses only these conditions on the real first deviations and scalar matched fifth. Another physical early unit is a tied actual deviation and uses the same repeat shear; no role tuple has two distinct numerical units. Hence \(k_-=1,2,3,6,7,8\) are impossible.

It remains \(k_-=4,5\), with true \(F_4^-=v\mathcal P_1,F_5^-=v\mathcal P_2\). For four this is the old invariant cubic sixth-hull argument. For five, the invariant \(D_0=v\mathcal P_4\subset F_7^-\) has true sixth intersection \(v\mathcal P_3\). A fifth outside it gives a nonzero one-clock functional on the seven-dimensional invariant forward annihilator of its five actual dead tests, by seventh dead injection and the true \(Y\)-advance. Its six-dimensional invariant kernel would contain \(F_6^++CF_6^+\) by the actual \(6+5,7+5\) pairings, forbidden. Thus the cyclic grades are paid. If \(v\) were exterior-silent, the previous real first-clean/first-raw comparisons already exclude these counts: exterior acts as zero in \(g,v,Yv\), with silent first/next raw comparisons true through grade five. The terminal monomial mismatch then vanishes at every numerical zero. It remains only **active exterior cubic** below.

### Four cubes: the real numerical-zero raw retap

Concentrate each cubic block at its first actual nonzero read, only by clock-commuting causal similarity. The real leading distinct nonzero seeds at physical 19/18 remain unchanged. All other exterior copies stay seed-zero and after the concentration have zero \(v,Yv\); other word reads are not claimed zero. At the first real nonzero seeded nonaxis clean row \(y\), the anchored short hull forces at least three actual previously seeded axes. If only three axes occur before it, the genuine old 840-role first-clean comparison applies; the numerical-zero raw is later. If all four occur, exactly one is the actual numerical-zero seedless axis, third or fourth in axis order. The true \(N(Y-\xi)v=0\) at \(y\), \(\xi=0\), removes its tap without introducing a fictitious scalar donor. The three actual seeded axes and \(y\) are distinct nonzero fixed knots (including a possible actual seeded unit). This is the existing exact third-/fourth-raw derivation with the older polynomial identities unchanged: scalar cardinals have literal zero once and never the numerical-zero raw; a ratio interpolant may genuinely use the active label zero. The new fixed role adapter does **not** form the unused duplicated scalar cardinal. At split \(100931\) the actual 840/840 roles have products \(58182,29873\). This completes \(k_-=4\).

### Five cubes: active zero after four and its excised monomial

Use the original chronological reflected ingress, not a global cube concentration. Every first silent nonzero seed before the fifth nonzero seeded clock fails the known proper/unit first-clean comparisons. A first silent raw within this cut is impossible by genuine scalar degrees zero through four on its actual previously seeded distinct slots, then a zero word row. An active first raw at a nonzero numerical clock fails the old tied/distinct proper and seeded-unit gates. So the only new first raw has numeric zero with nonzero \(v\). It must follow at least two genuine nonzero seeds by the first positive scalar moment.

After exactly two, the next actual row must be the distinct third nonzero seed. If it is a second active raw at zero, a same-clock subtraction at the actual cube ratio makes it silent seed-zero; if silent already, no change is needed. The shorter scalar fit kills taps to the three real seeded slots; the genuine \(Nv=0\) at the silent raw kills its one older active raw tap. An active second raw at a different clock forces the same \(\Delta Y^3/v\) value \(u+s\) on the two raw clocks from the positive seed moments, impossible against the first seed ratio \(3u/2\) and \(2s\ne u\). The next distinct seeded clock is active by the genuine anchored hull. Thus the old numerical-zero after-two test uses the **actual** third seed, even if unit. After three, the actual two fifth ratios finish at the real zero raw, with no future seed. These are the existing proper/unit numerical-zero tests and do not require an original or reflected square in these local uses.

After four distinct nonzero seeded clocks \(R\), the cubic scalar fit \(h\) to their seed-divided cubes has \(Xh\) genuinely matching \(Yv\) through the zero current, including its own zero \(Yv\)-input; no global relation \(v^2=vh\) is used. Thus the existing proper/unit leading-four monic retained quotient and marked zero norm apply. Their genuine after-four products cover 360 all-proper and 480 measured-unit roles. The excised monomials cannot be dismissed by a global square in reflection. Instead, for a removed monomial \(p(X)=cX^m,\ m=1,2,3,\ c\ne0\), \(p(Y)g=v\) through the four earlier actual seeds and literal zero, with its actual normalization. Let \(u=p(Y)g-v\) and \(Q=XP_R\). The genuine \(\Delta Q\in F_6^-\) has zero actual marked input through this raw, hence true reads \(-gJQ\) at the four earlier seeds and zero at the raw. Its putative cubic ratio in \(v\mathcal P_3\) interpolated from the four former reads has **nonzero** value at the actual zero clock. Up to nonzero factors \(P_R(0),c\), the value is
\[
 \sum_{x\in R}\frac{JQ(x)}{x^{m+1}P_R'(x)}
 =\begin{cases}-s_1/30,&m=1,\\-1/3,&m=2,\\-s_3/(6s_4),&m=3,\end{cases}
\]
where \(s_i\) are the elementary symmetric functions of the four positive knots. Use \(JQ=X^6/6-s_1X^5/5+s_2X^4/4-s_3X^3/3+s_4X^2/2\), reduction modulo \(P_R\) for the polynomial terms, and the value/derivative of \(1/P_R\) at zero for \(\sum1/(xP_R')=-1/s_4\) and \(\sum1/(x^2P_R')=-s_3/s_4^2\). All are nonzero. As the actual cube at the zero raw is nonzero, the extra \(\Delta Q\) read makes the true sixth injective on this physical prefix.

For \(j=1,2\) the actual \(H_j=N(Y^j u)-Y^{j+1}u/(m+j+1)\) is genuine grade \(4+j\): it is \(\Delta(X^jp)-N(Y^jv)+Y^{j+1}v/(m+j+1)\). It vanishes through the zero raw because all strict \(u\)-reads vanish and its current clock is zero. Thus \(H_2=0\) by actual sixth injection and \(H_1=0\) by the cyclic fifth and earlier active seeds. There is a genuine omitted nonzero seed where \(u\ne0\) since the exterior is active and there are only four active nonzero cube labels among seven seeded ones. At the first nonzero physical \(Yu\)-read, both \(Yu\) and \(Y^2u\) have zero strict past; their two paid equations force \(\delta=Y/(m+2)=Y/(m+3)\), impossible. No statement is made about further exterior values or old scratch tableaux.

Thus no actual raw interrupts the first five nonzero distinct seeded rows; the seeded first-clean comparisons make all five active. That contradicts the exterior consuming one of five cubic support labels. This completes the last branch.

### Averaging and exact source scope

With original pointwise forward sixth silence and at most eight numerical labels, latest-live averaging preserves ordinary order and that silence, and gives eight positive Lobatto live pools including the literal terminal unit. If no exterior stage exists the fully shared exclusion applies. The only possible exterior label is now unit; one physical copy was excluded separately and two or more are the present proof. Thus at least nine numerical labels are necessary under the stated silence. Nonnegative outputs guarantee that original silence by the rooted square. This does not bound the unrestricted width beyond the prior interval.

The combined fixed-role adapter pins the exact external-clock, current-repeat, fixed fourth-refund and leading-triple sources (full SHA-256 values in the holder), sole argument `ai-generated/research`. Run `python -B ai-generated/research/dirk14-pinned-unit-zero-refunds-and-retap-replay.py ai-generated/research` from the repository root. Its 394-byte stdout has SHA-256 `ffaa8caa51217e9117be01aa195a531a716aefb47d13f824ee09de1f072e345e`. The numerical-zero proper/unit after-two/three/four source and its already audited replay are unchanged; only the new retap role uses the new adapter. The excised monomial case above is analytic, not a residue comparison.

## Four small exceptional-clock divisors are simple and pairwise disjoint

**Scope.** In the moving unpinned one-exterior DIRK14 chart, this concerns only the actual one-cubic three-passive guard and the invariant-three-axis guard, in the two orientations. It is not a computation of the full exception set of the generic exclusion. These four clock families have no simultaneous bad value in either two different families or two distinct roles of one family at any admissible terminal parameter.

Put \(U\) for the roots of \(P_\sigma=\sigma XD_6+(1-\sigma)L_7\), \(U'=1-U\), and \(\ell=8-7\sigma\) (the leading coefficient is \(429\ell\)). Write
\[
 \Xi(v,w;x)=vw(v+w)+(v^2-4vw+w^2)x,\qquad
 \Phi(a,b,c)=s_1s_2^2-9s_1^2s_3+18s_2s_3 .
\]
Use the already proved whole-cut identities for these two guards. Define \(N_{\Xi}^{\pm}\) by the product over unordered pairs \(v,w\) and a distinguished third root \(x\), and \(N_{\Phi}^{\pm}\) by the product over unordered triples, in \(U\) or \(U'\) respectively. Thus each actual typed role occurs **once**, not with its redundant ordering multiplicity.

#### Exact degree and specialization permissions

The products are integral symmetric polynomials in the original roots, hence rational functions in \(\mathbb Z_{(1013)}[\sigma,\ell^{-1}]\). At \(\sigma=8/7\) the next coefficient is \(1716/7\ne0\); the reciprocal polynomial has one simple root at zero, so exactly one original root has a simple pole and the other six are bounded. The same holds after reflecting. In each affected triple the sum of the three possible pole orders in the \(\Xi\)-product is at most \(2+2+1=5\), according to which slot is distinguished. The \(\Phi\)-factor has degree at most three in the diverging root. There are fifteen affected triples. Thus
\[
       \ell^{75}N_{\Xi}^{\pm},\qquad \ell^{45}N_{\Phi}^{\pm}
\]
are polynomials, of degree at most \(75,45\) since the roots stay bounded at \(\sigma=\infty\). They have coefficients integral at \(1013\): their denominator was a power of \(\ell\) up to a unit, and exact division by \(\ell\) can be carried out over this localization because its leader is a unit. This earns specialization before any interpolation.

#### Compact exact residue calculation

Let \(A\) be the companion of the monic \(P_\sigma\), or \(I-A\) in reflection. On \(\bigwedge^k A\)'s exterior space use the elementary-symmetric operators given by coefficients of \(\bigwedge^k(I+tA)\). For \(k=3\), the determinant of \(S_1S_2^2-9S_1^2S_3+18S_2S_3\) is exactly \(N_\Phi\). For \(k=2\), write \(S,M\) for the sum and product operators. The \(\Xi\) comparison on the pair space tensor the full seven-space is the determinant of
\[
          MS\otimes I+(S^2-6M)\otimes A .
\]
It includes the two unwanted roles \(x=v,w\) for each pair. For the monic clock polynomial \(Q\) in this orientation, their exact total factor is
\[
      Q(0)^5\,\det Q'(A)\,\det\bigl(2^7Q(A/2)\bigr).
\]
Indeed \(\Xi(v,w;v)=v(v-w)(v-2w)\), and the other is its swap. The derivative determinant holds the signed squared gaps, and \(\det 2^7Q(A/2)\) is the full product of \(r_i-2r_j\), whose diagonal product is \(Q(0)\). Thus the quotient is \(N_\Xi\), without an order multiplier. At residue sample points that denominator is checked nonzero before interpolation; skipping others does not remove any root of the normalized polynomial. A separate split test at \(101533,\sigma=0\) compares these determinant formulas with direct enumeration for all four products.

Interpolate each normalized polynomial modulo \(1013\) using its earned degree bound and two extra evaluations. In the order \((\Xi^+,\Phi^+,\Xi^-,\Phi^-)\) the degrees are exactly \((75,45,75,45)\) and the leaders are \((485,294,996,869)\), so no degree drops on reduction. None has an \(\ell\)-factor. All four derivative gcds and all six pairwise gcds are one. These establish square-freeness and pairwise coprimality in characteristic zero by the degree-preserved resultants (also for the derivatives, since \(1013>75\)). The replay uses only integer array operations; for its primes below \(102000\), even the cubic compound products and matrix accumulations are well within signed 64-bit range.

Consequently these four cleared polynomials have **240 distinct complex zeros in aggregate**. At an admissible terminal value, moving roots are simple and the marked factor evaluations are locally analytic. If two independent triple/target roles of one family vanished, its product would have a multiple zero; if two families vanished, their normalized polynomials would have a common zero. Both are impossible. This counts only the four small clock polynomials, not the other guards or the actual admissible real solutions. In particular the exact \((3,3)\) support pair is excluded; for \((3,1)\) the reflected fifth must have rank four, and for \((1,3)\) the forward fifth must have rank four. In a \((1,1)\) chart both fifths cannot have rank three. These statements use the existing rank-three top-endpoint veto for a three-block cubic and the actual typed identity for a rank-three one-block fifth.

## Conditioning on the bad triple removes three invariant fifth axes

**Result.** In either word orientation of real ordinary order-fourteen width-twenty DIRK with twelve dead weights and one numerical exterior abscissa in the unpinned family, a rank-four actual fifth cannot contain three invariant axes. This holds at **every admissible terminal weight**, including the zeros of the old moving three-passive norm. In particular an actual three-block cubic is impossible in either orientation, and seven opposite cubic blocks force fifth rank at most three. This removes the two three-axis guards, not the other exceptional-weight branches. No reflected rooted product is used.

### A rank-180 calculation conditioned on one specific bad triple

Use the notation and the exact degree-45 normalized \(\Phi\)-norms of the four-small-clock packet. Fix either orientation. Put \(B=\mathbb Z_{(1013)}[\sigma]/(\ell^{45}N_\Phi)\), making its defining polynomial monic by its checked unit leader. This is finite free of rank 45. The checked degree and square-freeness also give an injective characteristic-zero evaluation into the product over its 45 simple complex roots. The base-leading \(\ell\), both endpoint evaluations of the monic moving polynomial, and its discriminant are units in \(B\): the replay checks \(\ell\) and the endpoint values and inverts the derivative in the monic moving-root algebra at every residue component. A mod-\(1013\) unit of a finite-free algebra lifts by its multiplication determinant. There is no assumption that the degrees of the modular factors agree with a characteristic-zero factorization.

On the 35-dimensional exterior three-space use the exact \(\Phi\)-operator from the preceding packet. Each \(\ell S_i\) is affine in \(\sigma\): only the companion's last column varies, and every exterior minor is linear in that column. This holds also for \(I-A\). Thus the \(\ell^3\)-scaled \(\Phi\)-matrix has a proved cubic coefficient bound. Its modular matrix interpolation uses two or four points at precisely these bounds. Its determinant vanishes identically in \(B\), since it is a unit power of \(\ell\) times the defining norm. At each residue parameter it has rank 34 by exact elimination; it is diagonalizable after adjoining the distinct moving roots, with the 35 eigenvalues indexed by the unordered triples. Thus there is exactly one zero eigenvalue and \(\operatorname{tr}(\operatorname{adj} M)\) is a unit. If \(S_i\) is the true elementary-symmetric operator, the exact bad-triple coordinates are
\[
   s_i=\operatorname{tr}(S_i\operatorname{adj} M)/
             \operatorname{tr}(\operatorname{adj} M).
\]
The residue implementation gets the same coordinates by restriction to the one-dimensional nullspace; it checks the eigen-coordinates, not a guess at root labels. In characteristic zero every parameter root also has one and only one bad triple (the normalized norm is simple and the moving roots are distinct). Hence the monic \(P_R=X^3-s_1X^2+s_2X-s_3\) exactly divides its monic moving polynomial: the identity holds at all complex parameter roots, and the finite-free base embeds in its characteristic-zero extension. This retains **the actual bad triple** \(R\), not an arbitrary reduction of a tableau root. The remaining monic quartic \(Q\) then gives the exact rank-4 algebra of possible fourth labels over \(B\). Every actual fourth selected label (distinct from \(R\)) evaluates this algebra.

### The fourth paid primitive on that actual cut

Concentrate the three true invariant fifth axes causally, without deleting a row. The genuine passive fifth/sixth bands are \(z\mathcal P_0,z\mathcal P_1\). In either orientation of the unpinned family at least four of the seven originally seeded moving labels are untouched; in forward chronology they all occur before the unique literal unit, and in reflection no exterior unit can acquire a seed under a clock-commuting shear. Thus the fourth distinct nonzero seeded passive \(c\) actually exists and is moving. The preceding genuine third-passive argument puts its first three numerical labels \(R\) on \(\Phi=0\).

Put \(U=XP_R\) and \(T=U''/2\) (here \(T\) is the polynomial, not the selected triple). The exact residue tests give all \(T(x)\ne0\) on \(R\), excluding the old zero-cross alternatives. The actual scale of \(z\) can therefore be chosen so its seed-divided values there are \(x^3P_R'(x)^2/T(x)\). Let \(p_3\) be their anchored cubic fit, obtained by multiplying \(X\) by the remainder of \(X^2P_R'^2/T\) in the cubic algebra. On \(R\), write \(\gamma=JU/p_3\), \(\beta=J(XU)/p_3\). In the exact algebra use the degree-at-most-one parts of their interpolation remainders; at an actual tableau these are the whole remainders because the two genuine compensated sixths have true affine multipliers. No modular degree assertion is being lifted to supply that fact.

Now \(K_4=(X-c)U\) has degree five. Its actual input through the fourth read has marks only on the three genuine fifth axes; its compensated sixth reads \(gJK_4\) on every passive. Its affine multiplier is \(\alpha=\beta-c\gamma\), earned already from the first three seeded reads. In the quartic algebra the residue calculation shows it nonzero at every moving label (the resultant of the monic moving polynomial against \(\alpha\) is a unit; no slope division). The extra needed raw label is \(0\) in forward chronology or \(1\) in reflection, and \(\alpha\) is also a unit there. The unique forward literal unit is later, while the unique reflected literal zero is already pure-clean. Repeated raw copies at the relevant exterior are allowed. Hence every seed-zero passive matching input through the fourth cut has actual \(z=0\), and at numerical zero the anchored primitive forces the same whenever needed. Repeating seeded passives have the same seed-divided reads.

The true fourth value is \(q_c=JK_4(c)/\alpha(c)\), possibly zero. The real fit through the fourth cut is \(p_4=p_3+\lambda U\) with \(\lambda=(q_c-p_3(c))/U(c)\). Match any hidden axis values with the true fifth axes before advancing \(z\) and subtracting its discrepancy. This pays a genuine sixth with scalar read \(gJp_4\) through the whole cut, including the actual current input. On \(R\) its quotient by \(z\) is the affine \(L_0+\lambda\gamma\), where \(L_0\) is the degree-at-most-two interpolation of \(Jp_3/p_3\) there, and the true affine multiplier forces that interpolation to be affine in the actual case. Thus the necessary condition is
\[
                Jp_4(c)-q_c(L_0+\lambda\gamma)(c)=0 .
\]
The residue test proves this expression a unit on all components of the quartic algebra. There is no inversion of \(q_c\) or removal of a boundary diagonal.

### Exact receipt and scope

At \(1013\) the forward degree-45 parameter algebra has residue factor degrees \([1,5,13,26]\); the reflected one has \([1,44]\). The code verifies the entire monic factor product, the simple base, rank-34 kernel and its eigen-coordinates, and the inverses of the listed denominators and residuals over each component. All four fourth-label roots are included in each component by the monic quartic; total dimension is 180 in either orientation, without enumerating moving-clock assignments or expanding a four-knot union. Ordinary finite-free unit lifting proves the contradiction at every characteristic-zero actual solution.

Run `python -B ai-generated/research/dirk14-unpinned-phi-residual-fourth-passive-replay.py` from the repository root. Its first 313 stdout bytes have SHA-256 `1ba24890b23c9e7fa4d77e59a84ee8d2d4cbc7ec79c5137e117842b92022af63`. The shared replay preserves both four-clock lines and adds one conditional-refund line; it does not modify any existing generic runner. The result is unconditional only for the specified three-axis obstruction. The one-block typed and other scalar replay exceptions are not discarded by it.

## Four actual typed reads at a one-axis exceptional terminal weight

**Result.** In either orientation of real ordinary order-fourteen width-twenty DIRK with twelve zero weights and exactly one numerical exterior abscissa in the unpinned family, suppose the actual cubic has one clock block and the actual fifth has rank three. After concentrating the cubic, the first four distinct nonzero seeded passive reads are actual chronological rows 3–6 (physical \(3,4,5,6\) forward or \(18,17,16,15\) reflected). All four have nonzero genuine fourth \(Z=N e_u\). The actual fifth chronological row has zero diagonal, and the clock hull of the actual fifth has rank at least five. In particular neither \((k_+,k_-)=(1,7)\) nor \((7,1)\) is possible at **any admissible** terminal parameter. This does not exclude the one-block rank-three flag by itself, nor every exceptional value. No reflected rooted product is used.

### Chronological rows and the true zero diagonal

Use the universal three-passive typed proof: \(X,N,g\) are the carried clock, primitive and seed, \(\Delta p=Np(X)g-(Jp)(X)g\), and \(Jp(X)=\int_0^X p\). The actual first three chronological rows are \(0,u,v\), with distinct nonzero \(u,v\). Clock-commuting causal concentration puts the true cubic solely at its first head \(u\), and normalizes surviving nonzero seeds. Here \(e_u\) denotes that particular physical coordinate, not a clock pool. The true fourth is \(\langle d,Z\rangle\) and the fifth \(\langle d,Z,XZ\rangle\). In the following \(v,w,x\) are the first three distinct nonzero seeded passive clocks, and may include another physical copy of \(u\).

A seed-zero chronological fourth row has zero genuine degree-zero through degree-two scalar readings, because its model and cubic are zero. The actual three earlier seeded clocks \(0,u,v\) then have zero taps by Vandermonde. If the row is instead seeded but repeats the literal zero or \(v\), first subtract its actual earlier passive mate, clock-causally, to get the same contradiction. These subtractions leave the head axis untouched, so the first nonzero seed at new passive \(w\) is the actual fourth row. The contradiction here and below is a zero whole word read from zero seed and no strict taps, against full \(E_{11}\).

Put \(a=u(u-v)\), \(s=v+w\), \(m=vw\), \(l=v-2w\), \(r=2v-w\), \(q=X(X-v)(X-w)\), and \(k=al/2\). The true strict typed comparison gives \(\Delta q=\alpha Z\) off the head with \(k=q(u)-\alpha\ne0\); its genuine reads give \(Z_v,Z_w\ne0\) and \(lr\ne0\). A seed-zero chronological fifth, including a repeat of \(0,v,w\) made seed zero by subtracting its earlier passive mate, has \(k Z_i=0\) from the actual \(q\)-input. This kills the actual head tap. The same three scalar moments now kill the taps to distinct earlier passive \(0,v,w\), so the next row is the actual \(x\). An unmodified or carried seedless reflected numerical-unit row is among the same excluded raw types; no singleton exterior is presumed.

The genuine grade-three column \(H=q(X)g-q(u)e_u\) is zero on the whole strict \(x\)-prefix and has \(H_x=q(x)\ne0\). Its commutator \((XN-NX-N^2)H\in F_5\) vanishes on that strict prefix by causality. The true fifth injects already at the three actual \(u,v,w\) rows: \(d\) is the head axis and \(Z,XZ\) have independent reads at \(v,w\). Thus the commutator is globally zero. Its real \(x\)-row gives \(-N_{xx}^2q(x)=0\). In particular
\[
                        N_{xx}=0,\qquad Z_x=Jq(x)/k .
\]
The universal true-third identity independently pays \(\Xi(v,w;x)=ms+(s^2-6m)x=0\).

### First fourth passive and its two actual current equations

Put \(Q=(X-x)q\) and let \(L_Q\) be the actual affine multiplier of \(\Delta Q\) on \(Z\) off the head. The scalar \(k_4(X)=Q(u)-L_Q(X)\) is affine. In the notation of the exact typed identities,
\[
       k_4(X)=D(X)+(X-x)k,\qquad
       D(X)=-a[ms+(4s^2-21m)X]/(10r).
\]
Indeed \(\Delta(Xq)\) gives the affine multiplier \(L\) used in \(D=(u-X)q(u)+X\alpha-L\), and \(L_Q=L-x\alpha\). On the exceptional role the replay proves \(k_4/a\) nonzero at all moving labels and the actual available exterior (zero forward, unit reflected); the literal reflected zero has \(Z=0\) and the sole forward unit occurs later. It also proves \(Jq(x)\ne0\), hence \(Z_x\ne0\).

If the actual sixth chronological row is seed zero, or is a seeded repeat of \(0,v,w,x\) made seed zero by subtracting its actual earlier passive mate, the genuine \(Q\)-input now has only the real head mark. Hence \(k_4(X_i)Z_i=0\), so the head tap is zero. Genuine scalar degrees zero through three are paid at that row: \(\Delta X^2=d\) has zero read, and \(\Delta X^3=\alpha Z\) also has zero read. They make its taps into the four distinct earlier passive clocks \(0,v,w,x\) zero. The zero whole word read is impossible. Thus the chronological sixth row is the next distinct nonzero seeded passive \(y\), different from \(v,w,x\); it can be a new passive copy of \(u\). There is no unearned clearing of an earlier raw: the chronological proof shows none survives on this cut.

Let \(P\) be the genuine anchored quadratic fitting \(Z_v,Z_w\) at \(0,v,w\), and \(P_3=P+(Z_x-P(x))q/q(x)\). This matches every strict passive input of \(Z\) at the actual \(y\), with the real head treated separately. If \(Z_y=0\), the true degree-four scalar \(Q\) has only its current nonzero contribution at the actual \(y\): its head tap is \(Z_y\), and the earlier passive inputs vanish. Its true discrepancy is \(L_Q(y)Z_y=0\). Independently, \(NZ\) is a true fifth with zero read at \(y\), because it has an affine multiplier of \(Z\) there. After replacing strict passive \(Z\) by the \(P_3\) fit, the actual head correction again has tap \(Z_y=0\); the true degree-three discrepancy of \(P_3\) is also zero at \(y\). Thus with the **same actual current** \(\delta=N_{yy}\),
\[
 \delta Q(y)=JQ(y),\qquad \delta P_3(y)=JP_3(y).
\]
The necessary cross \(JQ(y)P_3(y)-Q(y)JP_3(y)\) is an exact unit on the conditional fourth-label algebra below. No inverse of \(P_3(y)\) or \(\delta\) is used. Therefore \(Z_y\ne0\).

### One exact elected triple in each degree-75 base

Use the existing normalized square-free \(n_\pm=\ell^{75}N_\Xi^\pm\), made monic by the checked unit leader at \(1013\). The base \(\mathbb Z_{(1013)}[\sigma]/n_\pm\) is finite free of rank 75. The leading clock coefficient, endpoint evaluations and discriminant are units: the replay checks them in every residue component. It also checks the diagonal comparison factor \(Q_{\rm mov}(0)^5\det Q_{\rm mov}'(A)\det(2^7Q_{\rm mov}(A/2))\) for the monic moving polynomial \(Q_{\rm mov}\) and its companion \(A\), so no unwanted diagonal role survives there.

For an exact description of the selected role in this base, use the pair exterior space tensor the clock space and the existing \(\Xi\)-operator \(M_{\rm pair}S_{\rm pair}\otimes I+(S_{\rm pair}^2-6M_{\rm pair})\otimes A\). Its determinant is identically zero over the base. Over a splitting field in each residue component it is diagonal with entries indexed by pair and distinguished label. The square-free norm and simple moving polynomial imply there is exactly one zero entry: simple roots of the moving polynomial can be lifted as formal local power series in the parameter, so two vanishing marked roles would give a repeated zero of the normalized norm. The diagonal factor just checked excludes repeated roles. Thus \(\operatorname{tr}(\operatorname{adj}M)\), for this operator \(M\), is a unit. Taking the trace against the commuting sum, product and tagged-label operators divided by this trace gives exact \(s,m,x\). The argument in characteristic zero is identical at the admissible roots; checking a unit modulo \(1013\) in these finite-free algebras lifts by the determinant of multiplication. In particular \((X-x)(X^2-sX+m)\) divides the exact monic moving polynomial: it does at all characteristic-zero base points and the base embeds in its reduced characteristic-zero extension. The remaining monic quartic retains all possible actual fourth reads \(y\).

The residue implementation recovers the same unique role without a large nullspace: a Frobenius-stable distinguished root is linear over the parameter residue field, and its unordered pair is either two linear roots or an irreducible quadratic factor. Use gcds with \(X^{q}-X\) and \(X^{q^2}-X\) for the residue field of size \(q\); split the linear and quadratic parts and verify the complete products. Evaluate \(\Xi\) on these roles and require exactly one. The monic quadratic for \(v,w\) keeps **both ordered readings** of its pair while the complementary monic quartic keeps the fourth label. The code uses the previously proved formula \(aP=X[ms+(3m-s^2)X]/(6l)\) and scales all \(Z\) values by \(a\), a nonzero factor; it verifies the two raw/clock multiplier units, the nonzero third read, and the fourth cross in the full residue algebras. The homogeneous linear-resultant test for \(k_4\) never divides by its slope. The last unit uses the two-order norm \(r_0^2+s r_0r_1+m r_1^2\) for a polynomial residual represented by \(r_0+r_1v\) over the quartic. The entire monic product of base factors is checked; their modular degrees need not lift to characteristic zero.

Run `python -B ai-generated/research/dirk14-unpinned-phi-residual-fourth-passive-replay.py` from the repository root, without arguments. It preserves all 313 predecessor stdout bytes, including the conditional \(\Phi\) result, and adds the degrees \([1,1,6,9,9,10,12,27]\), \([5,8,8,18,36]\) and both full 600-dimensional fourth-role checks. Full stdout 420 bytes, SHA-256 \(\texttt{cd8af90a3f9ee5b4ae0f9ca210255bf1799fbfaab04ec3c769a495b1b7f28d58}\).

### Consequence for seven opposite cubic blocks

The four actual nonzero passive reads at distinct \(v,w,x,y\) give four independent clock components of \(Z\) in the actual fifth's clock hull. The cubic adds a fifth dimension: if its head clock is among these four, its component is still independent at that label since its passive read is zero at the selected physical row. The clock-commuting transport preserves this rank in original coordinates. Forward true sixths lie in the dead literal-origin-zero hyperplane; reflected sixths have all actual clock totals zero and inject into the paired eleven-dimensional seam via equivariant dead restriction. These facts also hold for their clock hulls, which are the objects used here.

If the opposite cubic has seven actual clock blocks, each gives an independent local functional on the paired space. Its genuine mixed moments with \(Z\) and \(d\), at scalar powers zero through six, cost at most \(4+3+6=13\). They separate its seven local pairings, so the whole clock hull of \(Z,d\) must fit in an invariant annihilator of rank \(11-7=4\), contradicting rank at least five. The unconditional conditional-\(\Phi\) fourth-passive result already forces the opposite fifth to have rank at most three in a seven-block case. An actual one-block opposite cubic therefore has the rank-three hypothesis here. By the eleven-dimensional occupancy sum and the genuine two-axis and exact three-block exclusions, **if either orientation has seven cubic blocks the other has exactly four**. The remaining \((4,7),(7,4)\) guards and the full exceptional terminal parameter set are separate.

## The four actual typed reads also exclude six opposite cubic blocks

**Result.** In real ordinary order-fourteen width-twenty DIRK with twelve dead output weights and exactly one exterior numerical abscissa in the unpinned terminal family, neither \((k_+,k_-)=(1,6)\) nor \((6,1)\) is possible at any admissible terminal parameter. This is a proof-only consequence of the conditional \(\Xi\) fourth-typed-read packet, with its exact replay unchanged. Together with its seven-block consequence, six **or** seven actual cubic blocks in either direction require exactly four on the other side. It does not address eight blocks.

Use the paired eleven-dimensional seam of DIRK14-ONE-EXTERIOR.md. The forward space \(D_+\) is the dead hyperplane of zero literal-forward-origin read; the reflected space \(D_-\) is the dead space with zero exterior total, paired with \(D_+\) by the original dead dot product. The former maps identically into the full forward coordinates; the latter has the exact equivariant cardinal lift \(\iota\) on its zero-exterior-total space. On either side true sixths and their first clock advances lie in the corresponding full image. Clock components of a forward sixth still lie in \(D_+\); reflected sixths and all their actual clock components have zero block totals and are recovered by \(\iota\). In particular no actual local dimension is lost on restriction. Use the original forward clock for the pairing; the reflected clock \(1-C\) gives the same invariant hulls and first advances.

The six distinct local tests of the opposite cubic are nonzero and independent on the one-block side. The genuine scalar moments \(j=0,\ldots,5\), up to \(4+3+5\le13\) for its grade-four \(Z\), put the full clock hull \(B\) of \(d,Z\) in the invariant five-dimensional common annihilator. The known six-test argument already forces fifth rank three on the one-block side: rank four would put its entire sixth in that invariant five-space, forbidden by the grade-six guard. Thus the conditional \(\Xi\) result applies: at four distinct actual passive labels one has \(Z\ne0\), and its four local components together with the true head cubic give five independent vectors (also when one passive label is the cubic label \(u\)). Equality of dimensions follows. If \(u\) lies outside the four selected passive labels, the local \(Z\)-column there is therefore a scalar multiple of \(d\); subtract that multiple. If \(u\) is among the four, do not subtract anything. In either case \(Z^\flat\) is a genuine fourth supported on at most the four labels, and \(B\) is the entire clock hull of \(d,Z^\flat\). This subtraction and support statement can be made in the original coordinates since the concentration commutes with the clock and the seam maps are injective on all indicated components.

Take any actual opposite sixth \(f\). The four moments \(6+(4+j)\le13,\ 0\le j\le3\), separate the four local \(Z^\flat,f\) pairings. The single local \(d,f\) test is also zero already at \(3+6\). Hence the opposite sixth lies in the invariant six-dimensional \(B^\perp\). Its first clock enlargement lies there and genuinely grows, so fills it. If the opposite side is forward, this enlargement is already the actual subspace in the \(D_+\) hyperplane, contained in the actual \(F_7^+\). If it is reflected, the actual \(F_6^-+YF_6^-\subset F_7^-\) has zero exterior total and is precisely the \(\iota\)-lift of this projected enlargement; equivariance makes the lifted space invariant. In neither case is an arbitrary leaking reflected seventh shifted or lifted. We have constructed an invariant enlargement between the actual sixth and seventh, contrary to the shared \(j=6,r=3\) guard in DIRK14-DEAD-WEIGHT-CLOCK-COUNTS.md, §3 (the actual gain is only two).

The local occupancy sum is at most eleven and neither cubic is zero. For opposite six the possible other supports are therefore at most five; one is just excluded, two and three fail the true two-fourth/global-three tests at forced fifth rank three, and five is excluded by the leaking seam. For opposite seven the conditional fourth-typed result already excludes one, the unconditional three-axis result forces the other fifth rank at most three, and the same two-/three-block tests apply. The other support is therefore exactly four in each case, not asserted feasible.

## Eight opposite cubic blocks also rule out the exceptional rank-three fifth

**Result.** In real ordinary order-fourteen width-twenty DIRK with twelve dead output weights and exactly one numerical exterior abscissa in the unpinned terminal family, eight cubic blocks in either word orientation force the opposite actual fifth to have rank **four**, at every admissible terminal parameter. The remaining opposite rank-four carriers are not excluded here. This supplements the four-read conditional \(\Xi\) packet and the no-replay exclusions opposite six and seven.

### A sixth already detected at the actual sixth row

Assume the low side has fifth rank three. The eleven-dimensional occupancy sum bounds its cubic support by three; the actual cubic is nonzero, and the already cleared true two-fourth-axis and global-three tests leave **one** cubic block. Use the four-read \(\Xi\) proof in the carried word \((X,N,g)\): literal zero, actual head \(u\), and four distinct nonzero seeded passives \(v,w,x,y\) are the first six actual chronological rows. The genuine fourth \(Z=N e_u\) is nonzero at each passive; \(e_u\) is the particular head coordinate. Set \(a=u(u-v)\), \(z=aZ\), \(q=X(X-v)(X-w)\), \(Q=(X-x)q\), and write \(P_3\) for the earlier anchored cubic fit **scaled by \(a\)**. The actual \(Q,Nz\) equations at \(y\), with the seed normalized to one, are
\[
                 \kappa_4(y)z_y+Q(y)\delta=JQ(y),\qquad
                 \delta(z_y-P_3(y))=M_3(y)z_y-JP_3(y).
\]
Here \(\kappa_4=k_4/a\) is the paid affine head refund; \(M_3=M+\lambda k/a\) if \(P_3=aP+\lambda q\) in the original typed notation. Both equations came from the true cut and retain the same actual diagonal.

The true sixth has rank five already on this prefix. Otherwise its restriction equals the rank-four \(\mathbb R d+z\mathcal P_2\) there. The genuine \(\Delta(XQ)\), of grade six, has only the head and actual current marked inputs on this cut. Thus its head-refunded quadratic \(\kappa'_5\) is determined by its reads \(J(XQ)/z\) at \(v,w,x\). Subtract \(y\) times the \(Q\)-equation to obtain \(D z_y=B\), where \(D=\kappa'_5-X\kappa_4,\ B=J(XQ)-XJQ\), evaluated at \(y\). The two displayed equations then force
\[
 (JQ\,D-\kappa_4B)(B-P_3D)-QD(M_3B-JP_3D)=0
 \quad\text{at }y .
\]
The same conditional quartic and ordered-pair algebra as in the four-read packet makes this polynomial a unit on every role. No division by \(D,z_y,\delta\) is performed. Thus actual sixth restriction through row six is injective. This particular prefix conclusion only uses the one-block rank-three flag, not eight opposite blocks.

### Eight block tests earn a real sixth-only local axis

In the paid eleven-dimensional seam let \(\Pi\) be the eight independent high cubic local tests on the low side. The original low cubic has zero local pairings by eight genuine mixed moments. The grade-four \(z\) has seven moments, so \(\Pi z\) is a constant cofactor vector or zero. It cannot be zero: the whole clock hull of \(d,z\), of rank at least five by the four real passives, would fit into the invariant kernel of rank three. Thus the image has all eight components. The true \(F_5,F_6,H_7=F_6+XF_6\) have respective image ranks \(2,3,4\) from the shifts of \(z\) and the genuine mixed moment bounds. Here \(H_7\) has rank six in both orientations by the already paid leaking seam. The forward lift is inside the actual dead literal-origin-zero hyperplane; the reflected lift of \(F_6^-+YF_6^-\) uses only the equivariant zero-exterior-total cardinal reconstruction. Hence
\[
 K=F_6\cap\ker\Pi=H_7\cap\ker\Pi,\qquad
 \dim K=2,\qquad F_6=K+z\mathcal P_2
\]
hold for actual profiles, with \(K\) invariant. Its intersection with \(F_5\) is exactly the cubic line. Choose its other clock eigenaxis \(e\) (subtract the true head value by the cubic if necessary). Injectivity just proved makes \(e\) nonzero at one of the four actual passives \(v,w,x,y\), because its real head value is zero and the literal origin is pure-zero. Since those clocks are distinct, this is exactly one selected read; call its clock \(t\). Concentrate \(e\) at that physical row, without deleting any row, by its causal same-clock differences. The first six chronological rows, the head axis, \(z=N(ae_u)\) as a carried column and every true word grade are preserved. The other actual sixth-only marks are now zero away from that one physical row. At least five of the original seven moving seeded labels remain untouched since only the head/axis clock labels are affected. Thus the first fifth distinct nonzero seeded passive \(s\) exists and is moving: the unique forward unit is terminal, and the reflected exterior unit has seed zero throughout. Head-clock aliases remain allowed at different physical sites.

### Fit all strict inputs before the genuine fifth

The two real equations at \(y\) give the quadratic in its scaled read \(z_y\),
\[
        [JQ(y)-\kappa_4(y)z_y][z_y-P_3(y)]
            -Q(y)\,[M_3(y)z_y-JP_3(y)]=0 .
\]
Its leading coefficient is \(-\kappa_4(y)\), already a unit, and its constant coefficient is the negative of the previous fourth-passive comparison, also a unit. Hence the monic quadratic retains every actual \(z_y\), all invertible there. Put
\[
   \eta=(z_y-P_3(y))/Q(y),\qquad
   P_4=P_3+\eta Q,\qquad M_4=M_3+\eta\kappa_4,\qquad Q_5=(X-y)Q .
\]
The anchored \(P_4\) matches the actual four passive reads. Whenever the strict passive inputs really do match \(gP_4(X)\) at a subsequent row \(i\), the head tap is \(Z_i=z_i/a\), and the true degree-four \(\Delta P_4\) and \(Nz\) give
\[
 \delta_i(z_i-g_iP_4(c_i))=M_4(c_i)z_i-g_iJP_4(c_i).
 \tag{1}
\]
The head correction is included in \(M_4\); adding \(\eta Q\) changes it exactly by \(\eta\kappa_4\). No sixth axis is used in this fifth identity.

For the true degree-five \(\Delta Q_5\) use the genuine \(F_6=K+z\mathcal P_2\). Its head-refunded quadratic \(\kappa_5\) is fixed by \(JQ_5/z\) at the **three selected early passive rows off \(e\)**. At those real reads \(Q_5\) has only the head input and no current contribution. At any later row \(i\) up to the first fifth new seeded passive, its genuine \(\Delta Q_5\) equation is
\[
 \kappa_5(c_i)z_i+g_i Q_5(c_i)\delta_i=g_i JQ_5(c_i).
 \tag{2}
\]
Every strict passive seeded input has numerical label among \(0,v,w,x,y\), so its contribution is zero even with repeated clocks and transported seeds. The actual \(e\)-row is strictly earlier and contributes only its genuine scalar mark at a root of \(Q_5\); the **current** \(e\)-read is zero by concentration. No sixth lift is taken for a fifth.

The true \(E_4\) column \(P_4(X)g-z-[P_4(u)-z_u]e_u\) vanishes on the entire first-six prefix. Its commutator \((XN-NX-N^2)\) is a true sixth and vanishes there, hence is zero by sixth injectivity. At the first later actual mismatch to the strict \(P_4\) fit, its strict input is still zero, so that row has **actual diagonal zero**. This applies before the fifth new passive or at it if its own read differs.

There cannot be a first mismatch before that fifth: equation (2) and the unit \(\kappa_5\) at every available clock exclude seed-zero mismatches. For a nonzero seed at a repeat of zero or one of the three selected nonaxis passive labels, (2) gives the same seed-divided read as the old fit. At the remaining possible seeded repeat \(t\) (the early sixth-axis label), (1) and (2) with the now-earned zero diagonal require
\[
      \kappa_5(t)JP_4(t)-M_4(t)JQ_5(t)=0 .
\]
This is an exact tested unit. This is why a repeat of the actual sixth-axis clock is not silently treated as an ordinary repeat or deleted.

At the true fifth \(s\), if the read matches \(g_sP_4(s)\), equation (1) gives \(M_4(s)P_4(s)-JP_4(s)=0\) without touching the diagonal. Otherwise the commutator earns \(\delta_s=0\), so (1) and (2) again give \(\kappa_5(s)JP_4(s)-M_4(s)JQ_5(s)=0\). Both expressions are tested units. This proves the exclusion.

### One optional extension of the existing exact runner

Use the same square-free degree-75 \(\Xi\) bases, actual bad marked quadratic pair and complementary fourth-label quartic as in the preceding packet; no characteristic-zero factor degrees are guessed from residue degrees. Over that finite-free base adjoin the scaled fourth read by the paid monic quadratic above, and for the fifth label divide the complementary quartic by the genuine fourth linear factor and adjoin a root of its monic cubic. Keep all four possibilities \(t\in\{v,w,x,y\}\); in each, preserve both orderings of \(v,w\). The degree allowances per orientation are \(75\cdot2\cdot4=600\) for the through-six test, \(600\cdot2\cdot4=4800\) for the repeat tests and \(4800\cdot3=14400\) for the fifth tests.

At \(1013\) the replay checks the through-six cross on the full fourth-role algebra, all the \(\kappa_5\) units (old selected clocks, actual endpoint/raw roles, and the complementary cubic), the seeded \(t\)-repeat residual and both fifth residuals. Pair and fourth-value quadratic inverses use their explicit two-root norms; the fifth-root cubic uses the determinant of multiplication on \(1,s,s^2\). These are finite-free multiplication units and lift to the exact characteristic-zero algebras. All actual chronology, the scalar degrees and the kept quadratic are proved before reduction. It is unnecessary for any modular field factor to contain a reduction of the actual unknown tableau.

The runner's no-argument stdout remains exactly the old 420 bytes. Run `python -B ai-generated/research/dirk14-unpinned-phi-residual-fourth-passive-replay.py --eight-rank-three` from the repository root. It adds one line for those three pairs of algebra dimensions. The result is only the rank-three debit: the genuine two-fourth and fifth-only cases at a rank-four opposite fifth remain conditional on their separate exact guards.

## A paid raw mask reduces the actual fourth cut to the existing affine bank

**Result.** In either word orientation of the real unpinned one-exterior DIRK14 mask, suppose the true fifth has rank four and its maximal clock-invariant subspace \(K\) has rank two. After causal concentration the genuine passive fifth and sixth are \(z\mathcal P_1\) and \(z\mathcal P_2\), with true fifth lifts of both axes and of \(z,Xz\). Let \(T\) be the first three distinct nonzero seeded passive moving labels and \(y\) the fourth. There is **no exceptional passive read through that fourth**: no real nonzero \(z\)-read at zero seed or at numerical zero. This includes a fifth-only second axis and an exception between the third and fourth. No opposite support assumption or new exact check is needed.

Suppose an actual exceptional row has clock \(\tau\). It is strictly before the fourth because the fourth selected row itself has nonzero seed and nonzero clock. The masked profile \(W=(X-\tau)z\) has a genuine fifth lift. Every sixth used below is an actual compensated primitive \(NH-\Delta q\), with \(\deg q\le5\) and a true fifth \(H\) matching \(q(X)g\) throughout the stated cut. On its passives the scalar reads are \(gJq\). Each cut contains the actual exceptional row, where the scalar read is zero (also at seeded numerical zero since \(Jq(0)=0\)). Each quadratic multiplier of \(z\) therefore has the factor \(X-\tau\), giving an affine multiplier of \(W\). This makes no claim about arbitrary sixths or a leaking seventh.

Let \(U=X\prod_{x\in T}(X-x)\). Both \(U\) and \(XU\) match the **entire strict-before-fourth cut** using only the genuine fifth axes: every passive label with nonzero seed in it is in \(T\) or is numerical zero. Their two genuine sixths have scalar reads \(gA,gB\) with \(A=JU,\ B=J(XU)\). The affine quotients by \(W\) are independent: a nontrivial primitive combination vanishing on \(T\) would have four double roots \(0,T\) in degree at most six. Hence at every clock one of the two multipliers is nonzero. On the whole strict cut all seed-divided passive repetitions now agree, and \(W\) is zero on every zero-seed or numerical-zero passive row. This earns an actual anchored cubic fit \(p_3\) to \(W\) on that entire cut, not a fit just at the three selected physical reads. Advance its matching true fifth (including the real fifth axes), so \(gJp_3\) has an affine multiplier of \(W\) as well.

These are exactly the three paid affine ratios in the existing [conditional \(\Phi\) fourth-passive proof](#conditioning-on-the-bad-triple-removes-three-invariant-fifth-axes). Its cofactor identities, including the two-zero-cofactor limb, give \(\Phi(T)=0\) and its exact degree-45 bases give the same calibrated \(p_3\) after scaling \(W\). Now \(K_4=(X-y)U\) matches through the **actual fourth** by the actual fifth axes. Its compensated sixth is again affine over \(W\), so on the old three reads its multiplier is the same \(\alpha=\beta-y\gamma\) as there. The old quartic-algebra unit proves \(\alpha(y)\ne0\) and hence determines the real fourth \(W\)-read. Set \(p_4=p_3+\lambda U\) using that read. This matches the whole actual cut, including every earlier passive and the real current input; restore the true fifth axis marks. Its compensated sixth is again affine over \(W\) since every chosen exception precedes the fourth. Its older affine values and real current equation are precisely the previously tested \(Jp_4(y)-q_y(L_0+\lambda\gamma)(y)=0\), an exact unit in the old complementary quartic algebra. The contradiction uses the unchanged degree-45/rank-180 source and stdout.

The elementary two-exception argument remains an independent shorter proof of that subcase. The [previous linear fourth-only argument](https://github.com/dzhang314/RKResearch/blob/7962ef6cd/ai-generated/research/DIRK14-ONE-EXTERIOR.md#one-actual-exceptional-read-a-linear-fourth-knot-guard) and its replay are retained for provenance, but are not needed here. A cut with no exceptional read is not excluded, and no statement is made about new exceptional reads after the fourth or about rank-one invariant (K).


## The actual early row positions in the unpinned rank-two fifth chart

**Result.** In either word orientation of real width-twenty unpinned one-exterior DIRK14, suppose \(f_5=4\) and the maximal clock-invariant fifth \(K\) has rank two. Concentrate its two coordinate axes causally. Through the fourth distinct nonzero seeded passive there are only the literal origin, the four actual distinct seeded passive reads, and whichever of the two genuine axes have already occurred. In the one-block cubic case with a true fifth-only second axis \(e\), that axis occurs at an actual chronological position 3–5, and the fourth passive is row 7 (physical 7 forward or 14 reflected). The remaining no-exception carrier is not excluded. No replay is added.

### A first interposed passive would be sixth-clean

The established paid raw-mask transfer excludes any actual passive nonzero \(z\)-read at zero seed or numerical zero through the fourth passive. Stop at the first intervening passive, different from the literal origin, which is seed zero, has numerical zero, or repeats an earlier nonzero seeded passive clock. In either seeded case subtract an earlier same-clock passive donor with nonzero seed (the literal origin for numerical zero) so the row becomes seed zero. This causal clock-commuting similarity fixes both genuine fifth coordinate axes and leaves the four selected labels and their first selected physical rows unchanged. The same raw-mask transfer applies to the carried word: if the new \(z\)-read were nonzero it would be an excluded actual exception. There is no need to divide by a primitive multiplier at a repeated label.

The resulting row is genuinely sixth-clean: \(F_6=K+z\mathcal P_2\) on passives. Advancing either true fifth coordinate axis is an actual sixth, so its strict tap into either earlier axis is zero. Before this first intervening passive, all remaining strict donors are the literal origin and at most three distinct nonzero seeded passives. The true scalar discrepancies of \(1,X,X^2,X^3\) vanish at the current row, and its own seed is zero, so these give up to four Vandermonde equations on the remaining strict taps with their actual nonzero seed factors. They are all zero. A seedless row with no strict tap is invisible to every word, contradicting the full actual \(E_{11}\). This argument uses neither a one-block cubic nor a genuine fourth lift of either axis.

### A fifth-only axis cannot follow the third detected passive

Here assume a single-block true cubic and a fifth-only second axis \(e\). Suppose \(e\) is later than the third passive. The contiguity just proved gives actual chronological rows \(0,u,v,w,x\) through that third read, with the real cubic solely at the head \(u\), physical row 2 in the carried orientation. Normalize nonzero selected seeds by diagonal similarity. Write \(Z=N e_u\) for its normalized coordinate advance, a genuine fourth. Its actual read at \(v\) is \(-v^3/[6u(u-v)]\ne0\) by the two true power moments, and its passive projection is a nonzero constant multiple of \(z\): the projection of a genuine fourth and its shift are both affine multiples of \(z\), on the actual cyclic support of at least five labels. Hence on the first five rows the real \(F_4,F_5\) restrict exactly to \(\langle d,Z\rangle,\langle d,Z,XZ\rangle\), because the true fifth axis \(e\) is still absent. The genuine \(C(2)\) and \(D(2)\) are paid by tight equality, not by global fifth rank three.

This prefix instantiates the first three reads of the published [typed \(\Xi\) carrier](#four-actual-typed-reads-at-a-one-axis-exceptional-terminal-weight). Its \(q,Xq,NZ\) equations are actual through \(x\), with only the real head mark and the normalized current input. The typed comparison gives \(Z_v,Z_w\ne0\), \(k\ne0\), and \(\Xi(v,w;x)=0\). The commutator of \(q(X)g-q(u)e_u\) is a genuine fifth and vanishes strictly before \(x\); its coefficients on \(d,Z,XZ\) are zero by the \(u,v,w\) reads, and the later \(e\)-component has zero read at \(x\). Thus the real \(x\)-diagonal is zero and \(Z_x=Jq(x)/k\). The existing exact \(\Xi\) guard proves \(Jq(x)\ne0\) at every such moving role. No global vanishing of the commutator is asserted.

Now \(Ne\) is a genuine sixth. Causality gives zero reads at the three earlier passives \(v,w,x\), where \(z\ne0\) at three distinct clocks. Its quadratic multiplier of \(z\) must therefore be zero, so \(Ne\in K\). Its earlier \(d\)-axis read is also zero, hence \(Ne=N_{ee}e\). The actual clock preserves the same line, \(Xe=t e\), and the true scalar output \(S\) annihilates \(e\) because \(e\) is pure. It follows that every row word \(S\,w(X,N)\) annihilates \(e\). Replacing \(X\) by \(I-X\) does not change this conclusion, so the actual opposite word span, obtained by transposition and physical reversal, also misses this nonzero direction. This contradicts its full \(E_{11}\).

Consequently \(e\) occurs before the third passive, in chronological position 3, 4 or 5; the fourth passive is exactly row 7. Only the default pre-existing \(\Xi\) calculation is used, not the rank-through-six add-on, any opposite cubic count, or any reflected rooted product. The no-exception cases at those three placements remain.


## A fifth-only early axis must make a genuine new scalar mark

**Result.** In either orientation of the one-block cubic, rank-four fifth, rank-two invariant \(K\) unpinned one-exterior DIRK14 carrier, concentrate the actual cubic \(d\) and the true fifth-only axis \(e\). Use the established contiguity and early-axis result: \(e\) occurs at chronology 3–5 and the first four distinct nonzero seeded passives are \(v,w,x,y\), with the real fourth passive at row 7. Let \(t\) and \(g_e\) be the clock and carried seed of \(e\). Then
\[
                  g_e\,t(t-v)(t-w)\ne0 .
\]
In particular the axis is not seedless, numerical zero, or a first-/second-passive clock copy. The actual \(t\) is moving; it may still equal \(x\) or \(y\), and the surviving active early placements are not excluded. No replay is added.

### Calibrate at the first actual nonhead observer

Suppose \(g_e q(t)=0\), where \(q=X(X-v)(X-w)\). All actual \(q\)-inputs strictly before \(x\) now vanish except possibly the head, including the fifth-only axis. Normalize nonzero seeds. Use \(Z=N e_u\) at the actual cubic head \(u\), so \(F_4=\langle d,Z\rangle\) and \(F_5,F_6\) have respectively affine and quadratic passive \(Z\)-profiles.

Take the first actual nonzero seeded nonhead observer. If the axis is later than the first passive, this observer is that passive. If the axis is earlier than both passives, it is chronological row 3 and has a nonzero seed at a nonzero clock distinct from \(u\), by the already exact leading-three seed lemma. Its zero \(q\)-mark then means \(t\in\{v,w\}\), and it is the observer itself. In this second case use \(t\) as the **first numerical label** of the old pair, not as an \(F_5\)-passive. The two old labels in the scalar identities can be ordered this way because the actual fits still include both passive rows. Write \(\nu\) for the calibrated label and \(\mu\) for the other. At the observer the only earlier nonzero positive-power scalar input is the actual head, and its true cubic read is zero. Thus the same two power moments give \(Z_{\rm obs}/g_{\rm obs}=-\nu^3/[6u(u-\nu)]\), and the true fourth \(\Delta X^3\) there gives the same head coefficient \(\alpha=u(u-\nu)(2u-\nu)/2\). If the observer is the fifth-only axis, its \(F_4\) read is legitimate: \(e\) is **not** an extra direction of \(F_4\).

### No hidden mark remains in any typed cut

On every row off \(d\) strictly before \(x\), including \(e\), the actual \(\Delta q\) then gives
\[
                k Z_i=g_iJq(c_i),\qquad k=q(u)-\alpha.
\]
The same two degree-three/four equations at the true passives give \(k\ne0\), both old \(Z\)-reads nonzero, and the usual half-clock factors, exactly as in the typed proof. When the observer is \(e\), this equality transfers the calibrated normalized value to the real passive of its clock. All affine \(F_5\)-multipliers below are determined on the **two actual passive rows**, never on \(e\).

In particular the anchored quadratic \(P\) through the two real old reads also matches \(Z_e\): if \(g_e=0\) or \(t=0\) both reads are zero, while for \(t=\nu\) or \(\mu\) it is the same normalized read. The later cubic \(P_3=P+\lambda q\) retains this match. Thus the genuine \(q,Xq,Q,XQ\) inputs, with \(Q=(X-x)q\), have no \(e\)-mark at any of their actual cuts; and the true \(NZ\) comparisons with \(P,P_3\) carry no hidden correction there. The commutator on \(q(X)g-q(u)e_u\) vanishes strictly before \(x\). Its \(d,Z,XZ\) coefficients vanish by the actual head and two old passive reads; a possible fifth-only \(e\)-component has zero read at \(x\). The actual \(x\)-diagonal is therefore zero, and the same typed \(\Xi\) relation and nonzero \(Jq(x)\) guard apply. The real fourth-\(y\) equations are the unchanged degree-four primitive and \(NZ\) comparison on the actual cut through that row.

Finally \(\Delta(XQ)\) is a genuine sixth. On the passives its \(Z\)-multiplier is quadratic, so the same actual \(v,w,x\) reads determine the quadratic head refund and the existing [conditional through-six cross](#a-sixth-already-detected-at-the-actual-sixth-row) applies at \(y\). Its unit rules out the \(q\)-zero-mark case. This uses the *passive* \(Z\mathcal P_2\) band, not a rank-four claim on the whole seven-row prefix with \(e\) included. Neither a fourth lift of \(e\) nor an artificial passive read at \(e\) is used.


## The Φ limb of the active slot-five third-passive alias

**Result.** In either actual word orientation of the unpinned one-exterior DIRK14 chart, take the one-block cubic carrier with true fifth rank four and an invariant rank-two \(K\) whose second axis \(e\) is fifth-only. Suppose this actual seeded axis is at chronological row 5 and has the clock \(t\) of the third distinct seeded passive. Then the first three passive moving labels \(v,w,t\) cannot be a \(\Phi\)-vanishing triple. This concerns only the alias \(t=x\), slot 5, and \(\Phi=0\); it does not remove the separate \(\Theta\) limb or other slots. No opposite support premise is added.

### Actual contacts through the third passive

Use the already paid contiguity and \(q\)-mark: the physical order in this orientation is \(0,u,v,w,e,x,y\) with \(x\) at clock \(t\), and there are four distinct nonzero passive moving clocks \(v,w,t,y\). Normalize nonzero seeds. Write \(e_u\) for the true cubic head coordinate, \(a=u(u-v)\ne0\), \(z=aNe_u\), \(s=v+w,\ m=vw,\ \ell=v-2w,\ r=2v-w\), and \(R=(X-v)(X-w),\ q=XR\). The first two actual passive rows occur before \(e\), so the published typed formulas apply at them without any hidden mark. In particular \(z_v=-v^3/6,\ z_w=w^3r/(6\ell)\ne0\), the true half-clock factors \(\ell,r\) are nonzero, and the paid functions are
\[
 k=\ell/2,\quad D=-[ms+(4s^2-21m)X]/(10r),\quad B=J(Xq)-XJq,
\]
\[
 P=X[ms+(3m-s^2)X]/(6\ell),\qquad
 M=[s^3-3sm+3(s^2-6m)X]/(6\ell r).
\]
Here \(P\) fits the two old genuine \(z\)-reads, and \(M\) is the corresponding old affine head-refunded \(Nz\) multiplier. Use \(z_t\) for the actual passive read at \(x\), not at \(e\).

The true \(q,Xq\) equations at \(x\) see the real head mark and the two physical contributions at clock \(t\), with total actual tap \(N_{x,e}+\delta_x\). Subtracting \(t\) times the first from the second therefore gives \(D(t)z_t=B(t)\). If \(D(t)=0\), then \(B(t)=0\), and the old identity \(D Jq-kB=-X^2 R\,\Xi/(20r)\) gives \(\Xi(v,w;t)=0\). The tracked \(\Phi,\Xi\) norms in this orientation are coprime. If instead \(z_t=0\), the true sixth primitives \(J[(X-t)q]\) and \(J[X(X-t)q]\) both vanish at \(t\) by genuine fifth compensation through \(x\) (the axis has clock \(t\)). This contradicts the nonzero entries of their cofactor vector in the tracked \(\Phi\) algebra. Thus \(D(t),z_t\ne0\) here. The other divided numbers below are the already nonzero actual distinct clock gaps, \(\ell,r\), and \(q(t)=tR(t)\ne0\).

Let \(P_3=P+\eta q\) with \(\eta=(z_t-P(t))/q(t)\), so it fits the actual passive \(z\) at \(0,v,w,t\). This fit need not fit \(z_e\): set \(\Delta=z_e-z_t\). With \(M_3=M+\eta k\), the true \(Nz\) equation at \(x\) is
\[
                   N_{x,e}\Delta=M_3(t)z_t-JP_3(t)=:\Pi .
\]
Indeed the current \(x\)-mismatch is zero, the old passive \(v,w\)-inputs match, and the only additional input apart from the actual head correction is the measured e-axis mismatch. No diagonal is dropped. Since \(Ne\) is a true sixth and is zero at the two preceding passives \(v,w\), its passive \(z\)-multiplier is a scalar multiple of \(R\). Thus at the **later actual fourth passive** the uncompensated true e input in \(Nz\) is exactly
\[
               N_{y,e}\Delta=\tau R(y)z_y,\qquad
               \tau=\Pi/[R(t)z_t].
\]
For \(NXz\) that e term is multiplied by \(t\). This is the actual later tap constraint, not a replacement by a scalar fit through an aliased row.

### Eliminate the actual fourth diagonal and read

Put \(Q=(X-t)q\), \(k_4=D+(X-t)k\). Both \(Q\) and \(XQ\) mask the true physical \(e\)-input and all old passive inputs through \(y\); they leave the real head and current marks. The head-refunded true \(\Delta(XQ)\) is quadratic on the passives, with multiplier \(k_5\) interpolated from \(J(XQ)(b)/z_b\) at \(b=v,w,t\). Subtracting \(y\) times the \(Q\)-equation gives
\[
 D_5(y)z_y=B_5(y),\qquad D_5=k_5-X k_4,\quad B_5=J(XQ)-XJQ.
\]
For \(NXz\) use the actual strict fit \(XP_3\), including the original head correction and the physical excess at \(e\). The combined quadratic \(M_4\) is determined by \(J(XP_3)(b)/z_b\) at \(v,w\) and \([J(XP_3)(t)+t\Pi]/z_t\) at the actual \(x\). The real \(y\)-row equations are therefore
\[
\begin{split}
 \delta_y(z_y-P_3(y))+\tau R(y)z_y&=M_3(y)z_y-JP_3(y),\\
 y\delta_y(z_y-P_3(y))+t\tau R(y)z_y&=M_4(y)z_y-J(XP_3)(y).
\end{split}
\]
After eliminating the same current diagonal and using the scalar \(D_5 z_y\) equation, the necessary residual is
\[
 E_1=\big[M_4-XM_3-(t-X)\tau R\big]B_5
                 -\big[J(XP_3)-XJP_3\big]D_5,\qquad E_1(y)=0 .
\]
We do not divide by \(D_5(y),z_y,\delta_y\), or any current stage difference.

### A finite-free extension of the existing Φ check

Use the existing simple normalized degree-45 \(\Phi\) parameter algebra in each orientation and its unique exact elected moving triple \(P_T\), obtained by the already verified rank-34 trace-adjugate provider. This also gives the monic complementary fourth-label quartic \(Q_{\rm mov}\). Adjoin \(t\) by \(P_T\), then \(v\) by the complementary monic quadratic, with \(w\) its other root. Finally adjoin the actual fourth \(y\) by \(Q_{\rm mov}\). All three choices of alias member, both orders of the other pair, and all four distinct fourth-label roles are retained: dimension \(45\cdot3\cdot2\cdot4=1080\) per orientation.

At \(1013\), on every old base component the replay checks the displayed denominators by actual cubic/quadratic inversions. It multiplies \(E_1\) in the monic fourth algebra, then takes the quartic, ordered-pair and cubic multiplication determinants. The resulting norms to \(\mathbb F_{1013}\) are \(840\) and \(110\), respectively. A unit of this residue ring lifts to the exact finite-free ring; no reduction of an unknown tableau or characteristic-zero residue-factor identification is used. The necessary residual is therefore nonzero at every actual fourth role in the \(\Phi\) limb, a contradiction.

Run `python -B ai-generated/research/dirk14-unpinned-phi-residual-fourth-passive-replay.py --slot5-alias-phi` from the repository root. The first 420 bytes of this mode are the existing default output. All existing modes retain their byte-identical outputs; the new check does not expand the other moving terminal divisors.


## The fixed Jacobi degeneration in the slot-five third-passive alias

**Result.** In either word orientation of the real unpinned one-exterior DIRK14 carrier with a one-block cubic, rank-two invariant fifth, and an active fifth-only axis in chronological slot 5 at the third passive clock \(t\), the degenerate case \(D(t)z_t=0\) is impossible. Here \(D,z_t\) are precisely the scaled head refund and actual third passive read used in the existing slot-five alias proof. No assumption \(\Phi=0\) is made. This does not decide the remaining \(\Theta\) limb or other positions.

### Earn the rigid triple without a denominator

The first two distinct seeded passive moving labels \(v,w\) actually precede the axis; the third passive and the earlier seeded axis have the same clock \(t\), distinct from \(0,v,w\) by the genuine nonzero mark. Let \(s=v+w,\ m=vw\), \(q=X(X-v)(X-w)\) and \(U=(X-t)q\). The actual \(q,Xq\) rows at the third passive have the same earlier-axis and current scalar clock, so the true comparison there is \(D(t)z_t=B(t)\), with \(B=J(Xq)-XJq\). The paid factor identity \(D Jq-kB=-X^2(X-v)(X-w)\Xi/(20r)\) uses only the nonzero prior half-clock factors. If \(D(t)=0\), then \(B(t)=0\) and \(\Xi(t)=0\). Comparing the two numerators \(ms+(4s^2-21m)t\) and \(ms+(s^2-6m)t\) gives \(s^2=5m\); the latter then gives \(t=s\).

If \(z_t=0\), both actual \(U,XU\) inputs match through the third passive using the true fifth axes: \(U\) masks both physical sites at \(t\), not just the current one. Their genuine compensated sixths at that passive give the two zero anchored primitives \(JU(t)=J(XU)(t)=0\). With \(t\ne0\) these are
\[
   3t^2-5st+10m=0,\qquad 2t^2-3st+5m=0.
\]
Again \(s=t,\ m=t^2/5\). This also covers \(B(t)=0\) when \(D(t)\ne0\). Both cases force the actual three moving roots \(t,rt,(1-r)t\) with \(r^2-r+1/5=0\).

### Two exact degree-twelve comparisons, no moving scan

Write the actual oriented moving polynomial as \((1-\sigma)L+\sigma Q\), where \(L=L_7\), \(Q=XD_6\) forward and both are reflected together in the opposite orientation (a common sign is immaterial). A necessary pair is
\[
   L(X)Q(rX)-Q(X)L(rX)=0,\quad
   L(X)Q((1-r)X)-Q(X)L((1-r)X)=0
   \quad\text{at }X=t .
\]
No endpoint value or scalar terminal weight is inverted. Both degree-fourteen terms cancel identically, and the exact common factor \(X\) is removed since the actual scale \(t\ne0\). Hence each deflated degree is at most twelve **before** reduction. At \(1013\), \(1/5\) is a nonsquare and the Jacobi quadratic is irreducible. Both deflated polynomials have degree exactly twelve, and gcd one in its residue field, in **each** orientation. Thus the degree-preserved Sylvester determinant is a unit in the finite-free localized rational quadratic algebra and under either actual real evaluation of \(r\). No real moving tableau is specialized modulo \(1013\); all its roles are already represented by these fixed ratios.

The same tracked runner adds only the optional \(\texttt{--slot5-alias-jacobi}\) entry point (three existing polynomial helpers and the shared clock arrays). The default, one-exception, high-eight rank-three and \(\Phi\)-alias modes retain their previous output bytes. This check removes only the fixed-ratio degeneration; the required separate \(\Theta=0\) analysis is not included.


## Necessary clock factors in the active slot-five third alias

This is a symbolic reduction, not a moving-family exclusion. Keep the actual role and notation of the first \(\Phi\)-limb packet. For the active fifth-only axis \(e\) at chronological slot five, with \(t=x\), suppose \(D(t),z_t\ne0\). In addition to the required \(E_1(y)=0\), the actual degree-four \(Q\) comparison and the measured \(Nz\) equation give
\[
 E_2=(JQ D_5-k_4B_5)(B_5-P_3D_5)
       -Q D_5[(M_3-\tau R)B_5-JP_3D_5],\qquad E_2(y)=0 .
\]
Indeed \(\delta_y Q(y)=JQ(y)-k_4(y)z_y\), the same physical diagonal occurs in \(Nz\), and \(D_5(y)z_y=B_5(y)\). Polynomial elimination does not invert \(D_5(y)\). The \(e\)-mismatch term \(\tau R(y)z_y\) is paid by the actual earlier alias and the true quadratic \(Ne\), not set to zero.

Moreover the true mismatch \(z_e-z_t\) cannot vanish. The two physical \(q\)-rows at the alias have the real effective diagonals \(\delta_e\) and \(\delta_x+N_{x,e}\). Equal normalized \(z\)-reads would force these equal because \(q(t)\ne0\). Then the \(e\)-offset in the true \(\Delta(Xq)\) and the \(e\)-offset in the true \(Nz\) both vanish, by subtraction of those two physical equations; \(F_5\) is generated by \(d,Z,XZ,\Delta X^4,NZ\), contrary to the fifth-only axis. Since \(Ne\) has passive multiplier proportional to \(R\), that multiplier is not zero: otherwise causality and the earlier head give \(Ne=\delta_e e\), an invariant line invisible to every opposite word. Thus \(\Pi=N_{x,e}(z_e-z_t)\ne0\), and the old typed identity gives
\[
 \Pi=\frac{t^3 R(t)\Xi(v,w;t)^2}{200\ell r^2D(t)^2}.
\]
In particular \(\Xi(v,w;t)\ne0\).

### Exact deflations and the remaining quartic

As polynomial identities in the fourth clock \(Y\), deflate \(E_1\) by \(Y^3R(Y)(Y-t)\) and \(E_2\) by \(Y^4R(Y)^2(Y-t)^2\). All removed clock factors are nonzero at the actual \(y\). The resulting degrees are at most three and four. The companion exact symbolic calculation forms their homogeneous Sylvester resultant, normalizing \(v=1\); this suffices by homogeneity since the actual \(v\ne0\). For \(s=v+w,\ m=vw\) define
\[
\begin{split}
\Theta={}&27s(s^2-6m)(s^2-5m)t^4\\
 &+(-3375m^3-135m^2s^2+378ms^4-43s^6)t^3\\
 &+3ms(2700m^2-930ms^2+77s^4)t^2\\
 &-15m^2(675m^2-195ms^2+11s^4)t
   -125m^3s(2s^2-9m).
\end{split}
\]
The exact normalized resultant (at \(v=1\)) is
\[
 -\frac{t^2w^2\,\Xi(v,w;t)^6\,\Phi(v,w,t)\,\Theta(v,w,t)^2}
 {16796160000000\,(2w-1)^4(w-2)^7
  [ms+(4s^2-21m)t]^4[3t^2-5st+10m]^8}.
\]
All these denominators are nonzero under the stated role gauges: \(2w-1,w-2\) are the already earned half-clock factors, and the last two represent \(D(t), B(t)=D(t)z_t\). Therefore \(\Phi\Theta=0\) is necessary. This is a four-knot local calculation with the genuine later \(Ne\) tap; it makes no claim about \(\Theta\)-roots on the common moving family.

If \(D(t)=0\), the actual scalar \(B(t)=D(t)z_t\) gives \(B(t)=0\), and the paid \(\Xi\) identity gives \(\Xi(t)=0\). Combining the latter with \(D(t)=0\) gives \(s^2=5m,\ t=s\). If instead \(z_t=0\), the two actual sixth primitives of \((X-t)q, X(X-t)q\) both vanish at \(t\); their values give \(3t^2-5st+10m=2t^2-3st+5m=0\), again \(t=s,\ m=t^2/5\). Thus the denominator-degenerate branch is the separate fixed Jacobi ratio \(v/t,w/t\) given by \(Y^2-Y+1/5\). The Jacobi result above handles this ratio, and the next subsection handles the other factor.

The [symbolic resultant replay](dirk14-slot-five-alias-symbolic-resultant.py) runs with Python and SymPy. Independent execution verified all deflations and the exact factored identity, with stdout SHA-256 `01ae8a74e20a42433b048aab9ae9cf59b54d7577785bfc364702c65dbff76605`.

## The Θ limb of the active slot-five third-passive alias

**Result.** Keep the real width-twenty unpinned one-exterior DIRK14 mask, either actual word orientation, and the one-block cubic with a rank-two invariant fifth and a truly fifth-only second axis. Suppose that axis is at chronological slot 5, seeded at the third-passive clock \(t\). Then its actual moving triple \(v,w,t\) cannot have \(\Theta(v,w,t)=0\). No opposite support count, new ordinary stage bound, or claim about slots 3–4 or \(t\ne x\) is made.

Write \(s=v+w,m=vw\) and
\[
\begin{split}
 \Theta={}&27s(s^2-6m)(s^2-5m)t^4\\
 &+(-3375m^3-135m^2s^2+378ms^4-43s^6)t^3\\
 &+3ms(2700m^2-930ms^2+77s^4)t^2\\
 &-15m^2(675m^2-195ms^2+11s^4)t-125m^3s(2s^2-9m).
\end{split}
\]
The already proved fixed Jacobi degeneration gives the nonzero \(D(t),z_t\) needed in the local equations of the slot-five \(\Phi\) proof. Those actual equations, including the independent earlier \(Ne\)-tap and the later \(NXZ-y\,NZ\) contact, did not require \(\Phi=0\) once the denominators were paid. Hence their same \(E_1(y)=0\) is necessary in this limb. We retain the actual third-passive marked role and order of the first two true passives; there is no substitute value at the seeded fifth-only axis.

### The degree-240 normalized norm and its exact role projector

For the monic moving seven-clock polynomial take its companion \(A\), or \(I-A\) in reflection. Let \(S,M\) be the pair-sum and pair-product operators on the exterior two-space; use the tag independently on the seven-space. The \(147\)-dimensional \(\Theta(S,M,A)\) operator has the desired \(105\) distinct pair/tag entries and \(42\) unwanted diagonal entries. For computing the norm, their total is the determinant on the full ordered pair tensor space of
\[
 \Theta(v,w,v)=-v^3(16v^6-189v^5w+879v^4w^2-2007v^3w^3+
                         2280v^2w^4-1152vw^5+227w^6)
\]
with the seven self-entries \(-54v^9\) removed. This uses a \(49\)-dimensional exact determinant. Sampling skips only zero division in that known diagonal factor, not any root of the normalized distinct-role norm. A separate direct unordered-pair/tag comparison at the real Gauss split reduction \(101533\) gives the same two products \(1136,1136\).

Let \(\ell=8-7\sigma\). The moving leading coefficient is \(429\ell\); at \(\ell=0\) the next coefficient is \(1716/7\) forward (nonzero also in reflection). The reciprocal polynomial therefore has one simple zero at the origin there. Exactly one moving root has a simple pole; the other roots stay bounded. In a pair role the degree in a single pair root is at most six and the tagged degree is at most four. There are 30 roles where the pole is a pair root and 15 where it is the tag. Thus the distinct-role norm has pole order at most \(30\cdot6+15\cdot4=240\). It is symmetric in moving roots and has no other finite poles, and the monic clock coefficients are bounded at parameter infinity. Multiplication by \(\ell^{240}\) gives a polynomial of degree at most 240 before reduction. Interpolation with two extra evaluations at \(1013\) proves degree exactly 240, leading residues \(1006,501\), no \(\ell\) factor and square-freeness in both orientations.

For exact role election do not assume the diagonal factor is a unit at a root of this normalized polynomial. On the same pair/tag tensor let \(J=A_{\rm tag}^2-SA_{\rm tag}+M\). Its eigenvalues are \((t-v)(t-w)\). Its characteristic polynomial is \(X^{42}H(X)\), with \(H(0)\) a unit when the moving roots are simple (a signed fifth power of their monic discriminant). Thus \(\Pi=I-H(J)/H(0)\) is the exact distinct-role projector. The commuting operator \(\Theta\Pi+I-\Pi\) has the true \(\Theta\) entries on distinct roles and \(1\) on the unwanted diagonals. Over the degree-preserved finite-free parameter base, its determinant is zero and its adjugate trace is a unit: simple moving roots and the square-free normalized norm imply exactly one vanishing distinct role at each parameter root. Tracing the adjugate against \(S,M,A_{\rm tag}\) and dividing by its trace gives the elected exact \(s,m,t\). This projector is for the arithmetic transfer proof; the residue implementation recovers the same role without taking the projector's matrix inverse or recomputing it in the large residue fields.

### The actual fourth-role unit

Over every residue parameter field the moving leader, endpoint values and discriminant are checked units. The unique marked tag is Frobenius-stable and hence linear there. Its unordered pair consists of either two linear roots or one irreducible quadratic. Compute the degree-one and degree-at-most-two parts by the exact Frobenius polynomial gcds, verify their full products, and then check that exactly one distinct pair/tag vanishes. For the large components the replay applies Frobenius by the power basis \(\sigma^j\mapsto (\sigma^p)^j\) in the parameter field and by substitution of \(X^p\) in the moving polynomial quotient. The split exponent uses the exact product of the iterates of the \((p-1)/2\) power, not a sampled root.

The elected cubic \((X-t)(X^2-sX+m)\) exactly divides the monic moving polynomial, by the elected role in characteristic zero and the finite-free base embedding. Its monic complementary quartic includes the actual fourth \(y\). Adjoin \(v,w\) in both orders via the monic quadratic, then \(y\) via that quartic. This is a rank \(240\cdot2\cdot4=1920\) algebra in each orientation. The exact same shared contact computation as in the \(\Phi\) packet checks every denominator in the complete ordered-pair algebra. Compute the quartic multiplication determinant of \(E_1\), followed by the ordered-pair and parameter determinants. At \(1013\) the base factors have degrees \([1,1,5,6,29,198]\) forward and \([2,21,50,64,103]\) reflected, and the resulting norms are \(544,135\). All components are retained, including any modular overlap with another old norm. The checked nonzero residues lift to units in the exact finite-free algebra, contrary to the actual required \(E_1(y)=0\).

Run the existing shared runner with \(\texttt{--slot5-alias-theta}\) from the repository root. No other mode is changed and no wider moving-role scan is used. Combined with the separately proved \(\Phi\) limb, fixed Jacobi degeneration and symbolic \(\Phi\Theta\) factor identity, this removes the active slot-five third-passive alias, and no other placement.

The independent exact replay of the Θ mode produced stdout SHA-256 `2d24ada991f584f09c2b1d8326891cf9a0d734e73de5725f9b833b1007bd655f`.


## The actual fourth passive detects the seventh band in the nonalias slot-five chart

**Result.** In the real ordinary order-fourteen width-twenty unpinned one-exterior DIRK14 chart, take the one-block forward cubic carrier with true fifth rank four and invariant rank-two \(K\) whose other axis \(e\) is fifth-only. Suppose the actual forward \(e\) is physical five, and its clock \(t\) differs from the clock \(x\) of the third distinct nonzero seeded passive. Then the first four actual passives have nonzero genuine fourth reads and **all of physical 1–7 are dead**. In particular the true dead seventh band is detected through7. This does not assume eight opposite cubic blocks, and does not exclude the dead physical-seven carrier or another placement. There is no new replay.

Use the already paid actual positions \(0,u,v,w,e,x,y\) and the nonzero \(q\)-mark, so \(t\notin\{0,v,w,x\}\) and the seed at \(e\) is nonzero. In the carried forward word \((C,N,g)\) normalize the selected nonzero seeds to one. The causal changes concentrating \(K\) have affected only dead coordinates, and do not change any actual live status or the exact silence \(F_6^+\subset D\). Write \(d\) for the true cubic axis at \(u\) and \(z=u(u-v)N e_u\) for the scaled true fourth. The paid bands on passives are \(F_5=z\mathcal P_1\) and \(F_6=z\mathcal P_2\), besides the two actual axes. The first two passive reads, each before \(e\), satisfy
\[
 z_v=-v^3/6,\qquad z_w=w^3(2v-w)/[6(v-2w)]\ne0 .
\]
Indeed the first value is the actual two-power fit. For \(q=X(X-v)(X-w)\), its fourth discrepancy has constant \(z\)-multiplier after the head is refunded, so \(Jq(v)/z_v=Jq(w)/z_w=(v-2w)/2\); if \(v=2w\) the actual \(Jq(w)\ne0\) forbids it. If \(2v=w\) the zero \(z_w\) instead contradicts the actual fifth discrepancy of \(Xq\) at \(w\), where \(J(Xq)(w)\ne0\).

The axes and physical 3/4 are dead. If \(z_x=0\), its entire actual sixth is clean by the passive band. Then true \(Nd,Ne\) kill its taps to both axes, and true \(Nz,N(Cz)\) kill both strict taps to \(v,w\), since their clocks are distinct and their fourth reads nonzero. Its first and second scalar moments would require its diagonal to be \(x/2\) and \(x/3\). Thus \(z_x\ne0\), and physical 6 is dead.

### At a hypothetical sixth-clean seventh row, the diagonal is nonzero

Assume \(z_y=0\). Its whole actual sixth is then clean, whether or not it is weighted. It ignores both actual axes, its two marked advances are zero, and its exact scalar quadrature through degree five is on \(0,v,w,x,y\), with its actual diagonal at \(y\).

Suppose the real diagonal at \(y\) is zero. In this paragraph scale all numerical values by \(y\), so \(y=1\). The quadrature is now on \(0,v,w,x\), and annihilates the two marked sums \(z,Cz\). Write \(s=v+w,\ m=vw\). The two actual hull primitives give
\[
 h_1=1/5-(s+x)/4+(m+sx)/3-mx/2=0,\quad
 h_2=1/6-(s+x)/5+(m+sx)/4-mx/3=0 .
\]
The two marked zero sums make the old three taps times their \(z\)-reads proportional to \((1/P_{\{v,w,x\}}'(b))_b\), with zero scale allowed. Use the degree-three scalar cardinals at \(v,w\), with \(A(a,b)=1/4-(a+b)/3+ab/2\). Equality of the first two cofactor entries is
\[
 v^2(v-2w)A(w,x)+w^2(2v-w)A(v,x)=0.
\]
After dividing by \(v-w\ne0\), the left side is
\[
 c=s^2(1/4-x/3)+sm(x/2-1/3)+m(x-3/4).
\]
The two linear-in-\(x\) determinants of \(h_1,h_2\) and \(h_1,c\), up to nonzero rational factors, are
\[
 R=50m^2-60ms+45m+15s^2-20s+6,\qquad
 T=10m^2-4ms-3m+s^2 .
\]
Their elementary quadratic Sylvester determinant in \(m\) is \(400(s-1)^2(5s-6)^2\); no slope or pivot is inverted. At \(s=1\), \(R-5T=0\) gives \(m=1/5\), and \(h_1=0\) gives \(x=1\), forbidden. At \(s=6/5\), the same subtraction gives \(m=3/10\) and \(h_2=1/600\ne0\). Hence the actual diagonal at this sixth-clean \(y\) is nonzero.

### One actual fourth fit and its two primitives cannot have a later mismatch

Return to the original scale. Let \(p\) be the anchored quartic interpolating the actual normalized \(z\)-reads at \(v,w,x,t\), including the real \(e\)-read at \(t\). These four numerical knots are distinct and nonzero; \(t=y\) is harmless. The genuine fourth \(h=p(C)g-z-\alpha d\), with the true head coefficient \(\alpha\), has zero entire strict-before-\(y\) cut. For \(\mathcal L=CN-NC-N^2\), its true sixth \(\mathcal Lh\) reads \(-N_{yy}^2p(y)\) at the actual sixth-clean \(y\). The actual sixth silence and nonzero diagonal give \(p(y)=0\), so \(h=0\) through \(y\). The two true primitive models \(Jp,J(Xp)\) are exact at this sixth-clean row (grades five and six), and their reads are zero by the whole input match. Thus the real anchored polynomial, nonzero at \(v,w,x\), is
\[
            p=\gamma X(X-y)(X^2-yX+y^2/5),\qquad \gamma\ne0 .
\]
Indeed after scaling by \(y\), the two vanishing primitives say its residual quadratic is orthogonal to \(1,X\) for the positive weight \(X(1-X)\). This also rules out degree below two by the square test.

The **actual \(F_6\) is detected through physical6**: the three distinct, genuinely nonzero \(z\)-reads at \(v,w,x\) detect its passive quadratic and the literal two axes detect the rest. Hence \(\mathcal Lh=0\) globally. The true \(Nh\in E_5\) and \(N(Ch)\in E_6\) have passive equations \(gJp-\ell(C)z\) and \(gJ(Xp)-M(C)z\) for an affine \(\ell\) and quadratic-or-less \(M\). This is the actual low-grade band, not a fit past the first four passives. With \(H=X^2(X-y)^2\),
\[
 Jp=\gamma H U,\qquad J(Xp)=\gamma H V,\qquad
 U=(2X-y)/10,\quad V=X(5X-2y)/30 .
\]
The actual zero advances at \(v,w,x\) imply that the cubic-or-less \(B=\ell V-MU\) vanishes at these three knots. It is not identically zero: coprimality of \(U,V\) would give \(\ell=kU,M=kV\) for a constant \(k\); the actual old reads \(z_b=p(b)\ne0\) would then give
\[
              k(X^2-yX+y^2/5)=X(X-y)
\]
at three distinct knots. This is impossible by degree two and the nonzero constant term at \(k=1\). Therefore the exact three roots of \(B\) are \(v,w,x\).

At a first later physical mismatch \(h_i\ne0\), causality and \(\mathcal Lh=0\) pay its real \(N_{ii}=0\). Both actual \(Nh,N(Ch)\) vanish there. If \(g_i\ne0\), their two equations require \(H(c_i)B(c_i)=0\); if \(g_i=0\), then \(z_i=-h_i\ne0\) forces \(\ell(c_i)=M(c_i)=0\), so it also requires \(B(c_i)=0\). This independently includes every carried zero-seed repeat. Thus \(c_i\) is one of \(0,y,v,w,x\). At \(v,w,x\) at least one of \(\ell,M\) is nonzero by the actual earlier fit and coprimality of \(U,V\), so \(z_i=g_i p(c_i)\). At \(0,y\) they cannot vanish together because \(B(0)B(y)\ne0\); both primitive values and \(p\) are zero, so again \(z_i=g_ip(c_i)\). This contradicts the mismatch. Both genuine \(Nh\) and \(N(Ch)\) are therefore zero globally. On any other nonterminal actual live row the two true primitive models must both vanish, but their common roots are only \(0,y\). Its real moving clock is nonzero and different from \(y\), contradiction to the supposed sixth-clean read. Thus \(z_y\ne0\). The actual dead seventh \(H=F_6+CF_6=K+z\mathcal P_3\) is then detected through7 by the two axes and these four genuine nonzero passive knots.

## A true quadratic first-mismatch selector after the nonalias slot-five ingress

**Necessary conditions, not a closure.** Keep the real ordinary-order-fourteen width-twenty unpinned one-exterior forward carrier of the weighted-seven note (one true cubic block, rank-four fifth, two invariant axes with the fifth-only \(e\) at physical five, \(t\ne x\)). The actual \(F_6\) is detected through physical six. Its dead seventh enlargement is detected through7 by the separately proved no-sixth-clean seventh-row theorem. There is a real later scalar-fit mismatch, and its first actual clock is a root of a **nonzero polynomial of degree at most two**, including same-clock and zero-seed roles. At a first weighted row at physical eight this gives the two actual necessary cases at the end. There is no opposite support premise or new arithmetic scan.

### Pay the actual two primitive fits

Use carried \(N,C,g\), with the two real axes at physical 2 and 5, and \(z=u(u-v)Ne_u\). The true off-axis bands are \(z\mathcal P_1,z\mathcal P_2\) at fifth and sixth. The actual prior \(v,w\) values are \(z_v=-v^3/6,\ z_w=w^3(2v-w)/[6(v-2w)]\ne0\), in normalized nonzero seeds. In fact \(z_x\ne0\) is automatic: otherwise this actual off-axis row is entirely sixth-clean. Its true \(Nd,Ne\) kill the two axis taps and its true \(Nz,N(Cz)\) then kill the two old passive taps at \(v,w\). The first two exact positive scalar moments would force both real diagonals \(x/2,x/3\). Therefore through physical six all three passive \(z\)-reads are nonzero at distinct labels and the two axes are present, proving actual sixth injection on that cut.

Let \(p\) be the anchored quartic fitting \(z\) at the three actual normalized \(v,w,x\) reads and at the real normalized \(e\)-read at \(t\). These are four distinct nonzero knots. With the actual head mark let \(h=p(C)g-z-\alpha d\). It is genuine \(E_4\) and clears the whole physical first six. Its true commutator \(\mathcal L h=(CN-NC-N^2)h\in F_6\) clears the same cut and hence vanishes globally. On passives, the genuine \(Nh\in E_5\) and \(N(Ch)\in E_6\) read \(g f-\ell(C)z,\ g g_2-M(C)z\), where \(f=Jp,\ g_2=J(Xp)=Xf-Jf\), \(\ell\) is affine, and \(M\) quadratic or less. On the three original old passives they give \(f(b)=\ell(b)p(b),\ g_2(b)=M(b)p(b)\); there \(p(b)\ne0\). At a first later mismatch \(h_i\ne0\), the real commutator diagonal \(-N_{ii}^2\) forces its actual diagonal zero. The two genuinely supported advances at this row thus read zero. At its clock \(c\),
\[
                 g_i f(c)=\ell(c) z_i,\qquad g_i g_2(c)=M(c)z_i .
\]

### The stripped first-mismatch polynomial is nonzero

Let \(B=\ell g_2-Mf\), of degree at most \(\deg p+3\), divisible by \(X^2\prod_{b=v,w,x}(X-b)\). We first show \(B\not\equiv0\). If it were zero and \(\ell=0\), then \(M=0\) too (since \(f\ne0\)); \(Jf\) would have three old double roots plus the triple origin, over its degree bound six. Otherwise let \(G=\gcd(f,Jf)=\gcd(f,g_2)\). The reduced factor \(f/G\) divides \(\ell\), hence has degree at most one.

If \(f/G\) is linear, it does not vanish at zero. At a common root where \(f\) has multiplicity \(m\), \(Jf\) has exactly multiplicity \(m+1\). Since \(Jf/G\) is quadratic, \(G\) has at most two distinct roots, including zero. Write \(f=G H_1\) with \(H_1\) affine; coprimality after division by \(G\) gives \(\ell=k H_1,\ M=k g_2/G\) for the same nonzero constant. Thus \(G=kp\) at all three old knots (at least one of the two reduced factors detects each); none is a \(G\)-root. But \(p/G=H_1'+H_1 G'/G\). After multiplying by the simple-root hull of \(G\), constancy at the three old knots makes a degree-at-most-two polynomial identically zero. The original rational expression has a genuine pole at zero, since \(H_1(0)\ne0\). This is impossible.

If \(f/G\) is constant, \(Jf/f\) is affine with zero constant term by the literal origin. Hence \(p=\gamma X^m,\ 1\le m\le4\). Its two actual old fourth reads, writing \(w/v=r\), now give \(r^{m-3}(1-2r)+(2-r)=0\); the only real possibilities at \(r\ne0,1\) are \(m=2,4\) and \(r=-1\). The two old primitive fits force \(\ell=X/(m+1), M=X^2/(m+2)\). A first mismatch at a nonzero clock is then impossible by the first true primitive equation; in particular the fourth actual passive \(y\ne0\) still matches \(p\). Its full-cut sixth refund on \(K_R=X P_R\), \(R=\{v,-v,x,y\}\), matches the two true fifth axes and has passive reads \(J K_R\). Its quadratic \(z\)-multiplier forces
\[
 0=\sum_{b\in R}\frac{J K_R(b)}{b^mP_R'(b)}
    =\begin{cases}-(x+y)/30,&m=2,\\-(x+y)/(6xy),&m=4.\end{cases}
\]
For these identities put \(s=x+y,\ q=xy\). The coefficients in \(J K_R/X^2\) are \(1/6,-s/5,(q-v^2)/4,v^2s/3,-v^2q/2\) in decreasing degree. For \(m=2\) take its cubic coefficient modulo \(P_R\); for \(m=4\) the polynomial part after division by \(X^2\) has zero cofactor sum and the \(1/X,1/X^2\) sums are \(-1/P_R(0),P_R'(0)/P_R(0)^2\). Thus \(y=-x\), giving two still distinct negative moving labels. This is impossible: \(P_\sigma=\sigma X D+(1-\sigma)L_7\), \(D=L_7'/56\), is orthogonal to \(\mathcal P_5\) for weight \(1-X\) on \([0,1]\), using one integration by parts for \(XD\). Hence at least six of its seven roots are in \((0,1)\), by the sign-change test. The monomial case too is impossible.

Consequently
\[
        B_2=\frac{\ell J(Xp)-M Jp}{X^2\prod_{b=v,w,x}(X-b)}
\]
is a nonzero polynomial of degree at most \(\deg p-2\le2\), and **every first actual mismatch clock is a zero of \(B_2\)**. For a new nonzero clock the actual two primitive equations force \(B=0\): if \(g_i=0\), mismatch means \(z_i\ne0\), so both multipliers are zero there. At an old clock \(b\in\{v,w,x\}\), a mismatch forces \(\ell(b)=M(b)=0\) by the earlier genuine fit, hence \(f(b)=g_2(b)=0\) too; the numerator has a double root. At numerical zero a mismatch forces \(z_i\ne0,\ \ell(0)=M(0)=0\), so the numerator has at least a triple origin. These are actual clock multiplicities, not omitted exceptional roles. A mismatch eventually occurs since at some nonterminal live clock \(p\ne0\) among the seven distinct moving live clocks, but the true \(z\)-read is zero. In particular \(\deg p\ge3\).

### If the first live is actual eight

Use \(a=c_8\ne0\), retaining \(y=c_7\). If \(h_7=0\), both primitive values \(f(a),Jf(a)\) are zero. Indeed if \(p(a)=0\), the whole cut through \(a\) matches; if \(p(a)\ne0\), the first mismatch forces zero diagonal and both advances are still zero. In the first case \(p(a)=0,\ Jp(a)=J(Xp)(a)=0\) is the fixed anchored quartic \(p=\gamma X(X-a)(X^2-aX+a^2/5)\). Its two primitives share \(X^2(X-a)^2\); the nonzero \(B\) just proved then leaves only \(v,w,x\) after stripping this factor. There is no first mismatch at those old roots (the third-root factor is simple), or at \(0,a\) (the quotient \(B/[X^2(X-a)^2]\) is nonzero there and the actual multiplier pair does not vanish together). This contradicts eventual mismatch. Thus **\(p(a)\ne0\), actual \(N_{88}=0\), and \(f(a)=Jf(a)=0\)**. There is at most one nonzero common \(f,Jf\) root since \(Jf\) has at least a triple origin and degree at most six.

If \(h_7\ne0\), there is a genuine first mismatch at \(y\), its diagonal is zero, and \(B_2(y)=0\). Its sole possible prior donation to physical eight is the real physical \(8\leftarrow7\) entry. Write \(\delta=N_{88}\) and \(\eta=N_{8,7}h_7\), with the actual live seed normalized to one. The two true scalar primitive reads at live eight are \(f(a)=\eta+\delta p(a)\), \(g_2(a)=y\eta+a\delta p(a)\). Since \(Nh\) clears through seven, the real commutator gives \(Jf(a)=\delta f(a)\). Eliminating \(\eta,\delta\) without dividing gives the new necessary value
\[
     (a-y)f(a)^2-\bigl[f(a)+(a-y)p(a)\bigr]Jf(a)=0 .
\]
This includes a genuine repeat \(a=y\). Its highest degree terms cancel identically, leaving degree at most \(2\deg p+2\). If \(m=\operatorname{ord}_0 p\ge1\) and \(c\) is its first nonzero coefficient, its exact lowest term is \(-yc^2X^{2m+2}/[(m+1)^2(m+2)]\). Removing that power of \(X\), nonzero at the actual \(a\), leaves a **nonzero polynomial of degree at most six**. No remaining actual first-eight case is claimed impossible.


## The first nonalias slot-five mismatch cannot be live

**Result.** In the previously earned nonalias slot-five carrier of the real ordinary width-twenty unpinned one-exterior DIRK14 chart, the genuine anchored quartic fit cannot first fail at a live row. All actual later interposed mismatches are allowed. There is **no assumption on the reflected fourth rank or cubic support**; this proof uses only carried true words, without any carried rooted product, and adds no arithmetic. A dead first mismatch remains open.

Use the clean-seven and quadratic first-mismatch results above. Their causal clock-commuting carriage preserves the actual chronology and the live reads (the axis concentration uses only dead rows). Write \(N,C,g\) for the carried primitive, clock, and seed; \(J\) for integration from zero; and \(\mathcal L=CN-NC-N^2\). The two true axes are confined to physical 2 and 5. Set
\[
 h=p(C)g-z-\alpha d,\quad f=Jp,\quad g_2=J(Xp)=Xf-Jf,\quad r=Nh,\quad B_2=\frac{\ell g_2-Mf}{X^2\prod_{s\in\{v,w,x\}}(X-s)} .
\]
Here \(\deg p\le4,\ p(0)=0\); \(\ell,M\) are the genuine affine and quadratic-or-less primitive multipliers. On passives \(Nh=g f-\ell z,\ N(Ch)=g g_2-Mz\), where products here are just evaluation of the displayed scalar models. The earlier proof gives \(\mathcal Lh=0\) and \(B_2\ne0\) of degree at most two. The actual first seven are dead and detect the actual dead seventh \(H=K+z\mathcal P_3\). The scalar live trace of the true seventh is the line \(L_7(C)\) times the actual nonzero live seeds.

### The first different-clock mismatch forces a prior off-clock advance

Suppose the first \(h\)-mismatch is live \(a\), also writing \(a\) for its proper clock. It cannot be literal terminal since \(p\) cannot vanish at all seven previous proper live labels. At \(a\), \(h_a\ne0\), \(p(a)\ne0\), \(\mathcal Lh=0\) forces the actual diagonal \(N_{aa}=0\), and both true primitive reads are zero, giving \(f(a)=Jf(a)=0\). Put \(q=(C-a)h\). Both \(q\) and \(r\) are \(E_5\) words/profile combinations and clear the actual cut through \(a\); hence \(\mathcal Lq,\mathcal Lr\) are genuine pure sevenths clearing that cut. Since \(L_7(a)\ne0\), both lie in \(H\), and the actual first-seven injection makes both identically zero.

Take \(j\) to be the first later nonzero \(h\)-read at a clock \(c_j\ne a\); such a live or dead row exists, since \(p\) is nonzero on more than one proper live label. The actual \(q\) is zero strictly before \(j\) and nonzero at \(j\). Thus \(\mathcal Lq=0\) forces \(N_{jj}=0\), whence \(Nq=0\) through \(j\). On the whole actual cut through \(j\),
\[
                    N(Ch)=a r,\qquad Nr=(C-a)r .
\]
If all nonzero strict \(r\)-reads before \(j\) had clock \(a\), then \(Nr\) is zero strictly before \(j\). With \(N_{jj}=0\), also \((N^2r)_j=0\) and \((NCr)_j=a(Nr)_j\). Thus \(0=(\mathcal Lr)_j=(c_j-a)^2r_j\), giving \(r_j=N(Ch)_j=0\).

These two actual zero primitives at a mismatch obey the already paid selector argument, regardless of whether the row is the first global mismatch. Indeed the four genuine old marks \(R=\{v,w,x,y\}\) matched since they precede \(a\), with all \(p|_R\ne0\); hence \(B_2(y)=0\). Also \(B_2(a)=0\) by the original first-mismatch selector. If \(a=y\), the old fit gives both multipliers zero there since \(f(a)=g_2(a)=0\), so the numerator has a double root at \(y\). Consequently \(B_2\) is a nonzero multiple of \((X-y)(X-a)\). At a new nonzero \(c_j\) outside \(R\), the two zero reads force the numerator to vanish (if the seed is zero, both multipliers vanish since \(z_j=-h_j\ne0\)). At zero the mismatch forces both multipliers zero and gives an extra origin factor, contrary to \(B_2(0)\ne0\). At an old label \(c_j\in R\) the genuine old fit and nonzero mismatch make both multipliers zero; then \(f(c_j)=Jf(c_j)=0\). This is impossible for \(c_j\ne a\) because the degree-at-most-six \(Jf\) already has a triple origin and a double root at \(a\). These contradictions show there is a strict nonzero \(r_k\) with \(c_k\ne a\) before \(j\). At that actual row \(h_k=0\) by the choice of \(j\).

### A single linear remainder cannot carry both actual reads

Define \(P_R=\prod_{s\in R}(X-s)\) and
\[
             D=f-\ell p,\qquad S=J((X-a)p),\qquad T=S-(M-a\ell)p .
\]
On every actual passive row the true \(Nq\)-read is \(g S-(M-a\ell)z\). Both \(D,T\) vanish at \(0,R\) by their anchored primitives and the four genuine old fits. The polynomial \(T/(XP_R)\) has degree at most one and is nonzero. Otherwise \(S/p=M-a\ell\) would be a nonzero polynomial of degree at most two with a simple origin and a double root at \(a\): use \(a\ne0\), \(p(a)\ne0\), \(f(a)=Jf(a)=0\) and \(S'=(X-a)p\).

At the matched \(k\) above, \(z_k=g_k p(c_k)\), so \(r_k=g_k D(c_k)\ne0\). This shows \(g_k\ne0\), \(c_k\notin\{0\}\cup R\); then \(Nq_k=0\) forces \(T(c_k)=0\). On the other hand at the **first actual nonzero** \(r_i\) before \(j\), \(\mathcal Lr_i=-N_{ii}^2r_i=0\) and \(Nr=(C-a)r\) force \(c_i=a\). This row need not be matched. Its true \(r_i=-\ell(a)z_i\ne0\) since \(f(a)=0\), so \(z_i\ne0\) and \(\ell(a)\ne0\). In particular \(a\notin R\), by the actual earlier fits and \(p(a)\ne0\). Its zero \(Nq_i\)-read and \(S(a)=0\) give \((M-a\ell)(a)=0\), hence \(T(a)=0\). Thus the nonzero affine-or-constant quotient has two distinct roots \(a,c_k\), contradiction.

This subsumes the matched-interposer relay exclusion and the later rank-three-only refinement, without needing either original rooted rank bands or an exterior census. The clean-seven and quadratic selector remain independent prerequisites and retain their broader scopes.


## The actual eighth row is the first nonalias mismatch when all first seven match

**Result.** Use the carried nonalias slot-five fit of the real ordinary width-twenty unpinned, one-exterior DIRK14 chart. Suppose the **entire actual first seven match** that fit. The first mismatch is exactly **physical eight**, which is dead and at a **new proper clock** \(a\in U\setminus R\) with nonzero carried \(z_a\). Here \(R=\{v,w,x,y\}\) are the four real old passive clocks and \(U\) is the seven moving proper live label set. The actual clock, seed, and \(z\)-read obey the seventh equations below. This needs no opposite fourth rank or new arithmetic. It leaves the physical-seven first mismatch and the indicated new proper dead case open. In particular it does not assert that physical eight is dead when the first mismatch was already physical seven.

Use the true carried data in [the tracked first-live word argument](DIRK14-ONE-EXTERIOR.md#the-first-nonalias-slot-five-mismatch-cannot-be-live), commit `97317219e`. Thus \(h=p(C)g-z-\alpha d\), \(r=Nh\), \(f=Jp\), \(g_2=J(Xp)=Xf-Jf\), and \(\mathcal L=CN-NC-N^2\); \(\ell,M\) are the affine and quadratic-or-less multipliers of the actual primitive fits. Those fits give \(f=\ell p,\ g_2=Mp\) on all of \(R\), since all four genuine old passives now match with \(p|_R\ne0\). The first mismatch has actual diagonal zero by \(\mathcal Lh=0\); hence \(r=N(Ch)=0\) through that row. The genuine dead seventh \(H=K+z\mathcal P_3\) injects on the actual first seven.

### If the first seven match, physical eight is the mismatch

Write \(P_R=\prod_{s\in R}(X-s)\) and \(D=f-\ell p\). The true four fits and anchor give \(D=\kappa X P_R\). Here \(\kappa\ne0\): if \(D=0\), comparing origin orders forces \(\ell(0)=0\), then \(Jp=\ell p\) forces \(p=cX^m\) and \(\ell=X/(m+1)\). The four \(M\)-fits now give \(M=X^2/(m+2)\), contradicting \(B_2\ne0\). In particular \(\ell(0)\ne0\), since otherwise \(D\) would have a double origin.

Suppose physical eight also matches. Then \(h_8=r_8=0\), so \(z_8=g_8p(c_8)\) and \(g_8D(c_8)=0\). If \(g_8=0\), its entire \(E_6\) read is zero: at this passive row both the scalar seed and \(z_8\) are zero, and the true \(K\)-axes are confined to 2 and 5. Otherwise \(c_8\in\{0\}\cup R\), and its entire \(E_6\) state equals that of the actual earlier passive at the same clock, multiplied by the ratio \(\rho\) of their nonzero seeds. Indeed every such state is a scalar model times \(g\) plus an actual sixth in \(K+z\mathcal P_2\), and the two matched reads have the same \(z/g=p(c_8)\). The literal zero is included, with its actual nonzero seed.

In this second case subtract \(\rho\) times the earlier passive row from row eight, by the corresponding elementary similarity of \(N\) and the accompanying change of seed. It is invertible and causal, commutes with \(C\), and fixes the two axis columns since the donor and receiver are passive. It transports all actual word spaces and scalar-model quotients and keeps all twenty coordinates; no row or tap is deleted. In the first case no subtraction is needed. The resulting row eight has zero seed and zero \(E_6\) read. On the first seven physical rows the actual \(E_5\) restriction has rank seven: the powers through degree four have independent reads on the five passive labels \(\{0,v,w,x,y\}\) by Vandermonde with their actual nonzero seeds; the genuine fifth coordinate axes fill the two remaining rows. The subtraction did not change this strict prefix. Since \(NE_5\subset E_6\), the new row eight kills all earlier seven inputs, with every current \(E_5\) read zero. All its strict taps are zero. A zero seed and no strict taps give an identically zero word read, contrary to full width-twenty \(E_{11}\). Thus the first mismatch is **physical eight**. The prior tracked live exclusion makes it dead in this branch only.

### An escaping mismatch must leak at grade seven

Use \(a\) also for the first mismatch's clock and put \(q=(C-a)h\). Both \(\mathcal Lq,\mathcal Lr\) are true seventh pures, zero through the first mismatch. Suppose both had zero live trace, and thus were zero by the actual injection of \(H\). Take the first later mismatch \(j\) at clock \(c_j\ne a\); it exists because \(p\) is nonzero on more than one proper live label. Now \(q=0\) strictly before \(j\) and \(q_j\ne0\), so \(\mathcal Lq=0\) forces \(N_{jj}=0\) and \(Nq=0\) through \(j\). Hence \(N(Ch)=a r,\ Nr=(C-a)r\) on this cut.

There must be a strict nonzero \(r_k\) with \(c_k\ne a\) before \(j\). Otherwise the zero strict cut of \(Nr\) and the genuine \(N_{jj}=0\) give \(0=(\mathcal Lr)_j=(c_j-a)^2r_j\), so both primitives vanish at that mismatch. The old selector \(B_2\) satisfies \(B_2\propto(X-y)(X-a)\): the four genuine old fits give \(B_2(y)=0\), and the first mismatch gives \(B_2(a)=0\). At \(a=y\) both genuine multipliers and primitive values vanish at the first mismatch by its earlier fit, so the numerator really has the extra double root there. For any mismatch with both primitive reads zero the same selector argument applies (a zero seed forces both multipliers zero, and an old or zero clock pays the extra numerator factor). Thus \(c_j\ne a\) with both primitives zero must be \(y\). But the earlier \(y\)-fit and nonzero mismatch at \(j\) then force both multipliers *and* primitives zero at \(y\), giving \(B_2\) a double root there, impossible when \(y\ne a\). The strict \(k\) therefore exists, and it is matched by the choice of \(j\).

At the first actual nonzero \(r_i\) before \(j\), the diagonal equation \(\mathcal Lr_i=-N_{ii}^2r_i=0\) and \(Nr=(C-a)r\) give \(c_i=a\). If \(a=0\) or \(a\in R\), the first mismatch and the anchor or the actual earlier fit give \(f(a)=\ell(a)=0\), contrary to that nonzero read. Otherwise set
\[
 S=J((X-a)p),\quad T=S-(M-a\ell)p,\qquad D=f-\ell p .
\]
The literal \(Nq\)-read is \(g S-(M-a\ell)z\). The two actual pairs \((g_a,z_a)\) and \((g_i,z_i)\) at this same clock are independent: the first pair is nonzero since \(h_a\ne0\), and the linear functional \(f(a)g-\ell(a)z\) is zero on the first but nonzero on the second. The \(Nq\)-functional is zero on both, so \(S(a)=(M-a\ell)(a)=0\), and \(T(a)=0\). At the matched off-clock \(k\), \(r_k=g_k D(c_k)\ne0\) gives \(c_k\notin\{0\}\cup R\), and \(Nq_k=g_k T(c_k)=0\) gives a second distinct root. But \(XP_R\) divides \(T\), and \(T/(XP_R)\) is affine-or-constant and nonzero: if \(T=0\), then \(S/p=M-a\ell\) has a simple origin and a double root at \(a\ne0\). The double root follows from \(S(a)=0,\ S'=(X-a)p\), *even if \(p(a)=0\)*. Contradiction. Thus at least one true commutator has nonzero seventh live trace.

### Use the genuine terminal-axis seventh on that row

Numerical zero cannot be the first mismatch: \(h=-z\ne0\) and the true zero \(r\)-read there would force \(\ell(0)=0\), which was excluded above.

Let \(\Phi=\sigma X D_6\), \(D_6=L_7'/56\), the tracked scalar model of the true forward terminal axis. The carried \(W=\Phi(C)g-e_{20}\) is a genuine pure seventh. The carry is clock-commuting and fixes the terminal axis, and the proper moving roots satisfy \(\Phi=(\sigma-1)L_7\ne0\) there. Thus \(W\) supplies the actual only extra seventh modulo \(H\). At any nonaxis nonterminal row of a proper clock \(x\), a true seventh pure has read \(L(x)z_i+\eta\Phi(x)g_i\) with \(\deg L\le3\), where \(\eta=0\) exactly when its live trace is zero. (At axis rows the additional \(K\)-components are not discarded.) If the first proper dead mismatch has \(z_a=0\), then \(h_a\ne0\) gives \(g_a\ne0\), and the zero \(\mathcal Lq,\mathcal Lr\) reads there force both \(\eta=0\), impossible. If it shares a clock with any earlier genuinely seeded off-axis passive, that earlier row matched \(z_i=g_i p(a)\). The two actual pairs \((g_i,z_i),(g_a,z_a)\) are independent because their determinant is \(-g_i h_a\ne0\). Zero commutator reads at both give both leakage coefficients zero, again impossible. This pays the fresh-role removal even if the current row has seed zero. The tracked live exclusion handles any live mismatch and the terminal; no artificial terminal role is added.

For the remaining actual fresh proper dead row choose a nonzero-leaking commutator and divide by its nonzero coefficient on \(W\). Its zero reads on the four genuine old passives prescribe the unique cubic
\[
 Q_3(s)=-\Phi(s)/p(s)\quad (s\in R).
\]
Its zero read at the mismatch, together with the two true zero primitive reads, gives
\[
    Q_3(a)z_a+\Phi(a)g_a=0,\qquad
    \ell(a)z_a=f(a)g_a,\qquad M(a)z_a=g_2(a)g_a .
\]
In a seed-zero role this forces \(Q_3(a)=\ell(a)=M(a)=0\). In a seeded role \(Q_3(a)\ne0\), and eliminating the nonzero actual ratio gives
\[
 \ell(a)\Phi(a)+f(a)Q_3(a)=0,\qquad
 M(a)\Phi(a)+g_2(a)Q_3(a)=0 .
\]
These are actual seventh necessities on at most the three proper labels outside \(R\), not an exclusion by a new norm.

In the seeded case \(\ell(a),f(a)\ne0\) by \(D(a)\ne0\), so the second comparison follows from the first and \(B_2(a)=0\). A convenient single polynomial for the remaining role is
\[
 G=\frac{\ell\Phi+Q_3 f}{P_R}.
\]
This is a polynomial of degree at most four by the four genuine fits, and can be reduced modulo the actual complementary moving cubic \(P_\sigma/P_R\). The first mismatch already puts \(a\) on the affine quotient \(B_2/(X-y)\); thus only a degree-at-most-two versus affine comparison remains in the seeded role once the old profile is known. If the fresh role is seedless, the tracked single-clock localization of \(d^{\odot2}\) and \(d\odot Z\) leaves \(a=t\): when \(t\ne u\) all dirty carried \(u\)-copies have zero \(z\), and no other clock can have a passive seed zero. This is the same forward-axis concentration as the existing proof, not a new product after similarity. No unit of the moving parameter algebra or further exclusion is asserted.


## No seedless forward row eight over the reverse degree-75 Xi base

**Scope and result.** Real ordinary order-fourteen, width-twenty DIRK in the unpinned one-exterior, twelve-dead chart. Use the earned forward nonalias slot-five fit, with the **entire first seven actually matched**, and the actual reverse one-block cubic with true fifth rank three. The first forward mismatch, physical eight, cannot have a **zero carried seed**. Its nonzero actual carried fourth read is assumed only as earned by the existing row-eight theorem. Seeded row eight, the physical-seven first mismatch, and other reverse ranks are not excluded here. No new numerical tableau or unrestricted stage count is claimed.

The existing conditional reverse typed test puts the genuine reverse ordered third-passive role on \(\Xi^-=0\). Use its normalized degree-75 polynomial \(n_-\) and exact finite-free base over \(\mathbb Z_{(1013)}\), with its unit leading coefficient, endpoint clock values, and moving discriminant. The genuine moving clock algebra is the monic degree-seven algebra for the proper reflected labels \(Y\); the actual forward clock of interest is \(a=1-Y\), not a fixed specialization. The latest extra reverse physical-fourteen probe is not needed in this proof.

### The actual corner and the scalar contact parametrization

The tracked [forward row-eight theorem](DIRK14-ONE-EXTERIOR.md#the-actual-eighth-row-is-the-first-nonalias-mismatch-when-all-first-seven-match) gives a proper dead mismatch at physical eight, actual diagonal zero, and nonzero fourth \(z_8\). It also earns a nonzero genuine seventh leaking commutator that clears the entire cut through eight. Thus \(F_7^+\) restricts to that cut with rank exactly six: the six dead seventh directions already inject on first seven, but the additional genuine seventh has the stated zero cut. There is an annihilator supported through physical eight with a nonzero read at eight. Carry it back to original coordinates by the transpose dual of the original-to-carried coordinate change; support and the nonzero corner are preserved by triangularity. Using \((F_7^+)^\perp=E_6^-\oplus\mathbb R e_1\), subtract its remote literal-axis part. The result \(\lambda\in E_6^-\) is an actual unnormalized left word ending at eight and has the same nonzero corner. The actual original right fourth \(h\) starts at eight. This pays a proper anchored \((4,6)\) contact with precisely three available advances, since \(4+6+3=13\).

Write \(p\) for the right model, \(J\) for integration from zero, and
\(m_i=\int_0^1 X^iH(1-X)\,dX\) for the left-model moments. The [finite contact bank](DIRK-MATCHED-FINITE-BANK.md#a-reusable-finite-bank) forces all four coefficients of the anchored quartic \(p\) nonzero. Its two-step descendant dimension is exactly five: the two independent opposite first advances annihilate it, the ambient weighted Gram against anchored sextics has zero kernel, and the primitive Vandermonde earns dimension at least five. The [contact recurrence](DIRK-MATCHED-FINITE-BANK.md#a-recurrence-whenever-the-two-step-span-has-dimension-five), at actual forward clock \(a\), therefore gives, after \(p_1=1\),
\[
(p_1,p_2,p_3,p_4)=
\left(1,-\frac{3(t+1)}{2a},\frac{(t+1)(t+2)}{2a^2},-\frac{(t+1)(t+2)(t+3)}{24a^3}\right).
\]
In particular \(a(t+1)(t+2)(t+3)\ne0\). With \(u=p_2,\ \rho=p_3/u^2\), scale \(m_4=-4/35\) using the nonzero top-shift Vandermonde kernel. The true scalar rows give
\[
(m_2,m_3,m_4,m_5,m_6,m_7)=
\left(-\frac{2(3\rho-1)(9\rho-4)}{315}u^2,-\frac{9\rho-4}{105}u,-\frac4{35},
\frac6{7u},-\frac{12}{7\rho u^2},\frac{18}{\rho(9\rho-1)u^3}\right).
\]
Indeed the shift-three primitive rows give \((p_i m_{i+3})_{i=1}^4=(-4/35,6/7,-12/7,1)\); shifts two and one then give \(m_3,m_2\). These are the single-contact formulas in [the quartic bank](DIRK14-TEN-CLOCK-BB.md#3-the-placements-and-the-two-pair-arithmetic), not any of that article's paired chronology. For \(m_0,m_1\), interpolate \(\prod_{j=1}^7(n+j)m_n\) on \(n=2,\ldots,7\): this moment numerator has degree at most five because \(H\) is an anchored sextic. The denominators in this computation are paid.

### The seedless corner dictates a quartic factor

Put \(\Lambda(X^i)=m_i\). The four actual old passive clocks \(R=\{v,w,x,y\}\) all match. The true affine primitive multiplier \(\ell\) gives
\[
                 Jp-\ell p=\kappa X P_R,\qquad \kappa\ne0.
\]
The nonzero multiple is the old fitted-word fact: otherwise \(Jp=\ell p\) would force the excised monomial, contradictory to the existing nonzero quadratic selector. In carried coordinates the two axes have zero \(\lambda\)-reads by the \(K\)-annihilator, and the zero seed at the mismatch contributes no scalar moment. The exterior scalar pool of \(\lambda\) is also zero: its scalar model is output-weighted, and its pure sixth part has zero exterior total by the exact reconstruction. Thus the actual scalar moments through seven are supported at \(R\). In particular \(\Lambda((X-a)P_R)=0\). The marked and unmarked single advances at the actual contact give \(\Lambda(Jp)=\Lambda((X-a)p)=0\). Substituting the displayed identity gives
\[
 aL_2+\ell(0)L_1=0,\qquad L_1=\Lambda((X-a)p/X),\quad L_2=\Lambda(Jp/X).
\]
The literal row-eight primitive read is zero by triangularity and the actual zero diagonal. Since the carried seed is zero and \(z_8\ne0\), it gives the true \(\ell(a)=0\).

Set \(U=1400 a^3(t+1)(t+2)(t+3)L_1\) and \(V=1400 a^3(t+1)(t+2)(t+3)L_2\). These are the two explicit polynomials evaluated by the holder. Their \(t\)-degrees are seven and six; the exact resultant in \(t\) has degree 42 in \(a\), with an origin factor \(a^{19}\) and primitive residual degree 23. Its residual is a multiplication unit at \(a=1-Y\) on the complete degree-75 moving algebra by its checked residue. Hence \(L_1\ne0\): otherwise the actual relation would force \(L_2=0\) as well. Now \(\ell=(L_2/L_1)(X-a)\), so the predicted quartic
\[
             Q(X)=a^3[\,U\,Jp/X-V(X-a)p/X\,]
\]
is a genuine nonzero scalar multiple of \(P_R\). It must divide the actual monic complementary sextic \(C(X)=\widehat P_\sigma(X)/(X-a)\), with \(\widehat P_\sigma\) the monic forward moving polynomial. No ordering of the four old clocks is guessed.

### The degree-27 exact lift

The holder uses three pseudo-division steps of the monic sextic by the degree-four \(Q\). Write \(q_i=[X^i]Q,\ C_i=[X^i]C\), putting \(q_i=0\) for negative \(i\). The four resulting coefficients are
\[
 R_i=C_iq_4^3-q_4^2q_{i-2}-q_4(C_5q_4-q_3)q_{i-1}
 -(C_4q_4^2-q_4q_2-C_5q_4q_3+q_3^2)q_i,\quad 0\le i\le3 .
\]
Actual divisibility forces every \(R_i=0\). These coefficients have the **exact universal factor** \((t+1)^2(t+2)\): \(q_2,q_3,q_4\) are divisible by \(t+1\), and \(q_3,q_4\) by \(t+2\), as seen directly from the paid contact coefficients. These are actual nonzero factors, so their removal is valid on an actual tableau. The degrees \(\deg_t q_i\le i+6\) and \([t^{10}]q_4=-1/24\) give \(\deg_t R_0=30\) with leader \(C_0(-1/24)^3\), a unit because the actual monic moving polynomial and \(a\) have nonzero origin evaluation there. Hence \(R_0/[(t+1)^2(t+2)]\), made monic, gives an actual finite-free degree-27 algebra over the degree-\(75\cdot7=525\) base and moving-clock algebra. This degree is earned before reduction, not inferred from residual factor degrees.

At \(1013\) the degree-75 parameter norm has residue factor degrees \([5,8,8,18,36]\). Using all linear and quadratic moving factors, the remaining factor of degree 3 or 4, when nonconstant, is irreducible because no smaller factors remain. The holder checks the entire monic product in each field; the twenty-four fibres have total dimension 525. It verifies the exact origin-residual resultant unit and that the four divided remainders have gcd one on **each** moving fibre. Thus their ideal is the unit ideal in the residue of the finite-free rank-\(525\cdot27=14175\) algebra. It is already the unit ideal before reduction: its quotient is a finite module over \(\mathbb Z_{(1013)}\) and has zero reduction, so Nakayama applies. An actual parameter/clock/profile would give an evaluation of this quotient into a characteristic-zero field, impossible. There is no selection of an actual tableau's rationals modulo \(1013\), assumed match of characteristic-zero factors, discovered-factor saturation, or ordered old-clock sweep.

The replay is [row-eight checker](dirk14-reverse-xi-seedless-forward-row8-replay.py). Run it from the repository root with sole argument `ai-generated/research/dirk14-unpinned-phi-residual-fourth-passive-replay.py` (`85cdf916e0d130e1350ba80f910f553c10897539e80997f29acae269d04f45cd`). It executes the exact supplier in a non-main namespace, accepts the original supplier and its exact additive successor (SHA-256 `cdace60d453c92584ea5aaafe078d95cf3af32377f42ab364bdb1e8570ddaa71`), preserves historical stdout, and checks the actual denominator, paid factor, monic lift dimensions and residual gcds.

From the repository root, run `python -B ai-generated/research/dirk14-reverse-xi-seedless-forward-row8-replay.py ai-generated/research/dirk14-unpinned-phi-residual-fourth-passive-replay.py`. The independent exact replay checked all 24 moving-clock factors, with residual gcd 1 after the paid factor removal in every case (combined quotient rank 14,175).


## The reverse Xi exceptional case forces the forward first mismatch at seven

**Result.** In the real ordinary order-fourteen width-twenty unpinned one-exterior, twelve-dead DIRK chart, keep the actual forward nonalias slot-five carrier and assume the true reflected cubic has one clock block and its true fifth has rank three. The first mismatch of the actual forward anchored fit is at **physical seven**. In particular the fit cannot match the entire first seven. This does **not** exclude the physical-seven mismatch, any other reverse fifth rank, or width twenty.

Use the tracked [physical-eight and seventh leakage condition](DIRK14-ONE-EXTERIOR.md#the-actual-eighth-row-is-the-first-nonalias-mismatch-when-all-first-seven-match) and the [seedless eighth exclusion](DIRK14-ONE-EXTERIOR.md#no-seedless-forward-row-eight-over-the-reverse-degree-75-xi-base). If the first seven matched, the first mismatch would be the actual proper dead eighth \(a\notin R=\{v,w,x,y\}\), with nonzero fourth read and actual diagonal zero. The seedless proof excludes zero carried seed in exactly this reverse case. Here only the alternative with a nonzero carried seed remains.

### Two scalar necessities on the actual leading pair

The proper \((4,6)\) contact and the scalar moments of the seedless proof were earned before using zero seed at eight. The actual left profile ends at eight, annihilates the two fifth axes there, and has zero exterior scalar total. Thus its paid scalar moments \(\Lambda\) are supported on \(R\cup\{a\}\), allowing a nonzero mass at \(a\) in this seeded case. Keep the contact model
\[
 p(X)=X-\frac{3(t+1)}{2a}X^2+\frac{(t+1)(t+2)}{2a^2}X^3
          -\frac{(t+1)(t+2)(t+3)}{24a^3}X^4,\qquad f=Jp .
\]
The leading normalization \(p_1=1\) is paid by the contact. The right affine multiplier is \(\ell=A+BX\), so \(f=\ell p\) at the four matched passives, and \(f-\ell p=\kappa X P_R\), with \(P_R=\prod_{r\in R}(X-r)\). Put \(L_1=\Lambda((X-a)p/X),\ L_2=\Lambda(f/X)\). Since \((X-a)P_R\) vanishes on the entire scalar support, and the actual contact pays \(\Lambda(f)=0\) and \(\Lambda((X-a)p)=0\), the same necessary relation holds:
\[
                         A L_1+a L_2=0 .
\]
It does not require the scalar mass at \(a\) to vanish. Let \(U,V\) be \(L_1,L_2\) multiplied by the same previously proved denominator \(1400a^3(t+1)(t+2)(t+3)\). No inverse of \(U\) is used below.

Use just the **actual ordered first two passive labels** \(v,w\). The already earned real reads \(-v^3/6\) and \(w^3(2v-w)/(6(v-2w))\) give, in the common contact scale,
\[
 K_v=v^3(v-2w),\qquad K_w=w^3(2v-w),\qquad
 R_3(t)=K_vp(w)+K_wp(v)=0 .
\]
The two exact affine fits also give
\[
 w f(v)p(w)-v f(w)p(v)=(w-v)A p(v)p(w).
\]
Multiply by \(K_v\), substitute \(K_vp(w)=-K_wp(v)\), and cancel the actual nonzero \(p(v)\). Using \(AU+aV=0\) then gives the second polynomial
\[
 G(t)=a(w-v)K_wp(v)V+\bigl[wK_w f(v)+vK_v f(w)\bigr]U=0 .
\]
This tests the actual first two reads, not a free selection of four old labels or an inferred value at the fifth-only axis.

### The genuine monic cubic, with no degree assumption on the other test

Use the same monic degree-75 reverse \(\Xi^-\) base over \(\mathbb Z_{(1013)}\), and successively adjoin the actual proper clock \(a\), then \(v\) from the complementary degree-six polynomial, and then \(w\) from the complementary degree-five polynomial. These are exact synthetic divisions by the chosen earlier roots. All three clocks must be distinct by the first-mismatch result and the leading passive chronology. The total rank is \(75\cdot7\cdot6\cdot5=15750\).

The replay checks the **complete** moving polynomial split and the nonzero sum at every distinct pair in each residue field, so \(v+w\) is a unit in this exact ordered-clock algebra. The nonzero clock factors and differences are already units from the moving endpoint and distinct-root checks. Therefore the actual cubic leader is a unit:
\[
           [t^3]R_3=-\frac{v^3w^3(v^2-w^2)}{12a^3}.
\]
The replayer multiplies \(p\) and \(f\) by \(a^3\) in both equations, which only removes the \(a^3\) in that leader. The normalized monic cubic thus gives a finite-free algebra of rank 47250. The second polynomial is evaluated **modulo that cubic**; its own degree may drop, and no leading coefficient of it is assumed or divided by.

At 1013 the five base factors have degrees \([5,8,8,18,36]\). The verified moving splitting fields have degrees \([15,24,16,36,144]\) over the prime field. In each such field all 210 distinct ordered triples \((a;v,w)\) are checked; the monic cubic and the second residue have gcd one in every case. The exact order chosen in a splitter has no bearing on the test. The residue is therefore a unit after extension to each splitting field, hence on every original residue factor and on the finite-free characteristic-zero algebra by the multiplication determinant. The actual two simultaneous zero conditions are impossible. This completes the seeded alternative without removing any unearned \(t\)-factor.

The [shared replay](dirk14-reverse-xi-seedless-forward-row8-replay.py) is the same entry point used above. With its sole existing supplier argument, the default seedless invocation and its stdout are unchanged; appending `--seeded-row8` runs both and appends two lines for the genuinely monic cubic. Supplier and seedless source prefix remain pinned. Since the fit cannot fail before physical seven and matching there would force an impossible eighth, the result leaves exactly the actual physical-seven mismatch under the stated reverse hypothesis.


## The reverse rank-three Xi carrier needs exactly two exterior copies

**Claim.** Work in the real ordinary order-fourteen width-twenty DIRK chart with twelve dead rows and one numerical exterior label, and unpinned terminal weight. Assume an actual one-block cubic on each side, the forward fifth of rank four with maximal clock-invariant part \(K_+\) of rank two (cubic plus fifth-only axis), and the genuine reflected fifth of rank three. Then there are exactly **two physical dead rows at the exterior label**, one being the literal forward origin. In fact every proper label \(\lambda\) has exactly \(1+\dim K_{+,\lambda}+\dim K_{-,\lambda}\) physical dead copies, where \(K_-=\mathbb R d_-\) is the true reflected cubic line and subscripts denote actual clock blocks. This is a necessary census, not an exclusion for two copies. It does not use a forward first mismatch, an opposite high support, a new replay, or reflected rooted products.

#### The actual spaces and reused sixth-axis exclusion

Use \(Y=I-C\) on physical coordinates to index both sides. The forward partner \(D_+\) is the dead hyperplane of zero literal-origin read; the reflected partner \(D_-\) is the dead space of zero exterior total. Their original dead dot product is a perfect eleven-dimensional pairing and is perfect on each block. The actual reflected sixth and its first clock advance restrict equivariantly and injectively into \(D_-\); the corresponding forward columns lie in \(D_+\). The established unpinned leaking seam pays both true first sixth enlargements of rank six (DIRK14-ONE-EXTERIOR.md, “Leaking one-exterior DIRK14: an eleven-dimensional paid seam”). In particular there are at most eight paired numerical labels, with exterior block dimension one less than its physical dead-copy count. Carried equations below are used only to identify genuine columns and their ranks; all mixed pairings are in the original coordinates.

Let \(z_\pm\) be the fourth read in each orientation (an actual scaled advance of the corresponding cubic head). The forward bands are \(F_5^+=K_++z_+\mathcal P_1(Y)\) and \(F_6^+=K_++z_+\mathcal P_2(Y)\). Both forward axes have proper clocks: the cubic is at the first actual head, and the fifth-only axis has the established nonzero scalar mark \(g_e t(t-v)(t-w)\). The reverse head also uses a proper moving clock: the reflected literal origin has clock zero, the exterior unit is seed-zero throughout its clock block, and the true head is the first nonzero seeded nonzero clock. On the reverse side \(F_5^-=K_-+z_-\mathcal P_1(Y)\). Its four genuine initial distinct proper passive reads of \(z_-\) are nonzero, and \(F_6^-\) is detected through the actual first six. These are the tracked conditional \(\Xi\) fourth-read and through-six results in DIRK14-ONE-EXTERIOR.md. Both \(K_\pm\) split into actual local components because they are clock-invariant.

Recall the precise local consequence of the tracked \(\Xi\) rank-three proof under “Eight opposite cubic blocks also rule out the exceptional rank-three fifth”: an invariant two-dimensional \(K\subset F_6^-\) with \(K\cap F_5^-=K_-\) and \(F_6^-=K+z_-\mathcal P_2(Y)\) is impossible. Indeed, the existing independent through-six injectivity selects its second genuine sixth-only eigenaxis at one of the four actual passives, after removing its head read. Causal same-clock concentration there gives exactly the rank and chronological input of the paragraph “Fit all strict inputs before the genuine fifth.” The already verified actual \(\kappa_5\) raw/repeat and fifth-role units then contradict that local model. The eight-block hypothesis in that proof was used to *obtain* \(K\), not by this strict-prefix consumer. No reuse of an opposite projection assumption is needed here.

#### Seven paid mixed moments, in both possibilities

Write \(M=K_-+z_-\mathcal P_3(Y)\) and \(H=F_6^-+YF_6^-\). Then \(M\subset H\) has rank five: its fourth read has four nonzero values at distinct actual passives, and the true head cubic gives an independent axis even if one of their labels also equals the head clock. The same fact makes the full clock hull \(B_-\) of \(K_-,z_-\) have rank at least five. The full clock hull \(B_+\) of \(K_+,z_+\) has rank at least seven: it contains the genuine rank-six first sixth enlargement, and equality would make that enlargement invariant, forbidden by the genuine sixth-to-seventh band guard. These estimates persist in the actual paired space by the equivariant injection.

Define the block read \(P_\lambda=\langle z_{+,\lambda},z_{-,\lambda}\rangle\). Its moments \(\sum_\lambda\lambda^j P_\lambda=0\) for \(j=0,\ldots,5\) are true \(4+(4+j)\le13\) pairings. Also \(P\) cannot be identically zero: every local \(K_+\)-component annihilates \(z_-\) and \(K_-\) by the true fifth pairing, and \(K_-\), supported at one clock, annihilates \(z_+\) by its true cubic pairing. With \(P=0\) the entire \(B_+\) and \(B_-\) would be orthogonal, impossible for ranks summing to at least twelve in eleven dimensions. Localization here uses actual invariant axes, not a claim that arbitrary local fourths are fourths.

* If \(F_6^-\subset M\), then \(F_6^-=M\) by rank five. Now \(Y^3z_-\) is already a true sixth, so pairing \(z_+\) with \(Y^6z_-\) is paid at \(4+9=13\). Thus \(P\) has seven zero moments and is nonzero at every one of eight labels by Vandermonde. Set \(w=z_-\).
* Otherwise choose an actual \(\eta\in F_6^-\setminus M\). The rank-six \(H=M+\mathbb R\eta\) gives \(Y\eta=\beta\eta+\gamma d_-+Q(Y)z_-\), \(\deg Q\le3\). Subtract from \(\eta\) the \(z_-\)-multiple by the degree-at-most-two quotient of \(Q\) by the monic \(X-\beta\), giving a genuine sixth \(\zeta\notin M\) with
  \[
  (Y-\beta)\zeta=\gamma d_-+q z_-.
  \]
  If \(q=0\), \(\operatorname{span}(d_-,\zeta)\) is the genuine rank-two invariant sixth subspace just excluded, with \(F_6^-\) its sum with \(z_-\mathcal P_2\). Hence \(q\ne0\). Set \(w=\zeta\) and \(S_\lambda=\langle z_{+,\lambda},w_\lambda\rangle\). The block cubic pairing is zero, so \((\lambda-\beta)S_\lambda=qP_\lambda\). The real \(4+6\) pairing pays \(\sum_\lambda S_\lambda=0\). Multiplying the block identity by \(\lambda^j\) for \(j=0,\ldots,5\) gives the successive six further zero moments of \(S\), without dividing by \(\lambda-\beta\). Also \(S\ne0\), since otherwise \(P=0\). Thus \(S\) is nonzero at every one of eight labels.

In either case the paired read of \(z_{+,\lambda}\) against \(w_\lambda\) is nonzero on all eight labels, including the exterior. The proof neither inverts individual read values nor deletes a physical row.

#### Exact local debit

At each label put \(a_\lambda=\dim K_{+,\lambda}\) and \(b_\lambda=\dim K_{-,\lambda}\). The two subspaces
\[
 K_{+,\lambda}+\mathbb R z_{+,\lambda},
 \qquad K_{-,\lambda}+\mathbb R w_\lambda
\]
have dimensions \(a_\lambda+1,b_\lambda+1\), and their induced pairing has rank exactly one. Indeed every axis row or column vanishes by true grade pairings (even \(5+6\) is paid), while the indicated mixed read is nonzero. If the ambient local paired dimension is \(n_\lambda\), the \(b_\lambda\)-dimensional kernel in the second subspace lies in the annihilator of the first, so \(n_\lambda\ge1+a_\lambda+b_\lambda\). Summing gives \(11\ge8+2+1=11\). Each local inequality is equality. All these axes have proper labels, so the exterior paired dimension is one. It equals the physical exterior dead count minus one by the actual seam; that count is two. The proper paired dimensions are exactly the actual proper dead counts, proving the stated inventory.

## The two original exterior columns carry opposite strict-tail moments

**Result.** Keep the genuine reverse rank-three \(\Xi\) and forward rank-two fifth-only carrier of the exact-two-exterior census. The actual exterior rows are \(1,j\) at forward clock zero. Their original weighted columns \(b_iA_{i1}\) and \(b_iA_{ij}\), indexed by the eight distinct weighted nodes in the reflected clock \(Y=I-C\), have opposite moments through degree five. Individually their first nonzero moment is either degree three on both or degree five on both. In the former case at least four individually weighted physical rows **strictly after \(j\)** have \(A_{ij}\ne0\); in the latter case at least six do. The second exterior lies at physical \(8\)–\(14\), and at physical \(8\)–\(13\) in the degree-five case. No scan, mirrored rooted order, or exclusion of the remaining two-copy carrier is asserted.

### Original weighted columns, not carried taps

For an exterior row \(a\in\{1,j\}\), use the original scalar functional
\[
 M_a(p)=\sum_{\substack{i>a\\ b_i\ne0}}b_iA_{ia}\,p(Y_i).
\]
The original reflected word uses \(A^{\mathsf T}\), seed \(b\), and \(Y_i=1-c_i\), with chronological order reversed as usual. Its true scalar defect on \(p\) is
\[
 \Delta_-p=A^{\mathsf T}p(Y)b-(Jp)(Y)b,\qquad Jp(X)=\int_0^X p(t)\,dt.
\]
At either exterior, \(b_a=0\), so the subtracted scalar model and the current diagonal term are both zero. By actual triangularity, \((\Delta_-p)_a=M_a(p)\). For \(\deg p\le5\), this is a genuine reflected sixth or lower; its total over the two exterior reads is zero by the original equivariant reconstruction. Thus \(M_1(X^r)=-M_j(X^r)\) for \(r=0,\ldots,5\).

Use the true one-block reflected cubic \(d_-=\Delta_-X^2\) and fourth read \(z_-\) from the typed \(\Xi\) carrier. Its head \(u\) and actual first passive \(v\ne u\) are proper moving roots. They do not use the exterior, so cubic concentration and seed normalization can leave the exterior coordinates themselves unchanged. In the scaled normalization \(z_-=u(u-v)Ne_u\) of “Four actual typed reads,” the true \(\Delta_-X^3\) on the off-head coordinates is \((2u-v)z_-/2\), up to its head-axis term, which is zero at the exterior. The existing conditional \(\Xi\) moving half-clock determinant \(\det(2^7Q_{\mathrm{mov}}(A_{\mathrm{mov}}/2))\ne0\) ensures \(v\ne2u\), where \(A_{\mathrm{mov}}\) is the moving-root companion, not the tableau. Both genuine defects of degrees zero and one vanish, and the cubic has only its proper site block. Consequently \(M_j(1)=M_j(X)=M_j(X^2)=0\), and \(M_j(X^3)\ne0\) when \(z_{-,j}\ne0\).

If \(z_{-,j}=0\), both exterior fourth reads are zero, since their true total is zero. The true fifth band \(K_-+z_-\mathcal P_1(Y)\) then pays \(M_j(X^r)=0\) for \(0\le r\le4\). The cyclic case \(F_6^-=K_-+z_-\mathcal P_3(Y)\) of the exact-two proof has nonzero exterior fourth read, so this is its nonzero-pole case. The latter has a genuine sixth \(\zeta\) with nonzero physical read at \(j\) by the full eight-block mixed cofactor against \(z_+\). (In its notation this is exactly the pole \(\beta=1\), using \((Y-\beta)\zeta=\gamma d_-+qz_-\) and \(q\ne0\).) Therefore the actual exterior functional on \(F_6^-\) is nonzero, while it kills \(K_-+z_-\mathcal P_2\). By the already audited through-six cross, the genuine \(\Delta_-(XQ)\), \(Q=X(X-v)(X-w)(X-x)\), is independent of that rank-four space. Its exterior read is thus nonzero. Since \(XQ\) is monic of degree five, all its lower moments just proved zero, \(M_j(X^5)\ne0\).

### Strict chronological consequence

Put \(d=3\) or \(5\) according to the first nonzero moment. At most \(d\) nonzero coefficients on distinct weighted nodes would all vanish by the moments \(0,\ldots,d-1\) and Vandermonde, contrary to \(M_j(X^d)\ne0\). So at least \(d+1\) genuinely weighted strict later taps are needed. If exactly \(d+1\) later weighted nodes are available, every such tap is nonzero, and their weighted values are precisely \(M_j(X^d)/P'(Y_i)\) on those nodes, with \(P\) their monic node polynomial. The analogous first nonzero moment at the literal origin is the negative of the one at \(j\). In addition, on the eight weighted nodes the sum of the two columns is an affine cofactor \((a_0+a_1Y_i)/P_{\rm live}'(Y_i)\) by its six zero moments, where \(P_{\rm live}\) is their monic degree-eight node polynomial. This allows a zero sum vector; no individual sign or generic column independence is assumed.

The paid forward contiguity through its fourth passive puts both proper axes and the four proper passive reads in the actual first seven after counting the literal origin; thus \(j\ge8\). The reflected \(\Xi\) through-six chronology contains only the literal reflected origin and the proper head and four proper passives, so \(j\le14\). In the degree-five case equality \(j=14\) is impossible without any further clock unit. At that slot the actual reflected exterior is seed zero, and the entire strict input of the monic
\[
 Q_5=X(X-v)(X-w)(X-x)(X-y)
\]
has only its possible head mark: the literal origin and the four genuine earlier passives are roots. The actual head tap is proportional to \(z_{-,j}=0\), with the proportionality denominator \(u(u-v)\ne0\) already paid. The exterior scalar model term is zero as well. Hence the true \(\Delta_-Q_5\) at \(j\) is zero, although it equals \(M_j(X^5)\) by the four lower vanished moments and \(M_j(1)=0\). This proves \(j\le13\) in that case. This last calculation is a genuine whole strict cut; it does not assign a carried head tap to a different physical site in the original weighted column formula.

## The reverse Xi exterior is active in fourth grade

**Result.** In the genuine reverse rank-three \(\Xi\) carrier of the exact-two-exterior census, both actual exterior copies have nonzero reflected fourth reads, the second exterior is at physical \(8,\ldots,13\), and the two original exterior columns have first nonzero weighted moment at degree three (opposite signs at that degree). The reflected first five distinct nonzero seeded passives occupy the contiguous actual chronological rows 3–7. This is not an exclusion of the active two-copy branch, any other rank, or the forward physical-seven mismatch.

### The actual immediate reverse fifth read

Use the already paid carried reflected prefix \(0,u,v,w,x,y\), with actual head \(u\), the four selected proper passives \(R=\{v,w,x,y\}\), and scaled fourth \(z=u(u-v)Ne_u\). The true sixth is detected through these actual six rows by the published through-six \(\Xi\) cross, independent of high opposite support. Let \(p=P_4\) be the anchored quartic fitting the four real passive reads and \(M_4\) the actual affine head-refunded multiplier from the existing “Fit all strict inputs before the genuine fifth” proof. They are \(P_3+\lambda Q,\ M_3+\lambda\kappa_4\), with \(Q=X(X-v)(X-w)(X-x)\) and \(\lambda=(z_y-P_3(y))/Q(y)\). The real head mismatch has coefficient \(\alpha=P_4(u)-z_u\), and \(h=P_4(X)g-z-\alpha e_u\) is zero through the real first six. Its true sixth commutator is identically zero by this cut. On passives its true primitive is
\[
                  Nh=g(JP_4)(X)-M_4(X)z .
\]
The tracked scalar equations prove this identity without the existence of a sixth-only local axis: that axis was needed by the old application to produce an additional sixth equation, not for this fifth equation.

At chronological row 7, suppose that the carried seed is zero. If \(z\ne0\), the actual first mismatch \(h=-z\) has diagonal zero by the commutator, and its \(Nh\) read is zero. This would give \(M_4(c)=0\). The exact units below exclude it at each moving knot and at numerical reflected exterior one (literal reflected zero has no other copy). If \(z=0\), its whole \(E_5^-\) read is zero, since the true fifth is \(\mathbb R d_-+z\mathcal P_1\) and the scalar seed is zero. The actual strict six have \(E_4^-\) rank six from the five passive scalar cardinals at \(0,R\) and the real cubic head axis. Since \(NE_4^-\subset E_5^-\), its strict taps all vanish, contradicting full \(E_{11}^-\). A seeded repeat of an earlier passive is likewise impossible: first subtract its actual same-clock passive mate by causal similarity, transporting its seed, all word spaces and the quartic comparison and keeping the head axis and the strict six. Neither argument deletes a physical row. A new passive at the head's numerical label is allowed if that label is not already in \(R\).

Thus the row is a new genuine proper seeded passive \(s\), distinct from \(R\). If it matches \(P_4\), then \(M_4(s)P_4(s)-JP_4(s)=0\), an old true matched residual which is a unit on the same complementary cubic. Otherwise its actual diagonal is zero by the commutator and the primitive read is zero, giving \(z_s/g_s=JP_4(s)/M_4(s)\ne0\) by the checked units. Hence this is the actual immediate fifth passive with true zero diagonal. In particular neither exterior is physical14.

### Test only the genuine exterior pole

Let \(Q_5=(X-y)Q\) and take the actual sixth
\[
               \eta=\Delta_-Q_5-Q_5(u)Ne_u .
\]
On the actual first four passives its input has only the real head mark, which was compensated. At the immediate fifth passive \(s\) the additional nonzero current input is multiplied by its actual zero diagonal. Thus \(\eta/g=-JQ_5\) on precisely these five real reads. Modulo \(\mathbb R d_-+z\mathcal P_2\), this \(\eta\) equals the actual \(\Delta_-(XQ)\); the existing through-six cross proves its independence there.

The cyclic case in the exact-two census already has nonzero exterior fourth. In the remaining pole case \(H=F_6^-+YF_6^-\) has rank six and \(M=\mathbb R d_-+z\mathcal P_3\) has rank five, with \(F_6^-\cap M=\mathbb R d_-+z\mathcal P_2\). Hence this particular \(\eta\notin M\) can be used to read the pole:
\[
                 (Y-\beta)\eta=\gamma d_-+Q_3(Y)z,\qquad \deg Q_3\le3 .
\]
The coefficient \(\beta\) is independent of the choice of genuine sixth outside \(M\), since shifting any difference in \(F_6^-\cap M\) stays in \(M\). If the exterior fourth read vanishes, the already paid nonzero exterior cofactor implies the genuine sixth \(\eta\) is nonzero there (the subtracted \(z\mathcal P_2\) does not change that exterior read), forcing \(\beta=1\). On the five actual passive reads, where \(d_-=0\), this requires \((r-1)JQ_5(r)/(z_r/g_r)\) to agree with a cubic. Let \(L\) be its cubic interpolant on the actual four \(r\in R\). The real fifth equation would then give
\[
                G(s)=0,\qquad
 G(X)=(X-1)JQ_5(X) M_4(X)-L(X) JP_4(X).
\]
No arbitrary clock-role scan, guessed leading coefficient of \(G\), or division by \(\beta-1\) is used.

### Shared exact replay and scope

In the existing degree-75 reverse \(\Xi\) base over \(\mathbb Z_{(1013)}\), reuse its elected unordered \((v,w)\) and tagged \(x\), then the tracked monic ordered pair, fourth-root quartic and true \(z_y\) quadratic. Their full dimension is \(75\cdot2\cdot4\cdot2=1200\); the same monic complementary cubic for \(s\) gives \(3600\). All divisions in \(P_4,M_4,L\) are the paid distinct-clock, true nonzero read and quadratic-leading units from the existing carrier. Verify \(M_4\) at the four actual old clocks and at \(1\), and its norm on the moving complement. Verify \(JP_4\), \(M_4P_4-JP_4\), and \(G\) on the same complement. The complete base residue factor degrees are \([5,8,8,18,36]\), and the five resulting norms of \(G\), one per displayed component, are \([478,385,638,684,138]\). These are multiplication units of the complete residue algebras and lift to the exact finite-free algebras. The procedure needs no reduction of an unknown tableau, or lift of modular factor degrees. The ordinary relation \(\Xi^-=0\), rather than any numerical parameter root, is the one input.

Run `python -B ai-generated/research/dirk14-unpinned-phi-residual-fourth-passive-replay.py --reverse-exterior-pole` on the exact additive provider postimage. It reuses the same role producer and appends one receipt line. The prior row-eight wrapper accepts both the exact old pinned provider and this exact additive successor, with its legacy receipt unchanged. The first nonzero exterior degree is three by the paired-column chronology proof. No restriction on where the forward physical-seven mismatch goes next is inferred.

The independent replay reproduced stdout SHA-256 `d268895de2a9dc9be6a3627234b9a4f4804d0304ee58382e2dbb85ce5ca046ef`. Both old supplier modes and the old seeded row-eight replay retain their previous output byte-for-byte.

## The reverse Xi cubic has only two physical reads

**Result.** Keep the real width-twenty ordinary order-fourteen unpinned one-exterior carrier of the saturated two-copy census: forward one-block cubic with rank-four fifth, rank-two \(K_+\) and a genuine fifth-only axis; reflected one-block cubic with rank-three fifth. The original unnormalized reflected cubic \(d_-\) is supported exactly at its original live head \(19\) and one original dead row \(r<19\) at that clock, with opposite nonzero values. Every true forward sixth vanishes at \(r\). Once the actual immediate reverse fifth proper passive has been paid, the entire physical suffix \(14,\ldots,20\) is therefore forward sixth-clean, even if it contains one originally dead row. This conclusion does not exclude the two-copy case.

### A genuine rooted local square debit

Let \(u=1-c_{19}\) be the reflected head clock and \(D_u\) its original physical dead coordinates. There is exactly one original live site at \(u\), namely the real head \(19\). Let \(\mu=d_-|_{D_u}\) and \(a=\dim K_{+,u}\). The true reflected local total gives
\[
                      \sum_{i\in D_u}\mu_i=-(d_-)_{19}\ne0 .
\]
In the saturated census, the dead block has dimension \(a+2\) (the reflected cubic line contributes one axis at \(u\)). Its forward subspace \(B=K_{+,u}+\mathbb R\,z_{+,u}\) has dimension \(a+1\); independence of the last direction is the nonzero local cofactor read in that census. By the true \(5+3\) pairing against \(d_-\), \(B\) lies in the local kernel of \(\mu\), and so \(B=\ker\mu\).

For any \(f,g\in B\) take actual original grade-at-most-five pure lifts \(k+\alpha z_+\) of their reads, with \(k\in K_{+,u}\). The lifts may have other dead-clock reads. Their original rooted product is a true pure of grade at most ten, and pairs to zero with the true unnormalized reflected cubic by \(5+5+3=13\). There is no contribution from another clock, since \(d_-\) has only this block. There is none at the live head, since both original lifts are forward sixth-silent there. Hence
\[
                        \sum_{i\in D_u}\mu_i f_i g_i=0
                        \qquad(f,g\in\ker\mu).
\]
No reflected product or product of transported coordinates is being used.

On the \(m\) nonzero coordinates of \(\mu\), the restriction of this kernel is the entire hyperplane of dimension \(m-1\) (extend by zero on the other coordinates). The displayed bilinear form is nondegenerate on these \(m\) coordinates, so total isotropy gives \(m-1\le1\). If \(m=2\), the vector \((\mu_2,-\mu_1)\) in this hyperplane has square value \(\mu_1\mu_2(\mu_1+\mu_2)\ne0\), by the true nonzero local total. Thus \(m=1\). Its unique physical coordinate is \(r\), and \(B=\ker e_r^{\mathsf T}\) on this block. All actual forward sixths \(K_++z_+\mathcal P_2\) have their local reads in \(B\), proving their silence at \(r\).

### Original suffix and exterior readings

In reflected chronology the literal terminal and actual head are originally weighted. The five paid successive proper passive seeds use distinct labels. Concentration of the true cubic changes a seed only at the head clock, and at an originally dead same-clock site its new seed is nonzero only if the original cubic read there is nonzero (the causal subtraction is at the actual cubic ratio). Thus any originally dead site among these five reads is exactly \(r\). Together with the original pointwise sixth silence on all live sites this gives the asserted whole physical suffix \(14,\ldots,20\).

If the exterior fourth is active as proved above, its two opposite original reads give the additional actual row identity
\[
 A_{19,1}+A_{19,j}=A_{r,1}+A_{r,j},\qquad A_{19,j}-A_{r,j}\ne0
\]
for exterior \(1,j\). Indeed \(z_-\) is a nonzero scalar multiple of \(A^{\mathsf T}d_-\), and its exterior total is zero. If \(r<j\), triangularity makes \(A_{r,j}=0\) and the actual live tap \(A_{19,j}\) is nonzero. Neither the order of \(r,j\) nor vanishing of higher forward grades on this suffix is asserted.

## A local fourth-read ratio excludes the same first passive pair

**Result.** Keep the unpinned real width-twenty ordinary order-fourteen DIRK carrier with the active two exterior copies and the genuine reflected rank-three \(\Xi\) fifth. In the forward nonalias slot-five carrier, the two actual first proper passive labels cannot be the same pair as the two actual first reflected proper passive labels after converting the clock \(Y=1-C\), in either order. The two forward passives really precede the fifth-only axis. This excludes neither arbitrary pairs among the five reflected reads nor different forward placements, and makes no stage-count claim.

### An actual local ratio

Use the original fourths \(z_+,z_-\), the paid reverse fifth proper passive, the original two-row reverse cubic with its clean forward mate, and the saturated local count. At each measured reflected proper label \(r\) with actual carried fourth \(\widehat z_r\ne0\), the original suffix pool is \(\gamma_r=b_r\widehat z_r\), where \(b_r\) is its sole original live weight. If \(r\) aliases the reverse head, the original dead mate and live head are both in the suffix; the causal sum of their two opposite-cube rows before scaling has seed \(b_r\), and gives exactly that same original pool. At other measured labels, the only suffix row at that label is originally live and its scaling just divides by \(b_r\).

All original prefix rows at such a measured label are dead. Their local \(K_+\) plus the \(z_+\)-direction fills this physical block: if it is the measured head alias, its one extra dead copy is the sixth-clean suffix mate, whose removal loses no direction. The true reflected fourth pool over the whole clock is zero. Consequently its prefix total is \(-\gamma_r\ne0\), and the prefix \(z_+\) equals \(\theta_r\mathbf1\) modulo the genuine local \(K_+\) on that clock. If a forward first passive is at \(r\), its actual seed-divided carried fourth read equals \(\theta_r\): the causal forward similarities on that leading cut see only earlier same-clock prefix rows, and transport the discarded \(K_+\) term to the two true axes. Thus the already paid scaled forward values at \(b,c\) in \(C\) are
\[
                  \theta_{1-b}=-b^3/6,\qquad
                  \theta_{1-c}=c^3(2b-c)/(6(b-2c)).
\]
No original live read is substituted for a carried passive.

The original mixed block read is \(-\theta_r\gamma_r\) at measured \(r\), since the original forward fourth vanishes on the suffix and its genuine local \(K_+\) term annihilates the opposite fourth. The saturated cofactor therefore gives, up to a common nonzero scalar,
\[
 \theta_r\ \propto\ {\ell(r)\over \gamma_r(r-1)P_U'(r)} ,
\]
where \(P_U\) is the monic reflected proper moving hull, \(\ell(X)=1\) in the cyclic reflected sixth and \(\ell(X)=X-\beta\) in its genuine pole case. This formula only uses the nonzero active exterior normalizer and paid local cofactor; no seventh-cut split identity is needed.

Let \(J_6\) be a nonzero Jacobi polynomial of degree six for weight \(Y\) on \([0,1]\). For any proper root \(r\), exact quadrature of the degree-thirteen polynomial \(Y\,J_6(Y)P_U(Y)/(Y-r)\) gives
\[
                   b_r r P_U'(r) J_6(r)=K\ne0
\]
with one constant \(K\), since \(P_U/(Y-r)\) is monic of degree six and orthogonality kills all lower degrees. The terminal \(Y=0\) contributes zero. The proof needs no weight signs. The holder uses the Rodrigues coefficients \((-1)^{6-k}\binom6k\binom{7+k}6\). Hence \(\theta_r\) is proportional to \(\ell(r)rJ_6(r)/((r-1)\widehat z_r)\).

### The one exact guard on existing roles

Keep the actual reverse ordered pair \(v,w\), third passive \(x\), fourth \(y\), and exact immediate fifth \(s\). Let \(R_4=\{v,w,x,y\}\), \(Q_5=XP_{R_4}\), and keep the established \(P_4,M_4\) with \(\widehat z_s=JP_4(s)/M_4(s)\). Form the cubic \(L_0\) interpolating \(JQ_5(r)/P_4(r)\) on \(R_4\), and put
\[
 G_0(X)=JQ_5(X)M_4(X)-L_0(X)JP_4(X),\qquad
 D(s)=JP_4(s)P_{R_4}(s),\qquad
 \mathcal E(r;s)=(r-s)G_0(s)-[X^3]L_0\,D(s).
\]
Indeed the actual five-read interpolant of \(JQ_5/\widehat z\) is \(L_0+\alpha P_{R_4}\) with \(\alpha=G_0(s)/D(s)\). In the cyclic case it is exactly cubic by genuine sixth independence, so \(\alpha=0\) and \([X^3]L_0\ne0\). In the pole case its product by \(X-\beta\) agrees with a cubic after reduction by \((X-s)P_{R_4}\); comparing the degree-four coefficient yields \((s-\beta)\alpha+[X^3]L_0=0\). In the pole case \(\alpha=0\) would also give \([X^3]L_0=0\), making the genuine sixth agree with a quadratic multiple of \(z\) on the four old passives. Matching the remaining head read by a multiple of the true cubic and using genuine sixth injectivity on the first six rows would put the sixth in \(\mathbb R d_-+z\mathcal P_2\), contrary to its independent sixth direction. Thus \(\alpha\ne0\) in the pole case. This is precisely the actual five-read model for the compensated true sixth \(-JQ_5\), not a synthetic fifth input. Thus \(\mathcal E(r;s)\) is a common nonzero scalar multiple of \(\ell(r)\) in either case. There is no division by the pole slope or by its difference from an individual knot.

Substitute \(b=1-v,\ c=1-w\), compare the two actual local \(\theta\) reads and clear only the already nonzero knot/half-clock and fourth-read factors. Their necessary homogeneous equality is \(\mathcal R(s)=0\), where
\[
 \mathcal R(s)=
 b^4(b-2c)\,w J_6(w)P_4(v)\mathcal E(w;s)
 +c^4(2b-c)\,v J_6(v)P_4(w)\mathcal E(v;s).
\]
Swapping just the forward roles negates this expression with the reverse data held fixed. Both actual reverse orders are already covered by the monic ordered-pair quadratic.

The additive `--reverse-exterior-theta-pair` mode uses the existing degree-75 reverse \(\Xi\) base, its same ordered pair, fourth-root quartic, true fourth-value quadratic, and complementary cubic for \(s\). The finite-free ranks remain 1200 and 3600. Guard \(D(s)\) and all old proper and read units by the same actual clock-and-fifth checks. The multiplication norm of \(\mathcal R\) on the complete complementary cubic lifts as a unit: at \(1013\) its norms by parameter component degrees \([5,8,8,18,36]\) are \([988,751,969,784,576]\). Thus the stated same-pair equality is impossible. There is no specialization of an unknown tableau or additional role sweep.

The optional mode appends one receipt to the pinned `--reverse-exterior-pole` output. The existing row-eight replay still accepts both exact prior suppliers as well as this additive one; its arithmetic and historical stdout do not change.

Independent replay: `python -B ai-generated/research/dirk14-unpinned-phi-residual-fourth-passive-replay.py --reverse-exterior-theta-pair` reproduced the 848-byte stdout, SHA-256 `de8518e2ba7ed2b33ca7e7ba48f850c9769b0f3ee1576d90ae797fb986610e43`, including the byte-identical 745-byte pole prefix.

## Three genuine seventh-cut refunds fix the fourth passive clock and both remaining reads

**Result.** In the real ordinary order-fourteen, width-twenty, active two-exterior-copy reverse rank-three \(\Xi\) chart with a forward nonalias fifth-only axis at physical five, the first three actual forward passive labels determine the **fourth actual passive clock** and all four normalized fourth reads. Neither the hidden axis clock nor its read enters. This is a local determination, not a chart exclusion or a measurement of a later omitted passive.

### Pay a third linear row at the actual zero diagonal

Use the actual forward chronology \(0,u,v,w,e,x,y\), with \(e\) at proper clock \(t\ne x,v,w\) and the distinct proper passives \(R=\{v,w,x,y\}\). In the paid causal coordinates the passive seeds are normalized to one, the two invariant fifth axes \(K_+\) are literal, \(F_5=K_++z\mathcal P_1\) and \(F_6=K_++z\mathcal P_2\), and the four normalized fourth reads \(z_b\) are nonzero. The reverse \(\Xi\) first-mismatch theorem pays zero actual diagonal at physical \(7\). Put
\[
 q=X(X-v)(X-w),\qquad Q=(X-x)q,\qquad
 P=\frac{X[vw(v+w)+(3vw-(v+w)^2)X]}{6(v-2w)},\qquad p_3=P+\eta q,
\]
where \(p_3\) is the true strict three-passive fourth fit (so it fits \(v,w,x\)). Let
\[
 {\cal D}(p)=\sum_{b\in R}\frac{Jp(b)}{z_bP_R'(b)},\qquad
 P_R=\prod_{b\in R}(X-b),\quad Jp(X)=\int_0^X p(t)\,dt .
\]
The four genuine sixths give \({\cal D}(Q)={\cal D}(XQ)={\cal D}(p_3)={\cal D}(Xp_3)=0\). For \(Q,XQ\) refund the actual two fifth-axis marks; the literal origin and all three older passive inputs vanish. For \(p_3,Xp_3\) use the true \(z,Xz\) inputs and refund the actual two axis mismatches. In either case the whole strict cut is matched and the genuine current diagonal is zero, so the current mismatch has no contribution. These are actual compensated primitives: on the four real passives their true sixth multipliers of \(z\) are quadratic, giving the cofactor equations. The clock \(t\) can equal the fourth passive clock without replacing either physical row.

The useful extra row is **linear**, not another equation in the hidden fit parameter:
\[
       {\cal D}((X-x)P)
       ={\cal D}(Xp_3)-x{\cal D}(p_3)-\eta{\cal D}(Q)=0 .
\]
Thus \(Q,XQ,(X-x)P\) give three rows in the two unknowns \(1/(z_xP_R'(x)),1/(z_yP_R'(y))\), with the literal old reads \(z_v=-v^3/6,\ z_w=w^3(2v-w)/(6(v-2w))\) known. Their augmented determinant first determines the clock; rank two will then determine the two reads.

### The augmented determinant fixes the actual clock

Scale all clocks by the actual nonzero \(x\). Write \(\nu=v/x,\ \omega=w/x,\ Y=y/x,\ s=\nu+\omega,\ m=\nu\omega\), and in the scaled variable \(T\) use
\[
 Q_1=T(T-1)(T^2-sT+m),\qquad P_0=T[ms+(3m-s^2)T].
\]
The scalar multiple relating \((T-1)P_0\) to the third row is nonzero by the actual half-clock guard. Define \(A=JQ_1,\ B=J(TQ_1),\ K=J((T-1)P_0)\).

Let \(V(T)=(A(T),B(T),K(T))^{\mathsf T}\). In this scale the two known reads are \(-\nu^3/6\) and \(\omega^3(2\nu-\omega)/(6(\nu-2\omega))\). Their actual cofactor denominators use \(P_R\) rescaled to the roots \(\nu,\omega,1,Y\). Thus the third column in the augmented determinant is precisely \(c=V(\nu)/(z_\nu P_R'(\nu))+V(\omega)/(z_\omega P_R'(\omega))\), in the scaled normalization.

The three-evaluation determinant is
\[
 \det[V(1),V(Y),V(T)]
 =\frac{Y^2(Y-1)^2T^2(T-1)^2(T-Y)}{720}\,D(T,Y),
\]
where
\[
 D(T,Y)=TY(2s^2-4ms-6m)+(T+Y)(15m^2-3ms)+12m^2(1-s).
\]
Substituting the two known reads, the weighted terms combine by
\[
 \omega(2\nu-\omega)(\nu-1)D(\nu,Y)+
 \nu(\nu-2\omega)(\omega-1)D(\omega,Y)=(\nu-\omega)m\,I(Y),
\]
where
\[
 I(Y)=\mathcal A(s,m)Y-3m[(2s+3)m-2s^2+s],\qquad
 \mathcal A=45m^2-8ms^2-24ms+18m+4s^3-3s^2.
\]
In fact \(\det[V(1),V(Y),c]=-Y^2(Y-1)^2 I(Y)/(120(2\nu-\omega))\).
All removed factors are paid: \(Y\ne0,1\), the four clocks are distinct, \(\nu-2\omega\ne0\) is the actual half-clock guard, and \(2\nu-\omega\ne0\) by the nonzero old \(z_\omega\). Consistency of the same three rows gives \(I(Y)=0\), with no fourth row postulated.

If \(\mathcal A=0\), then \((2s+3)m=2s^2-s\) because \(m\ne0\). At \(2s+3=0\) the right side is \(6\ne0\). Otherwise the substitution \(m=s(2s-1)/(2s+3)\) gives
\[
 \mathcal A=-2s(s-1)(2s-3)^3/(2s+3)^2 .
\]
The case \(s=0\) gives \(m=0\); \(s=3/2\) gives \(m=1/2\) and one actual old clock equals \(x\). At \(s=1,\ m=1/5\), the three actual moving roots \(x,\nu x,\omega x\) have \(\nu,\omega\) the two roots of \(T^2-T+1/5\). The two fixed degree-twelve moving-family comparisons in “The fixed Jacobi degeneration” exclude that ratio without any actual alias hypothesis on the three roots. Hence \(\mathcal A\ne0\), and the next actual passive satisfies
\[
 \boxed{\ y=x\,\frac{3m[(2s+3)m-2s^2+s]}{\mathcal A(s,m)}\ }.
\]

### The remaining two reads are uniquely determined

A rank drop implies that their evaluation columns at \(1,Y\) are dependent. The simultaneous zero \(A(1)=B(1)=0\) gives \(s=1,m=1/5\), the already excluded old fixed Jacobi ratio on the actual moving family. Otherwise \(B(1)A-A(1)B\) is nonzero. Its double factors at 0 and 1 are genuine, and the cofactor relation for this combination at the two remaining actual old reads gives a second equation \(G(Y)=0\).

The symbolic replay specifies the four polynomials: \(H,L,M\) are constant multiples of the three minors stripped by \(T^2(T-1)^2\). The same old-read weights as above give the polynomial \(G\) after clearing \(m(\nu-\omega)\) and paid cofactor factors. The first resultant is \((s-m-1)A_0B_0\), and \(\operatorname{Res}(H,T^2-sT+m)=-m(s-m-1)A_0\). Here \(m(s-m-1)\ne0\). The factor \(A_0\) forces a root at \(\nu\) or \(\omega\) of the stripped nonzero primitive combination. It cannot force both (the original primitive would have four distinct double roots at \(0,1,\nu,\omega\), degree at most six). With one of those old roots, the actual old-read cofactor then forces \(Y\) to equal that old clock, forbidden. Thus \(B_0=0\). The two further symbolic resultants for \(G,L\) and \(G,M\), eliminated against \(B_0\), restrict \(s\) to \(0,1,2,3/2,2/3,7/10\). The exact specialized ideals discard the first five by \(m=0\), the old Jacobi ratio, a unit, or \(Y=1\). The only remaining ratios are
\[
         s=7/10,\quad m=1/10,\quad Y=3/5,\quad
         \{\nu,\omega\}=\{1/5,1/2\}.
\]

This is a fixed three-root obstruction, not a moving-role scan. Compare the two actual moving-family cross polynomials for \(x,x/5\) and \(x,x/2\): with \(L=L_7,\ Q_{\rm end}=XD_6\), use
\[
   \big[L(X)Q_{\rm end}(\rho X)-Q_{\rm end}(X)L(\rho X)\big]/X,
                       \qquad \rho=1/5,1/2 .
\]
The division removes an exact common origin, permissible at \(x\ne0\); the top degree-fourteen terms cancel. Both primitive integer polynomials have degree twelve, retain leading residue \(726\) at \(1013\), and have gcd one there. Thus their degree-preserved characteristic-zero resultant is nonzero, excluding the fixed tuple. No actual tableau or moving parameter is reduced modulo a prime.

With the clock already fixed, the two remaining cofactor entries, and hence the two nonzero normalized fourth reads, are uniquely determined by the consistent rank-two system. This does not identify any omitted clock in a different cut.

Run the [standalone exact checker](dirk14-reverse-xi-third-linear-seventh-refund-replay.py) with `python -B` and no arguments. Independent replay reproduced stdout SHA-256 `7f474a692d9708cf0a74ccea5f018a66951c6b678f48dc8ce02fb40e198a5146`.

### The two actual first passive triples cannot coincide

Keep exactly the same real ordinary two-exterior-copy reverse rank-three \(\Xi\), forward nonalias slot-five chart. Convert both orientations to the same clock. Then the sets of the actual first three seeded passive labels in the two orientations are different. This uses the forced fourth clock, not either of the reconstructed fourth reads.

Write \(r_1,r_2,\tau\) for the elected reflected first passive pair and its tagged third passive, in reflected clocks. If the two triples coincide and the forward third passive is \(x=1-\tau\), the first pairs coincide, already excluded by the [same-pair proof](#a-local-fourth-read-ratio-excludes-the-same-first-passive-pair). Otherwise, with \(r\) one of the two pair roots and \(r'\) the other, the actual forward third is \(x=1-r\) and its old pair is \(\{v,w\}=\{1-r',1-\tau\}\). The forced fourth clock is symmetric in \(v,w\), so no forward ordering choice is omitted.

Let \(S_0=v+w,\ M_0=vw\). In terms of the unscaled knots, the proved affine constraint is \(D y=N\), where
\[
\begin{split}
 D&=45M_0^2-8M_0S_0^2+(4S_0^3-24M_0S_0)x+(18M_0-3S_0^2)x^2,\\
 N&=3M_0[2S_0M_0+(3M_0-2S_0^2)x+S_0x^2].
\end{split}
\]
Indeed \(D=x^4\mathcal A\) and \(N=x^5\,3m[(2s+3)m-2s^2+s]\). The actual \(D\ne0\) by the preceding seventh-cut proof. If the monic reflected moving polynomial is \(P_-(Y)=\sum_{j=0}^7 p_jY^j\), the actual fourth proper clock requires \(P_-(1-y)=0\) and hence
\[
            \sum_{j=0}^7 p_j (D-N)^jD^{7-j}=0 .
\]
This equation does not require a slope or any unknown tableau read to be inverted in a residue field.

Use the already established degree-75 reverse \(\Xi\) parameter algebra over \(\mathbb Z_{(1013)}\), with its exact elected unordered pair and tagged third, and adjoin \(r\) by the same monic quadratic; \(r'=r_1+r_2-r\). This is the entire rank-150 algebra for the second case. The norm to the pair base of \(a_0+a_1r\) is \(a_0^2+(r_1+r_2)a_0a_1+r_1r_2a_1^2\), valid also when the residue pair splits. The shared exact \(\Xi\) provider computes the five complete residue factors, the simple monic moving polynomial and the elected pair/tag. The norms of the displayed homogeneous evaluation, by residue base degrees \([5,8,8,18,36]\), are \([986,432,565,92,993]\). They are all nonzero, so the multiplication determinant of the homogeneous evaluation is a unit over the localized exact base. Its evaluation at a real tableau role cannot vanish. No fourth-root, fourth-read or extra ordered-knot algebra is needed, and nothing here excludes different early triples or another forward placement.

The same seventh-refund checker has an optional `--coincident-early-triple` mode, followed by the path to `dirk14-unpinned-phi-residual-fourth-passive-replay.py` (pinned source). It retains the byte-identical default symbolic receipts and appends only the rank-150 receipt.

## The whole clock hull pays an unmasked fourth-square interpolation

**Result.** In the actual active two-exterior-copy, reverse rank-three \(\Xi\) carrier, the original fourth-square block profile, normalized by the mixed fourth cofactor, has one polynomial of degree at most five on all eight numerical blocks. In the forward nonalias slot-five chart, this gives one common-clock interpolation system for all four actual forward passive reads, including the determinant-forced fourth clock. It uses the genuine five reverse passives and no new role scan. No unequal-triple class is claimed excluded.

Use reflected clock \(Y=1-C\) throughout. Let \(V=U\cup\{1\}\) be the seven proper labels and the exterior, \(P_V=\prod_{\lambda\in V}(Y-\lambda)\). Write \(z_+,z_-\) for the original forward and unnormalized reverse fourths in the chosen carried read scales. The active two-copy census and its genuine cyclic/pole alternative give
\[
 C_\lambda=\langle z_{+,\lambda},z_{-,\lambda}\rangle
              =\kappa\ell(\lambda)/P_V'(\lambda),\qquad \kappa\ne0,
\]
where \(\ell=1\) in the cyclic case and \(\ell(Y)=Y-\beta\) in the pole case. The original reverse cubic has just its live head and its one original dead same-clock mate \(r\). All original forward sixths are zero at \(r\) and at live sites.

### A genuine product with an invariant fifth pays the missing block

Let \(B_\lambda\) be the full original dead-coordinate block at \(\lambda\), omitting \(r\) if present and omitting the literal forward origin at the exterior. At a proper label the exact dead count is \(1+\dim K_{+,\lambda}+\mathbf1_{\lambda=c_Y(r)}\), where \(c_Y(r)\) denotes the reflected clock of \(r\). The true sixths vanish at this reserved \(r\). At the exterior exactly one eligible physical coordinate remains, namely the second exterior; both \(K_+\) axes are proper. Clock invariance of the actual \(K_+\) makes each \(K_{+,\lambda}\) its actual spectral component inside the same \(F_5^+\), so choosing a vector supported on one block costs no extra grade. The saturated local mixed pairing against the fourth (cyclic) or the genuine pole sixth (even at the pole) certifies independence of the remaining fourth direction. Thus on **every** actual block, not just the five measured ones,
\[
 B_\lambda=K_{+,\lambda}+\mathbb R z_{+,\lambda},
 \qquad \dim B_\lambda=1+\dim K_{+,\lambda}.
\]
Put \(L_\lambda(f)=\langle f,z_{-,\lambda}\rangle\) on this actual block. It annihilates \(K_{+,\lambda}\) by the true \(5+4\) test, since that invariant component is supported at a single clock.

For every \(k\in K_{+,\lambda}\), the ORIGINAL product \(k\odot z_+\) is a genuine pure of grade at most nine, and is supported on \(B_\lambda\). Its pairing with the genuine reverse fourth is paid at \(5+4+4=13\), giving \(L_\lambda(k\odot z_+)=0\). No transported coordinate product or reflected rooted product is needed.

If \(C_\lambda\ne0\), \(\ker L_\lambda=K_{+,\lambda}\), so multiplication by the local \(z_+\) preserves that kernel. On the one-dimensional quotient it acts by a scalar \(\theta_\lambda\). Apply it to the original local all-ones vector and to \(z_{+,\lambda}\):
\[
 z_{+,\lambda}-\theta_\lambda\mathbf1_{B_\lambda}\in K_{+,\lambda},
 \qquad
 z_{+,\lambda}^{\odot 2}-\theta_\lambda z_{+,\lambda}\in K_{+,\lambda}.
\]
The first equality in the quotient also gives \(C_\lambda=\theta_\lambda L_\lambda(\mathbf1_{B_\lambda})\), so both factors are nonzero. In particular the conclusion holds at the fifth-only clock, even if both axes lie there. If \(C_\lambda=0\), \(L_\lambda\) kills the entire \(B_\lambda\), and therefore also the local square. This uses the actual basis above, not a nondegenerate fourth pairing at a pole; no multiplicative invariance or reciprocal is required there. A nonzero \(z_-\)-read on another physical coordinate of that same block would not matter, since the square is zero off \(B_\lambda\). The exterior is not such a pole: its actual two opposite fourth reads and its nonzero forward fourth at the second exterior make \(C_1\ne0\).

The actual rooted grade-eight square pairs to zero with the genuine reverse \(z_-\) and \(Yz_-\) (total grades twelve and thirteen). There is no contribution at the literal reflected origin since it is originally live. Dividing the cofactor-scaled profile by the one common nonzero \(\kappa\), these are two zero Lagrange moments on \(V\). Thus its interpolant \(\phi\) has degree at most five (successively its coefficients of degrees seven and six vanish), and
\[
 \phi(\lambda)=
 \begin{cases}
   \ell(\lambda)\theta_\lambda,& C_\lambda\ne0,\\
   0,& C_\lambda=0 .
 \end{cases}
\]
This replaces the former one-mask condition by an unmasked condition, even when an actual unmeasured proper label is the pole. In that latter case \(\phi\) has the actual factor \(Y-\beta\), and \(\theta\) off the pole is represented by its degree-at-most-four quotient.

### The actual five-clock and forward-four comparisons

Let \(W\subset U\) be the genuine reverse five-passive bank, and \(P_W=\prod_{s\in W}(Y-s)\). At \(s\in W\), \(\gamma_s\ne0\) is the ORIGINAL suffix fourth pool at its clock (\(b_s\) times the carried normalized reverse fourth, including the actual same-clock head-mate sum). The entire true suffix is forward-sixth-clean; since the full eligible block \(B_s\) is spanned by the restricted forward fifth axes and fourth, no coordinate of \(B_s\) is in that suffix. At a measured \(s\), the sole original live copy is in the suffix, and if \(s\) is the head alias its one excluded dead mate is there too. The original reverse fourth total over the whole proper block is zero. Thus \(L_s(\mathbf1_{B_s})=-\gamma_s\); in particular these labels are not poles, consistently with the genuine nonzero five passive reads. It follows that
\[
 \phi(s)=-\kappa\,\frac{\ell(s)^2}{\gamma_sP_V'(s)}
 \qquad (s\in W).
\]
Define \(T_4\) by these five values without the common \(\kappa\). Then \(\phi=\kappa T_4+\mu P_W\) for one scalar \(\mu\).

For an actual early forward passive clock \(a\in\{v,w,x,y\}\), put \(\bar a=1-a\). Use the original fourth \(z_+\) corresponding to the paid carried fourth normalization. In the causal same-clock echelon concentration of \(K_+\), the row \(r\) already has zero reads of both axes, so leave it unchanged. Its complete sixth silence then keeps it out of the first seven: the two named axis rows and the four nonliteral passive rows all detect a genuine forward sixth, and physical one is exterior. The first seven are all originally dead. Therefore the carried read at the passive in question only uses original inputs at eligible coordinates \(B_{\bar a}\) (at the same clock and not later). Under this actual row map the local all-ones input gives the true carried seed; the local \(K_+\) part gives zero at the passive, since only the two actual axis rows carry it. Thus at a non-pole the actual seed-divided fourth \(z_a\) is exactly \(\theta_{\bar a}\). This argument permits the fourth passive \(y\) to have the actual fifth-axis clock, without conflating the two physical rows. At a pole both scaled sides are zero. In all cases,
\[
             \boxed{\quad \ell(\bar a)z_a
                    =\kappa T_4(\bar a)+\mu P_W(\bar a),
                              \qquad a\in\{v,w,x,y\}.\quad}
\]
Here \(y\) and the two later early fourth reads are those fixed by the genuine augmented seventh-cut determinant/rank result. At least two of the four labels are measured in \(W\); any one gives the common \(\kappa\) by a nonzero ratio, and the others give actual measured comparisons. If both omitted proper labels occur among the four, eliminating \(\mu\) from their two real rows gives an additional single cross-equation, with nonzero \(P_W\) at those labels. If only one occurs, it determines \(\mu\) and yields no second omitted comparison. The geometry alone does not force an omission into these four.
