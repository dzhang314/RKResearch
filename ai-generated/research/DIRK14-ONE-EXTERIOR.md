# DIRK14 with one exterior zero-weight abscissa

Here an exterior abscissa is the abscissa of a zero-output-weight stage not shared by a nonterminal stage with nonzero output weight. This note studies the real twenty-stage case with twelve zero weights and exactly one exterior abscissa. It does not eliminate that whole case.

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
