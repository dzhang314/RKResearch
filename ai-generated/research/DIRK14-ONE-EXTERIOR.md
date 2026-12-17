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
