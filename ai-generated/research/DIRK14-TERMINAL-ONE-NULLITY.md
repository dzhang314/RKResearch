# The terminal-one DIRK14 chart needs four kernel directions

**Theorem.** In the normalized, ordinary, real, 20-stage lower triangular order-14 chart with \(C(2)\), \(b_{20}\ne0,\ c_{20}=1,\ t=19,\ \kappa=3\), the remaining tuple \(r_6=12,\ r_8=15,\ \nu_6=3,\ \nu_3\le2\) is impossible. The [preceding support cuts](DIRK-LINEAR-WORD-BOUND.md#a-second-support-cut-at-t19-kappa3) reduce \(\kappa=3\) to this tuple. With the earlier exclusion of \(\kappa\le2\), the normalized real terminal-one \(C(2)\) chart therefore requires \(\kappa\ge4\). The unrestricted real interval stays **20–21**.

The [later eighth-grade rank cut](DIRK14-STRICT-EIGHTH-RANK.md) excludes equality in the shared rank budget without a total-nullity hypothesis.

This is a written proof depending on the linked earlier chronological eliminants. The projection and grade bookkeeping were independently reviewed; the earlier eliminants were not replayed anew, and this is not a new Lean certificate.

**Main idea.** The grade-eight equality moves a nonzero annihilator strictly before a low-grade right-kernel onset. The reversed flag still needs at least five dimensions on the suffix alone: low-grade columns supported there supply the missing positivity tests. This leaves exactly one earlier annihilator, so it is clock-local and has zero transpose advance. The resulting low forward ranks force its support to be indistinguishable through too many grades.

## 1. Conventions and elementary ranks

Use the corrected representative of [terminal-one normalization](dirk14-width-twenty-terminal-one-cubic-normalization/README.md#1-the-terminal-one-tableau-admits-two-corrections-preserving-original-low-data). Write \(C=\operatorname{diag}(c)\), \(Y=I-C,\ N=A^{\mathsf T},\ w=Yb\), \(A\mathbf1=c,\ Ac=c^2/2\). Products of vectors are pointwise. \(D_j=NY^{j-1}b-Y^jb/j\) satisfy \(D_1=D_2=0\), the last column of \(A\) is zero, and \(d=D_3\) has \(d_{19}=b_{19}y_{19}^3/6\ne0\). The first row is zero. Full rooted stage spaces \(E_j,F_j\) (all, respectively pure, grade at most \(j\)) are paired with scalar models \(x,J\), \(Jp(x)=\int_0^x p\). The output \(b\) pays through grade 13, and \(w\) through grade 12 with density \(1-x\). Superscripts \(P,Q\) denote literal leading restrictions, \(P=1{:}19\). Such restrictions commute with \(A,C\) and products, so all the corresponding rooted/pure spaces restrict onto the cropped spaces. Write
\[
 L=(CA-AC-A^2)^P,\quad r_j=\dim E_j^P,\quad f_j=\dim F_j,\quad
 \nu_j=\dim(E_j^P\cap\ker L),\quad
 M_i=\operatorname{Ann}E_{13-i}^P .
\]
The inclusion \(LE_j^P\subset F_{j+2}^P\) follows from \(xJ-Jx-J^2=0\). Pure restriction to \(P\) is injective through grade 13 since the removed weight is nonzero. For \(j\le6\), \(r_j=j+1+f_j\) by the \(w\)-test against the scalar model itself. The full grade-seven split \(\dim E_7=f_7+8\) follows by testing \(p=xq\) against \(bq\) at grade 13 (the literal origin gives \(p(0)=0\)).

The grade-three pure line is spanned by \(h=Ac^2-c^3/3\); at the first nonzero clock \(a\), \(h_i=a^3/6\) and \((Lh)_i=-a^5/24\). In particular \(h\notin\ker L\). Pure growth through seven is strict: a plateau would give an \(A,C\)-invariant pure space containing \(h\), hence \(c\), contrary to the positive first moment. The invariant-space implication is the cubic argument of [earlier cubic argument](DIRK-LINEAR-WORD-BOUND.md#the-cubic-and-the-fourth-pure-space); it holds on any leading crop. Thus
\[
 f_6=5,\quad f_4\ge2,\quad f_5\ge3,\quad f_7\ge6,\quad
 r_7\ge13,\quad \nu_4\ge r_4-f_6=f_4.
\]
We also use the existing width-20 theorem \(E_{12}=\mathbb R^{20}\) from the [grade-twelve rank theorem](dirk14-width-twenty-deficient-twelfth-complete/README.md). It applies to this normalized tableau, which still has full rooted order.

The survivor gives \(\dim LE_6^P=9=r_8-6\). Five independent rows \(p(C)w,\deg p\le4\), and the origin row \(e_1\), are independent modulo \(M_5\): test on \(xp\) and on \(1\). All kill \(F_8^P\). Consequently
\[
 F_8^P=LE_6^P,\qquad
 \operatorname{Ann}F_8^P=M_5\oplus w\mathcal P_4(C)\oplus\mathbb R e_1. \tag{1}
\]

## 2. Moving rows strictly before a right onset

A nonzero anchored right vector \(u\in E_4^P\cap\ker L,\ u_1=0\) has a first nonzero entry \(k>1\). Its scalar model \(g\) vanishes at zero, and \(a_{kk}=0\) by the diagonal of \(L\). Let \(q_k\) be the dimension of the restriction of \(E_4^P\cap\ker L\) to rows through \(k\) (it includes \(\mathbf1\)). The left kernel on that crop has at least \(q_k\) dimensions, all extending by zero to \(\ker L^{\mathsf T}\) and killing \(F_8^P\) by (1). Every such row ends strictly before \(k\): the vector \(u^2-2A(g'(C)u)\) is pure through grade eight, and the primitive term vanishes through \(k\). This works also for pure \(u\).

For **nonpure** \(u\), let \(a\) be the lowest and \(b_*\) the highest exponent of \(g\), so \(1\le a\le b_*\le4\). Actual descendants of \(u\) by at most four \(A,C\) advances vanish before \(k\), have grade at most eight, and their scalar models span \(x^a,\ldots,x^{b_*+4}\). Indeed, for \(s\) advances, the scalar operations \(x^s,x^{s-j}Jx^{j-1}\), \(1\le j\le s\), shift exponent \(i\) to \(i+s\) with multipliers \(1,1/(i+j)\). These isolate each shifted monomial whenever \(s\ge m-1\), \(m\) the number of nonzero terms, by the Cauchy/Vandermonde identity (clear denominators). For \(s=m-1,\ldots,4\) the shifted intervals overlap or touch: adjacent occupied exponents differ by at most \(5-m\) if \(m\ge2\). Back-substitution in \(x^s g\) for decreasing \(s\) fills the lower end.

Decompose each left row above by (1). Pair with the supported descendant realizing \(x^a p\), where \(p\) is its polynomial in (1). The only contribution is \(\int_0^1(1-x)x^a p^2\) at grade \(8+4=12\) against \(w\), yet supports give zero. Thus \(p=0\). Removing the origin line gives **at least \(q_k-1\) independent rows of \(M_5\) strictly before \(k\)**, also in \(\ker L^{\mathsf T}\).

Such a nonpure \(u\) exists. Otherwise take the earliest onset of the \(\nu_4-1\) dimensional anchored subspace, all pure. On \(Q=1{:}k-1\), \(\dim F_4^Q\le f_4-(\nu_4-1)\le1\). If any clock there is nonzero, the cropped cubic is nonzero, so the pure cubic line equals \(F_4^Q\), is \(A,C\)-invariant and contains \(c^Q\). All proper clocks there are identical and every profile lies in \(\operatorname{span}(1,c^Q)\) by \(C(2)\). If no clock is proper, only constant profiles occur. In either case the at least two left rows just constructed through \(k\) end earlier and kill \(F_4^Q\); one nonzero combination kills the constant too. It annihilates all rooted profiles, contradicting full \(E_{12}\). We will reuse this observation whenever \(\dim F_4^Q\le1\) before a grade-four onset.

## 3. A localized reverse cubic bound

**For every such nonpure onset, the restriction of \(M_6\) to \(k{:}19\) has dimension at least five.** Here the only substantial imported arithmetic is the previously proved local signed cubic chronology and the projected four-knot calculation. The suffix is not assumed to be an order-14 tableau or an ordinary quadrature.

Work on indices \(k{:}20\), padding every \(M_j\) by a zero at 20 before restriction, and call the resulting spaces \(U_j,\ 3\le j\le6\). This does not change the restricted ranks. \(N,Y\) commute with suffix restriction by upper triangularity; reverse the index order for the lower triangular chronological lemmas. The restricted \(D_j\in U_j\), \(j=3,\ldots,6\), by genuine scalar integration by parts on the full method, \(D_1=D_2=0\), and \(N U_j,Y U_j\subset U_{j+1}\). The first reversed row and clock are zero, \(b_{20}\ne0\), \(d_{19}\ne0\). Every \(U_j\) kills supported rooted columns of grade \(\le13-j\), because those columns vanish on the omitted prefix and the added terminal entry of each row is zero.

No consecutive spaces can coincide. A plateau makes a common \(N,Y\)-invariant space containing \(d\) and hence \(w\), by the already established inverse argument in [the previous reverse plateau proof](DIRK-LINEAR-WORD-BOUND.md#use-the-reverse-flag-on-the-remaining-rows). Explicitly \((6(YN-NY)-Y^2)w=-6d\); project to nonzero \(Y\)-clocks and invert the compressed triangular operator with diagonal \(-y_i^2\). An invariant space is preserved by the inverse there. Pairing \(w\) with the supported \(g(C)u\) has value \(\int(1-x)g^2>0\). For this test the original grade-four representative of \(u\) can be lifted to the full tableau; its entry at 20 is immaterial. Thus if \(\dim U_6\le4\), the ranks are \(1,2,3,4\).

**Replacement for suffix quadrature.** At least five distinct proper \(y\ne0\) labels on the suffix support \(b\). More generally, if \(U=U_4\) or \(U_5\) is \(Y\)-invariant, at least five proper labels have \(b\)-block outside the corresponding block of \(U\). Indeed, for at most four such labels take their hull \(q\) in the original \(c\) coordinates. In the first case the suffix row \(w q(C)\) is zero. In the second it belongs to \(U\), by the direct splitting of an invariant space over diagonal eigenspaces (the zero-\(y\) block contributes zero). It kills the supported grade-eight descendant realizing \(x^a q(x)\). But the full paid pairing is \(\int_0^1(1-x)x^a q^2>0\). No pooled-coordinate summation on the suffix was used.

**Two detectors.** For an invariant \(U=U_j,\ j=4,5\), take the first two distinct proper labels \(z_1,z_2\) in reverse chronology at which the scalar block is detected modulo \(U\), meaning the restricted \(b\)-block has left the restricted corresponding block of \(U\) on the prefix so far. This eventually happens at every label just counted. There are two functionals supported on their respective clock blocks through detection, killing \(U\) and reading 1 on \(b\). For \(p=X(X-z_1)(X-z_2)q,\ \deg q\le1\), choose \(u_p\in U\) matching \(b p(Y)\) on the prefix through the second detection. This is possible blockwise: take zero at the three roots and use undetected membership on other labels. Then \(N(b p-u_p)-b Jp\in U_{j+1}\); its two reads are \(-Jp(z_i)\) by triangularity. These are independent because simultaneous zeros give the degree-at-most-five primitive double roots at all three points. This contradicts unit gain. This is the detector proof of [the earlier two-detector proof](dirk13-real-seventeen-forces-c2/README.md) with block detection supplied by the preceding support test.

The identical argument works in the *forward* flag, replacing \(Y,N,b,U_j,U_{j+1}\) with \(C,A,\mathbf1,F_4,F_5\) on the full tableau, when \(f_5=f_4+1\). At least two proper labels are detected: the \(b\)-pooled nonzero proper labels suffice, since \(b\) kills \(F_4\), and \(x\) times a squared hull excludes a single such label. Thus then \(F_4\) is not invariant and \(F_5=F_4+CF_4\).

**Cubic chronology, including vertical labels.** Let \(r\) count distinct labels carrying the restricted \(d\).

* If \(r=2\) or \(3\), the \(d\)-powers fill \(U_4\) or \(U_5\) respectively, making it invariant, impossible.
* If \(r=1\), choose a complement \(\tau\) to \(d\) in \(U_4\). Noninvariance gives \(U_j=\mathbb R d+\tau\mathcal P_{j-4}(Y)\) for \(4\le j\le6\). Use the [projected single-head argument](../lower-bounds/proof-dependencies/dirk_multigrade_confluent_cut_rank_and_weighted_reflection_20261123.md), specifically the **pre-quadrature** conclusion of its two displayed hypotheses. Delete the first pivot of \(d\) by subtracting a multiple of \(d\) before deletion. This projection \(\pi\) commutes with clocks, and \(N'=\pi N E\), \(E\) reinserting zero, is lower triangular in reversed order. Primitive errors on \(bP-\tau q\), \(\deg P\le m,\deg q\le m-4,\ m=3,4,5\), belong to \(U_{m+1}\); commutator errors on \(bP\) for \(m=3,4\) belong to \(U_{m+2}\) by the scalar \(XJ-JX-J^2=0\) identity and the \(D_j\) advances. Projection corrections belong to the projected \(Nd\) line for primitives, and to the span of projected \(Nd,YNd,N^2d\) for commutators, hence are paid by grades four and five. The projected four-knot lemma gives at most **three** proper labels of \(\pi b\). Projection changes \(b\) only on the one label of \(d\), leaving at least four. No assertion that projection preserves sums is needed.
* If \(r\ge4\), \(U_j=d\mathcal P_{j-3}(Y)\) for \(j=3,\ldots,6\). Consequently the actual suffix satisfies all nine signed scalar/head reads
  \[
  N(bP)=b JP+d T(P)\quad(\deg P\le5),\qquad
  N(dQ)=d V(Q)\quad(\deg Q\le2),
  \]
  with \(T(1)=T(X)=0,T(X^2)=1,\deg T(X^m)\le m-2,\deg V(X^m)\le m+1\) in the stated ranges. Use only the **local chronological split** of the [signed cubic chronology](dirk13-real-nonc2-three-reverse-clocks/README.md), not its full-quadrature hypothesis or the concluding global claim. In that split the first vertical through two proper regular sites is impossible or leaves only the old origin and at most four proper scalar sites (the generic, coincident, and golden third-polar calculations). After three regular proper observations, the homogeneous fourth gate and the doubled-fourth calculation leave at most four proper scalar labels outside the monomial branches. The homogeneous fourth gate treats the fresh regular fourth itself, so a no-split history of five proper scalar labels cannot bypass it. In the monomial branches the propagated equality is \(Yd=\gamma Y^{j+1}b\) on the actual suffix, with \(\gamma\ne0,\ j=1,2,3\), also when the first departure is at the numerical origin. The first alternative violates the five-proper-label test. In the second, test \(Yd\in U_4\) on the supported grade-eight representative of \(x^a\). The result is zero versus \(\gamma\int_0^1(1-x)^{j+1}x^a\ne0\) at ordinary grade \(\le12\). This replaces the old summation argument.

This proves the localized bound. In particular, the [homogeneous fourth gate](dirk13-real-nonc2-fourth-polar-homogeneous/README.md) and [doubled-fourth alternatives](dirk13-real-nonc2-double-fourth-polar/README.md) are used before the ordinary summation tests in their original application. The positive supported pairings above replace those tests; no suffix quadrature is assumed.

## 4. The remaining forward ranks

For any nonpure onset, the previous sections give \(19-r_7=\dim M_6\ge5+q_k-1\ge6\). Thus \(r_7=13\) and \(q_k=2\). The space of earlier \(M_6\)-rows is exactly one line, spanned by a nonzero \(\lambda\in M_5\cap\ker L^{\mathsf T}\) ending before \(k\). Since \(Y\lambda,N\lambda\in M_6\) end there too, both are multiples of \(\lambda\). It is supported on one clock, and \(L^{\mathsf T}\lambda=0\) gives \(N\lambda=0\).

As the full grade-seven rank is at least 14 and at most \(r_7+1=14\), \(f_7=6\). The inclusion \(LE_5^P\subset F_7^P\) gives \(6+f_5-\nu_5\le6\), hence \(f_5=\nu_5=3,\ f_4=2\). Also \(\nu_3=2\) by \(LE_3^P\subset F_5^P\), \(r_3=5\) and the initial cap. If \(\nu_4=3\), choose the latest possible anchored grade-four onset \(k\); restriction through it is injective on the entire grade-four kernel. If that vector is pure, then \(\dim F_4^Q\le1\), impossible by §2. Otherwise \(q_k=3\), again impossible. Thus \(\nu_4=2\), and \(r_4-\nu_4=7-2=5=f_6\) gives
\[
 F_6^P=LE_4^P,\qquad F_8^P=LE_6^P. \tag{2}
\]
Choose now the anchored grade-three kernel vector \(u=g(c)+\beta h\) with onset \(k\). It is nonpure by the cubic debut. Use its \(\lambda\) as above, and put \(Q=1{:}k-1\). The equalities (2) restrict to \(Q\). If \(E_6^Q\) is constant on the support of \(\lambda\), then \(\lambda\) kills every rooted column through grade 12: unary extensions by \(N\lambda=0\), and positive products by induction because at least one factor has grade at most six. This contradicts full \(E_{12}\). There is also a contradiction whenever \(E_6^Q\) is an algebra stable under \(A\), since it contains \(\mathbf1\), hence all rooted profiles, and \(\lambda\) annihilates it.

## 5. The earlier clock algebra

Let \(m\) count distinct clocks on \(Q\), including zero, and \(P_0\) be their monic hull. The proper clock indicators lie in \(F_{2m-1}^Q\) for \(m\ge2\): the scalar evaluations \(J(P_0 q)\), \(\deg q\le m-2\), are pure there since the numerical primitive input vanishes. They span all proper coordinates, as a primitive vanishing at all \(m\) clocks has \(m\) double roots in degree at most \(2m-1\). For \(m=1\) there are no proper indicators.

For \(m\le4\), \(F_8^Q\) therefore contains the part of \(E_6^Q\) vanishing at the origin. Its rank is at most \(\dim E_6^Q-1\) by (2), since \(L\mathbf1=0\). Thus equality holds, \(E_8^Q=E_6^Q\), and this space is \(A,C\)-invariant. For \(m\le3\), the same argument at \(F_6^Q=LE_4^Q\) gives \(E_6^Q=E_4^Q\). Its products are paid in \(E_8^Q\), making it an algebra, impossible.

So \(m\ge4\), whence \(\beta\ne0\) by the nonzero cubic scalar model vanishing before \(k\) if \(\beta=0\). Rescale \(u=h-H(c)\) with \(H(0)=0,\ 0\ne H\in\mathcal P_3\). Thus \(h=H(c)\) on \(Q\). If \(h\) has only one support clock globally, then \(m=4\), since \(H\) would otherwise have at least four roots. Here is the argument for this local case.

Write \(F_4=\operatorname{span}(h,v)\); the forward detector in §3 gives \(F_5=F_4+CF_4\). On \(Q\) all clock functions already belong to \(E_4^Q\). If \(v\) varies within at most one clock, \(Cv\) is a multiple of \(v\) modulo clock functions, so \(E_5^Q=E_4^Q\). This makes \(E_4^Q\) invariant under \(A,C\), hence \(F_6^Q=LE_4^Q\subset E_4^Q\). Again \(E_6^Q=E_4^Q\) is an algebra. If \(v\) varies within at least two clocks, \(\dim E_4^Q\le5\), so \(\dim F_6^Q\le4\). The latter contains two independent clock functions \(h\) and \(JP_0\): if \(JP_0\) vanished at both proper clocks outside the support of \(h\), it would have three double roots including the origin in degree five. Hence \(E_6^Q\) modulo clock functions has dimension at most two. Its \(C\)-invariance splits that quotient over the clocks, so there are exactly two varying blocks, each one-dimensional modulo constants and generated there by \(v\). As \(v^2\in E_8^Q=E_6^Q\), each block is closed under multiplication. The whole space is an algebra, again impossible.

Finally suppose \(h\) has at least two support clocks globally. Then \(F_4=h\mathcal P_1(C)\), \(F_5=h\mathcal P_2(C)\) by the forward detector. For \(m\le5\), \(E_5^Q\) consists of clock functions and \(E_4^Q\) already contains all of them. This is an \(A\)-stable algebra, impossible.

For \(m\ge6\), the full prefix has \(Au=hR(C)-(JH)(c)\), \(\deg R\le1\), because \(Ah\) and the scalar primitive discrepancy are in \(F_4^P\). Its vanishing on \(Q\) implies the polynomial identity \(JH=RH\) by at least six labels in degree at most four. Comparing lowest powers gives \(R(0)=0\), then coefficient comparison gives \(H=\xi x^a,\ R=x/(a+1)\) with \(\xi\ne0\). Consequently \(Au=R(C)u\) and the zero diagonal at \(k\) forces \(c_k=0\).

The four columns \(h\mathcal P_3(C)\) are independent on the at least five proper clocks of \(Q\). They and \(h^2\) belong to \(F_6\). If independent together, they span \(F_6\), making \(E_6^Q\) clock-constant, excluded in §4. Otherwise \(h^2=hS(C)\) with \(\deg S\le3\). The proper clocks of \(Q\) have \(h=H(c)\ne0\), so \(S=H\) identically. At \(c_k=0\) this forces \(h_k=0\), contradicting \(u_k\ne0\).

This completes the exclusion within the stated chart.
