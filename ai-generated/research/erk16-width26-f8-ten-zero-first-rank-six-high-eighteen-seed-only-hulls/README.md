# The remaining seed-only eighteen-site clock hulls

In the [saturated high-label seed-only eighteen-site chart](../erk16-width26-f8-ten-zero-first-rank-six-high-eighteen-seed-only-saturation/README.md), an original real strictly explicit 26-stage order-sixteen tableau has \(f_8=10\), zero first reverse seed, actual \(\dim L_6=6\), at least fifteen distinct numerical quadratic-seed labels on eighteen physical seed sites, and seed-supported \(P=E_8^\perp\). Use the notation of that proof: \(h,z\) count individually live and silent offseed sites, \(\mathcal Q\) is the uniform degree-at-most-five \(F_5\) seed trace, \(q=\dim\mathcal Q\), and \(J\) is its monic cyclic generator.

This proof narrows the remaining possibilities to the following:
* **Lower capacity \(q=h-4\).** The \(h\) live offseed clocks are all distinct and, with their hull \(H\), the monic \(G=JH/[X(X-1)]\) has degree eight. Either \(q=1\), \(\deg J=5\), and \(F_3\) is two-dimensional and entirely carried by the three silent offseed axes, or \(q=2\), \(\deg J=4\), and the literal origin is live offseed.
* **Upper capacity \(q=h-3\).** Only the already isolated \(q=2\) localized case can remain. Its actual \(F_3\) has rank two and is contained in an explicit invariant three-dimensional subspace of \(F_4\) described below.

The proof does not assume \(f_3=3\): the paid facts are \(2\le f_3\le3\) and \(f_4=4\). No unconditional stage-bound change follows.

## 1. Earn the original clock hull and the left primitive

Use the prior saturation proof for the lower capacity \(q=h-4\): \(z=4-q\), \(1\le q\le4\), the actual \(F_5\) seed-zero kernel is the whole silent offseed axis space \(S\), and both true polynomial mark increments are one. Thus \(\mathcal Q=J\mathbb R[X]_{\le q-1}\), with \(\deg J\le6-q\), the uniform powers through \(JX^q\) belong to true \(F_6\) seed traces, and through \(JX^{q+1}\) to true \(F_7\) seed traces. The earliest literal origin cannot be silent offseed, because its pure values are zero. The terminal is uniquely *physical* last and individually live at clock one, but initially another offseed live site at the same numerical clock is permitted.

There are at least \(h-2\) positive weighted evaluations away from clock one, by the endpoint Gram of rank \(h-2=q+2\). Thus the distinct living offseed abscissae number \(h-1\) or \(h\); let \(H\) be the monic hull of these distinct clocks. Its true terminal factor is \(X-1\). If the origin is onseed then \(J(0)=0\) by the pure anchor, otherwise the literal origin is live offseed and \(H(0)=0\). Thus \(G=JH/[X(X-1)]\) is a polynomial.

The true ordinary fit of \(J\) and its \(q+1\) paid clock marks gives a seed fit polynomial of degree at most \(5-q\) in the polynomial/divided cases (signed moments through fourteen) and \(4-q\) in the localized case (signed moments through thirteen and the extra has zero scalar moments of every degree). It follows that
\[
                         \int_0^1 J(X) H(X) R(X)\,dX=0
\]
for all \(\deg R\le 6\) if \(\deg H=h-1\), and for all \(\deg R\le5\) if \(\deg H=h\). In the first case the ordinary degree is at most \((6-q)+(q+3)+6=15\), and in the second at most \((6-q)+(q+4)+5=15\). The corresponding paid signed degrees are \(14\) or \(13\) in both cases. The offseed sum vanishes by \(H\). Write \(K_j\) for the monic degree-\(j\) orthogonal polynomial for \(X(1-X)\) on \([0,1]\). If \(\deg H=h-1\) the positive self-test gives \(G=K_7\), so \(JH\) is the fixed nine-point Lobatto hull. If \(\deg H=h\), the possible degrees of \(G\) are six, seven and eight, and the first two possibilities are \(K_6\) and \(K_7+\eta K_6\), respectively.

Let \(a\) be the first physical nonzero live offseed clock. For every \(1\le j\le q\) the polynomial \(Q=X^jJ\) has an actual uniform \(F_6\) seed realization of degree at most six. Its \(A\)-advance is in \(F_7\) and zero at live offseed rows. The same is true of the advances of the silent axes in \(S\subset F_5\). Thus the true seed contribution of \(Q(\mathbf c)\) is zero at row \(a\). All earlier live offseed clocks are zero, killed by \(X^j\). The paid degree-six forward discrepancy gives
\[
                              \int_0^a X^jJ(X)\,dX=0 .
\]
For a seed origin, or if \(J(0)=0\) for any other reason, the same equation holds for \(j=0\). These implications are on the original physical row, and do not presume that a nonzero moving-grid clock is positive.

If there is a duplicate live offseed clock, \(JH\) is the fixed nine-point Lobatto hull. The possible \(a\) is a proper internal clock or an earlier living copy of clock one. The first possibility is excluded by the cited exact proper-clock left test (degrees two through five). The second is excluded by the attached \(28,56,70,56\) dyadic checks of \(\int_0^1 XJ\) over all nonunit complements of the respective degrees. If all live offseed clocks are distinct and \(G=K_6\), then \(JH\) is the fixed eight-point Lobatto hull and \(a\) is proper. Here \(\deg J=4-q\) ranges from zero to three; the attached \(6,36,90,120\) exact dyadic checks exclude it. For this eight-point grid the six internal roots, after \(u=2X-1\), are the roots of \(3003u^6-3465u^4+945u^2-35\), obtained by differentiating the degree-seven Legendre polynomial. Integration by parts gives the required orthogonality of that derivative.

## 2. Reduction in rank \(q\ge2\)

If \(q=4\), then \(\deg J\le2\), so the paid left moments for \(1\le j\le4\), after scaling \(X=at\), contain the positive self-test of \(J(at)\) for weight \(t\) on \([0,1]\). This contradiction uses \(a\ne0\), not the sign of \(a\). If \(q=3\), the same argument excludes \(\deg J\le2\). A seed origin gives also \(j=0\), whose unweighted self-test excludes \(\deg J=3\). The only possible \(q=3\) shape is living offseed origin and \(\deg J=3\). If \(q=2\) with seed origin, write \(J=XJ_0\). The left equations \(j=0,1,2\) become the three weighted moments of \(J_0(at)\) for weight \(t\); hence \(\deg J_0=3\) is necessary. These last two shapes share the same scaled monic cubic factor
\[
                     J_a=X^3-\frac{12a}{7}X^2+\frac{6a^2}{7}X-\frac{4a^3}{35}.
\]
It is forced by the three weighted moments and uniqueness in the positive Gram. In the \(q=3\) offseed case \(J_a=J\); in the \(q=2\) seed case \(J=XJ_a\).

In both shapes \(G\) has degree eight and is divisible by \(J_a(X)(X-a)\): the origin factor removed in \(G\) comes from \(H\) or \(J\) respectively, and \(H\) contains the nonzero physical \(a\ne1\). This divisibility counts multiplicity if \(a\) is also a seed root. The remaining monic quartic provides a nonzero column in the kernel of the six-by-five matrix with entries
\[
       \int_0^1 X^{i+j+1}(1-X)J_a(X)(X-a)\,dX,\quad
                           0\le i\le5,\quad 0\le j\le4.
\]
The exact rational replay computes two degree-twenty maximal minors with gcd one in \(\mathbb Q[a]\), ruling this out.

For \(q=2\) with living offseed origin, \(\deg J=3\) would give \(G=K_7+\eta K_6\). Set \(T=X/a\). The left equations force the scaled monic cubic
\[
        J(aT)/a^3=T^3+uT^2-\frac65(u+1)T+\frac3{10}u+\frac25
\]
for some real \(u\). Since \(a\) is a root of \(G\) and \(K_6,K_7\) are coprime, \(K_6(a)\ne0\). The scaled cubic must divide
\[
             K_7(aT)K_6(a)-K_6(aT)K_7(a)
\]
as a polynomial in \(T\). The replay forms its three remainder coefficients and divides only by nonzero rational constants and powers of the nonzero \(a\). Two exact pairwise resultants in \(u\) have degrees \(120,115\) in \(a\) and monic gcd \(a^{25}K_6(a)^5\), which does not vanish on this branch. A common finite \(u\) requires both original Sylvester determinants to vanish even if a leading \(u\)-coefficient degenerates. Thus only \(q=2\), living offseed origin, \(\deg J=4\) remains for \(q\ge2\).

One additional constraint in that residual is actual at the next nonzero living offseed row, with clock \(b\): use \(Q=X(X-a)J\) of degree six, whose earlier live offseed values at \(0,a\) are zero. The same true \(F_6,F_7\) argument forces \(\int_0^b X(X-a)J=0\). This is necessary, not an exclusion of the residual.

## 3. Rank \(q=1\): earn a reflected test and the true third grade

Now \(z=3\), \(h=5\), \(S\subset F_5\) has rank three, and the seed trace of \(F_4\) has rank one. In fact, if \(P=D_7\), the quadratic fit of an \(F_4\) vector and its true mark in \(F_5\) give uniform degree at most five, hence only the line \(J\). Otherwise \(P\cap D_7=D_6\); a uniform \(F_4\) trace must have degree at most four by the same actual mark. If such a trace were nonzero it would be proportional to \(J\), and its first mark in \(F_5\) would give a second independent uniform trace of degree at most five, contradicting \(q=1\). So in this case \(F_4\) has no nonzero uniform trace and has at most one nonuniform trace direction. Since \(f_4=4\) and the silent kernel has capacity three, in all cases the kernel of \(F_4\) is all of \(S\).

If \(F_3\) has nonzero seed trace, its actual clock advance into \(F_4\) makes the rank-one seed trace of \(F_4\) invariant. Since \(S\) is fully available in \(F_4\), and all live offseed \(F_4\) reads vanish, \(F_4\) would be invariant. The actual outgoing gain at least two into \(F_5\), using degree-four primitive discrepancies, is impossible. So \(F_3\subseteq S\). If \(f_3=3\) then \(F_3=S\) is invariant and its degree-three outgoing gain into \(F_4\) likewise contradicts \(f_4=4\). Thus \(f_3=2\).

The reflected right equation requires a separate fit. In the polynomial case \(J\) is realized in \(F_4\), and its three true marks through \(F_7\) give \(\mathbf b\odot J(\mathbf c)=\mathbf d P_0(\mathbf c)\) on seed, \(\deg P_0\le3\). In the other cases choose an actual nonuniform \(\mathbf w\in F_4\). The true \((C-\xi I)\mathbf w\in F_5\) has uniform seed trace in the \(J\) line. It is nonzero there: otherwise \((C-\xi I)\mathbf w\in S\subset F_4\), making \(F_4=S+\mathbb R\mathbf w\) invariant and again contradicting its outgoing gain. Its ordinary fit, and those of the next two true marks, lie in \(P\cap D_7=D_6\): each is \((C-\xi I)\) applied to an actual ordinary fit from \(P\), and belongs to \(P\) by its grade at most seven. Thus the same degree-at-most-three \(\mathbf d\)-fit for \(J\) holds. At the physical penultimate living offseed clock \(b\), test \(Q=(1-X)J\) in the true reflected primitive (degree at most six). Its seed contribution is \(N[\mathbf d(1-\mathbf c)P_0(\mathbf c)]\), zero offseed because \(ND_5\subset D_6\). The only later living offseed term is the true terminal at one; it is killed. Since the penultimate weight is nonzero, \(\int_b^1(1-X)J=0\).

If \(\deg J=4\), then \(G=K_7+\eta K_6\). With living offseed origin, both \(a,b\) are among the roots of \(G\) outside the chosen quartic \(J\), interpreted as distinct indices from those of \(J\) if roots coincide. Use the symmetric norms of the normalized left \(\int_0^a XJ/a^2\) and right \(\int_b^1 (1-X)J/(1-b)^2\). With seed origin instead write \(J=XJ_0\), \(\deg J_0=3\); use the norms of the normalized two left primitives with inputs \(XJ_0,X^2J_0\) and their normalized sum. Both situations are impossible by the exact modular replay (below). Therefore only \(\deg J=5\), \(G\) of degree eight, remains at \(q=1\). Its rank-two \(F_3\) and paid right primitive need not remove that two-parameter hull.

## 4. The separate localized upper capacity

This section assumes the only upper-capacity case left by the preceding saturation packet: \(q=h-3=2\), living literal offseed origin, fixed nine-point Lobatto, \(J\) quartic, \(P=D_6+\mathbb R\mathbf h_{\rm loc}\) with the extra localized at a numerical seed clock \(\xi\), and a nonzero localized coefficient \(\beta\) in the ordinary fit of \(J\). Its actual rank-two silent kernel \(K\) is invariant. The actual \(F_4\) is \(K+\operatorname{span}(\mathbf u,\mathbf w)\) with \(\mathbf u\) realizing \(J\) and \(\mathbf w\) a nonuniform seed direction. Indeed the \(F_4\) seed kernel is at most two, the uniform trace cap is four by its true \(C\)-mark in \(P\cap D_7=D_6\), and the nonuniform quotient is at most one.

The actual \((C-\xi I)\mathbf w\in F_5\) has uniform trace \(Jp_1\), \(\deg p_1\le1\), by the localized quadratic fit, and its ordinary fit belongs to \(D_6\) for the same actual mark applied to \(\mathbf b\odot\mathbf w\). The ordinary extra coefficient of \(Jp_1\) is \(\beta p_1(\xi)\), since \(\mathbf h_{\rm loc}\) is a clock eigenvector and the polynomial summand is in \(D_7\). Thus \(p_1=t(X-\xi)\) (including \(t=0\)). Put \(\mathbf v=\mathbf w-t\mathbf u\). Then \((C-\xi I)\mathbf v\in K\) by its actual seed-zero \(F_5\) membership. Consequently \(S'=K+\mathbb R\mathbf v\) is a true invariant rank-three subspace of \(F_4\). If \(F_3\) had a nonzero image in \(F_4/S'\), its true \(C\)-mark would force \(C\mathbf u\in F_4\). But its uniform seed trace \(XJ\) has degree five, beyond the paid \(F_4\) uniform cap. Therefore \(F_3\subseteq S'\). If \(f_3=3\), equality and the genuine degree-three gain of at least two contradict \(f_4=4\). Hence \(f_3=2\) is necessary, and this upper residue is not otherwise excluded.

## 5. Exact modular scope

The dyadic replay is on genuine fixed Lobatto roots using disjoint rational root brackets. Both other eliminations in Section 2 are over the rationals, with no characteristic specialization.

In Section 3 the normalized factors are polynomials in the distinguished root and the other selected roots: \(\sum J_i a^i/(i+2)\), \(\sum J_i a^i/(i+3)\), and \(\int_0^1(1-t)J(b+(1-b)t)\,dt\). The actual normalizing denominators \(a^2,a^3,(1-b)^2\) are nonzero. A norm takes their symmetric product over a distinguished root and \(d\) other selected roots from the remaining six, with \(d=4\) (living offseed) or \(3\) (seed). Their coefficients are integral at 4001 by the polynomial symmetric-function identity and the monic coefficients of \(K_7+\eta K_6\). As \(|\eta|\to\infty\) in the complex plane, six roots stay bounded near the simple roots of \(K_6\) and one grows at most linearly by the root sum. A normalized factor grows at most like \(|\eta|^d\) if the distinguished root diverges, at most linearly if one selected \(J\)-root diverges, and not at all otherwise. Thus the total degree is at most \(d\binom6d+6\binom5{d-1}=2d\binom6d=120\). Each norm reaches that exact degree in the 4001 interpolation; the corresponding pair and triple gcds are one. By the monic Gauss lemma at 4001, a positive-degree common characteristic-zero factor would retain positive degree after reduction, contradicting the gcd. Symmetric norm identities include repeated-root specializations; interpolation merely skips them for the finite-field evaluation.

The only earlier rank gain used here is the original paid ordered forward Hermite gain at degrees three and four. An invariant pure subspace has zero ordinary weighted sum on each numerical block, by actual clock projectors. Scalar quadrature gives at least eight distinct nonzero clocks with nonzero ordinary pools, by testing \(X\) times the square of a hull of at most seven clocks (degree at most fifteen). The gain at least two is therefore available. No extra pure lower \(f_3\ge3\), total support exclusion, or end-to-end Lean proof is asserted.
