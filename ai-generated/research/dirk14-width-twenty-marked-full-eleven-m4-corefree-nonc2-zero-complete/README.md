# M4-double core-free: non-C(2) zero numerical pools are impossible

**Scoped theorem.** No original real ordinary lower-triangular width-twenty order-fourteen tableau in the rank tuple
\[
                 (e_6,e_7,e_8,e_9,e_{10},e_{11})=(13,15,16,17,19,20)
\]
has zero maximal reverse invariant core, zero numerical \(q\)-pools and failure of \(C(2)\).

Together with the [complete C(2) zero-pool theorem](../dirk14-width-twenty-marked-full-eleven-m4-corefree-eight-zero-c2-complete/README.md), this excludes every zero-numerical-pool case of the specified reverse-core-free M4-double tuple. The point of the new proof is that full grade-five refund is forced by the non-\(C(2)\) rank count. Its affine primitive law produces a genuine zero numerical row at clock zero, even though the original tableau need not have a zero first row. This pays the correct quadratic grade-six law in both possible grade-seven allocations. The existing full-affine obstruction then transfers without assuming the original first row or a fixed Lobatto mesh. Live numerical pools, nonzero reverse cores and different rank tuples remain separate.

## 1. Rank four of the actual forward invariant part

Use the [M4-double common flag](../dirk14-width-twenty-marked-full-eleven-m4-corefree-low-products-nine-zero-regular-singleton/README.md), §§1,3. Grades are tree order minus one. It gives
\[
 \begin{gathered}
 c_s=1,\quad b_s\ne0,\quad Ae_s=0,\quad
 M_j=q\mathcal P_{j-2}(C)\ (4\le j\le6),\quad
 M_3=\mathbb R qL(C),\quad M_7^0=q\mathcal P_5(C),\\
 0\ne L\in\mathcal P_1,\qquad q\perp E_9+CE_9+C^2E_9,\\
 q\odot f=qR_3(C),\quad b\odot f\in\mathbb R qL(C)
                                 \quad(f\in F_3),\\
 qL(C)\odot f=qP_5(C),\quad b\odot f=qT_2(C)
                                 \quad(f\in F_4).
 \end{gathered}
\tag{1}
\]
Each indicated polynomial has degree at most its subscript. These are the actual lower products; in particular we do not assume a pointwise \(q F_4\) polynomial profile after dividing by a possible vanishing \(L\). The numerical signed moment budget through degree eleven is genuine in this rank tuple, not obtained from \(q\perp E_{11}\).

Let \(n\) be the number of distinct dirty labels (a physical dirt has \(q_i\ne0\)), \(k\) the count of literal joint-zero masks \(K=\operatorname{span}\{e_i:b_i=q_i=0\}\), and \(m\) the number of nonterminal weighted cleans (\(b_i\ne0,q_i=0\)). The common zero-pool projection gives \(8\le n\le9\), as every dirty label has at least two physical coordinates. Its nine-label case is already impossible, without assuming \(C(2)\). Thus \(n=8\).

At least seven numerical labels away from one have nonzero ordinary pooled weights, by the positive integral of \((1-x)\) times the squared hull of at most six supposed labels (test degree at most thirteen). Initially there are at most three nondirty nonterminal rows, so at least four distinct dirty labels have nonzero ordinary mass **on their dirty coordinates**. For a member \(f\in F_3\), (1) gives its uniform physical dirty value \(R_3(c_i)\) and makes the pooled corresponding \(b f\) zero at each dirty label (zero numerical \(q\)-pools). At each contributing dirty label \(R_3\) must vanish, hence \(R_3=0\) identically. The real ordinary product in (1) then makes all its weighted-clean values zero as well. Thus \(F_3\subset K\). Failure of \(C(2)\) supplies a nonzero quadratic defect and \(f_3\ge2\) by the true strict pure growth, so \(k\ge2\). Write the number of physical dirties as \(16+j\). The nineteen nonterminal slots give
\[
                                   k+m+j=3,\qquad k\ge2,\quad j\ge0.
\tag{2}
\]
In particular \(m\le1,\ j\le1\), and there are at least \(7-m\ge6\) distinct contributing dirty labels, at least five of which are physical pairs.

The common flag gives \(f_6=6\) and terminal-zero \(G_7=F_6+CF_6\) of rank seven, and \(E_7=\mathcal P_7(\mathbf c)+G_7\). This holds also when \(F_7=G_7+\mathbb R L_7(\mathbf c)\), the other true grade-seven allocation. Its actual unit gains give \(E_8=E_7+CE_7,\ E_9=E_8+CE_8\). Let \(U\) be the maximal clock-invariant part of \(F_6\), of rank \(z\). The exact local characterization in §1 of the common flag is
\[
 U=K+\sum_{\xi} \{v:\operatorname{supp}v
             \subset\{i:c_i=\xi,\ q_i\ne0,\ b_i=0\},\ q^{\mathsf T}v=0\}.
\tag{3}
\]
It does not require \(C(2)\). In particular \(b\) kills all of \(U\) pointwise, and each local \(q\)-pairing with \(U\) is zero. The literal \(K\subset F_6\) was paid by the actual annihilator of \(M_7^0\) and \((1-x)\)-weighted scalar Gram.

At a fibre of size \(d_\xi\ge2\), if any dirty coordinate has nonzero ordinary weight, its contribution to the nonliteral rank in (3) is at most \(d_\xi-2\); if all ordinary weights are zero, that contribution is \(d_\xi-1\). At least \(7-m\) fibres are of the former type by the contributing-label count above. Summing \(d_\xi-2\) over eight fibres gives \(j\); at most \(8-(7-m)=1+m\) extra invariant directions are possible. Thus \(z\le k+j+1+m=4\) by (2).

For the converse use the symmetric one-exit compression of \(C\) on the actual \(F_6\), whose clock gain to \(G_7\) is exactly one. The elementary argument of the common flag gives
\[
                     F_6=U+h\mathcal P_{5-z},\qquad
                     G_7=U+h\mathcal P_{6-z}.
\tag{4}
\]
The compression uses only symmetry of the real diagonal clock, maximality of its invariant part and the one-dimensional exit: the exit functional's dual is cyclic on the orthogonal complement to the invariant subspace, and choosing its last orthogonal vector gives (4). It does not require the literal first origin or exclusion of the alternative \(F_7/G_7\) scalar line. In particular the true \(E_9+CE_9+C^2E_9\) contains \(h\mathcal P_{10-z}\).

At each dirty fibre \(\xi\) the local sum \(Q_\xi=\sum_{i:c_i=\xi}q_i h_i\) is nonzero. Otherwise the localized nonzero \(q\)-row at that clock kills the scalar space by the assumed zero pool, \(U\) by (3), and every head power in (4). It would annihilate \(E_7\), hence belong to \(M_6=q\mathcal P_4\). But localization there would make its multiplier vanish at the other seven distinct dirty labels, impossible for degree at most four. All eight \(Q_\xi\) are therefore nonzero. The true bank in (1) kills their numerical moments through degree \(10-z\). By Vandermonde on eight labels this requires \(10-z\le6\), hence \(z\ge4\).

We have earned \(z=4,\ F_6=U+h\mathcal P_1,\ G_7=U+h\mathcal P_2\) in **both** grade-seven allocations.

## 2. The full grade-five refund is forced

For every true \(f\in F_4\), multiply its pooled ordinary product in (1) by \(L(\xi)\) at a contributing dirty label. Using the undivided physical \(Lf=P_5\), the result is \(P_5(\xi)\sum_{\,\mathrm{dirty}\ i:c_i=\xi}b_i=0\). There are at least six such labels, so \(P_5=0\). Thus \(f\) is supported on the literal masks and possibly a single actual dirty pole \(\rho\) of \(L\). The weighted-clean values are zero by \(bf=qT_2\). If a pole is present, then at all seven other dirty labels \(f=0\) makes \(T_2=0\), hence \(T_2\) is identically zero. The original \(q\cdot f=0\) also gives local \(q\)-sum zero at the remaining pole. By (3) this places every such \(f\) in \(U\). This argument never divides by \(L(\rho)\).

By strict growth \(3\le f_4\le4,\ 4\le f_5\le5\). An invariant \(F_4\) forces \(f_5\ge f_4+2\): for completeness project causally along \(F_4\), which kills ordinary weights by (3), and select the first two distinct nonzero base-live labels \(a,b\). They exist by preserved exact scalar quadrature. For scalar inputs \(x(x-a)(x-b)\mathcal P_1\) of degree at most four the numerical input and its image vanish through the second debut (including origin, repeats and any zero-base rows). The two primitive values have rank two, since a common kernel would give a degree-at-most-five primitive with double roots at \(0,a,b\). The scalar primitive error outside \(F_4\) lies in the projected \(F_5\) because \(AF_4\subset F_5\), so its rank is at least two, proving the gain. This uses no original anchor. Therefore \(f_4\ne4\), since \(F_4=U\) then invariant would imply \(f_5\ge6\).

Consequently \(f_4=3\). If \(f_5=4\) the preceding gain test makes \(F_4\) noninvariant, so \(F_5=F_4+CF_4=U\). If \(f_5=5\), use the following true pooled functional. For \(f\in F_5\), the eight pooled numbers \([qf]_\xi\) annihilate scalar degrees zero through six: the first four shifts cost true grade at most nine, and the two further clock shifts are paid by (1). Their nullspace has dimension one, giving
\[
                          [q f]_\xi=\Psi(f)/V'(\xi),
\]
where \(V\) is the monic eight-label hull. If \(\Psi(f)=0\), at each dirty pair the opposite nonzero \(q\)-weights make the two physical \(f\)-values equal. At each of the at least five contributing physical pairs their common value is zero by the pooled ordinary product, since the true \(bf\in M_5=q\mathcal P_3\). Hence that ordinary-product multiplier vanishes at at least five distinct labels and is identically zero. So \(bf=0\) everywhere, and all local \(q f\)-pools are zero. Formula (3) gives \(f\in U\), even at a possible triple. Conversely every \(f\in U\cap F_5\) has \(\Psi(f)=0\) by its local \(q\)-pairings. Thus \(\ker\Psi=F_5\cap U\), and \(f_5=5,z=4\) force \(U\subset F_5\).

In both cases the entire genuine invariant subspace has now been refunded at grade five.

## 3. A forced numerical zero row removes the extra grade-seven scalar line

Use the actual clock-local causal elimination along \(U\), with earliest pivots, projection \(\pi\), coordinate insertion \(E\), omitted projection \(Q=I-E\pi\), numerical matrix \(T=\pi AE\), \(\beta=\pi\mathbf1,\ g=\pi h\). This is an actual lower-triangular numerical projection, not an assertion of RK order for a smaller method. Since \(U\) is pointwise ordinary-zero, the original exact scalar moments transfer with \(bE\) and the retained scalar base \(\beta\). Positive quadrature supplies at least five distinct nonzero base-live labels.

The local \(E_7\) trace is full at every clock: an annihilating localized covector would be in \(M_6=q\mathcal P_4\) and vanish at the other at least seven dirty labels. Its projected local trace is spanned by \(\beta,g\) from (4) and the scalar space. Thus every retained row of zero base has nonzero head, and any two retained nonzero-base peers have different normalized heads. Normalize each nonzero base to one by actual diagonal similarity, preserving all clocks, causality and moment identities.

We have full grade-five and grade-six numerical primitive laws
\[
 \begin{aligned}
 T(\beta p)-\beta Jp&\in g\mathcal P_1&&(\deg p\le5),\\
 T(\beta p)-\beta Jp&\in g\mathcal P_2+\delta\,\mathbb R\beta L_7
                                           &&(\deg p\le6),\\
 Tg,\ T(Cg)&\in g\mathcal P_2+\delta\,\mathbb R\beta L_7 ,
 \end{aligned}
\tag{5}
\]
where \(Jp(x)=\int_0^x p(t)\,dt\), \(\delta=0\) for \(F_7=G_7\), and \(\delta=1\) for \(F_7=G_7+\mathbb R L_7(\mathbf c)\). The omitted components under \(Q\) lie in \(U\subset F_5\) and advance inside \(F_6\), so there is no cut in the first law. The second and marked laws in (5) use the true grade-six lifts and their actual \(F_7\) advances; the extra scalar line is explicitly retained for now.

Let \(t_1,t_2,t_3\) be the first three distinct nonzero base-live labels in actual retained order, and \(V_3=\prod_{i=1}^3(x-t_i)\). Consider the entire prefix through the third. If there were no base-live zero in this prefix, inputs \(\beta V_3 p\) for \(p\in\mathcal P_2\) would vanish there, including any zero-base or repeated rows. The three independent primitive values at \(t_1,t_2,t_3\) then lie in the affine head band of (5), of rank at most two. Independence follows because any kernel primitive has degree at most six with its origin root and double roots at the three distinct nonzero clocks, seven roots counted with multiplicity. Contradiction. Therefore a base-live zero occurs before the third debut.

Now use instead \(\beta xV_3 p,\ p\in\mathcal P_1\). Its inputs and actual outputs vanish throughout exactly the same prefix, irrespective of an origin's position. The three scalar primitive values have rank two, by the four double-root test in degree at most six. In (5) all these degree-five errors have an affine head multiplier. A zero-base residual anywhere in the prefix would force each such multiplier to vanish at its label (because the retained head is nonzero there); a repeated base-live label would likewise force each multiplier to vanish there by subtracting the two equations with unequal heads after normalization. Either would leave primitive rank at most one. Finally, a base-live zero with nonzero head would force the multiplier to vanish at zero itself, again impossible. Hence before the third debut there is precisely one base-live zero, of zero head, and no zero-base residual or repeated base-live label in the prefix through that debut.

At this actual numerical origin row its own head vanishes and its scalar base is one. The first law of (5) therefore makes its row exact on every scalar polynomial of degree at most five, with zero primitive value at zero. There are at most two earlier proper rows, distinct and nonzero-base, and no other retained predecessors. Together with its own zero clock they form distinct labels. Vandermonde (already through degree two) forces every tap including its own diagonal to vanish. Thus this is a genuine zero **row of the numerical matrix** \(T\), not a presumed zero row of the original tableau.

Evaluate the second and third laws of (5) at that row. Each primitive output is zero there, and its head is zero, while \(\beta L_7(0)=-1\ne0\). Therefore the coefficient of the extra scalar line vanishes, for every such scalar or marked input, even when \(\delta=1\). The genuine full laws are now
\[
 T(\beta p)-\beta Jp\in g\mathcal P_1\ (\deg p\le5),\qquad
 T(\beta p)-\beta Jp\in g\mathcal P_2\ (\deg p\le6),\qquad
                        Tg,T(Cg)\in g\mathcal P_2 .
\tag{6}
\]
To use the earlier full-affine obstruction, move that numerical zero row to the first position by the same simultaneous permutation of rows, columns, clocks, bases and heads. This preserves lower triangularity: its entire row is zero and its column was zero at every earlier row by the original triangularity. All laws (6), preserved scalar moments and local rank properties are unchanged. Thus the numerical matrix has a literal first zero row at zero with base one and head zero, still at least five distinct nonzero base-live labels, and the full local trace spanned by \(\beta,g\).

These are exactly the premises of §3 of the [full-affine two-head obstruction with arbitrary interpositions](../dirk14-width-twenty-marked-full-eleven-m3-corefree-zero-pool-complete/README.md). That proof excludes (6) by the uninterrupted first-three primitive rank, causal fourth/fifth explicitness, and its final scalar/marked primitive comparison. Its extension treats any number of distinct zero-base residuals and base-live repeats, and uses neither \(C(2)\) of the original tableau nor a fixed rational grid once the numerical laws and origin are paid. The actual dimensions \(U\subset F_5\) instead of \(U=F_5\) have already paid precisely those same laws in (5). The resulting contradiction finishes the entire non-\(C(2)\) zero-pool chart.

## Replay and scope

All new steps are exact real rank, local pooled polynomial and actual causal numerical primitive arguments. The common low-product flag and full-affine primitive obstruction are directly pinned; the C(2) endpoint is pinned for the combined zero-pool dispatch. No new arithmetic implementation, Lean-native whole-tableau claim or unrestricted stage lower bound is asserted.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh        | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
