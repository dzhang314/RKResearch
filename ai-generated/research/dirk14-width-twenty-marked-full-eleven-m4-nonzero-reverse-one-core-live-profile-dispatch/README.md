# Full-eleven M4-double: one reverse core, visible quartic profiles and a saturated forward rank-one cell

**Scoped results.** Consider a real ordinary lower-triangular width-twenty order-fourteen tableau with original ranks
\[
                    (e_6,e_7,e_8,e_9,e_{10},e_{11})=(13,15,16,17,19,20)
\]
and reverse invariant rank one, with live numerical \(q\)-pools. Write \(U_r\) for the reverse invariant core, \(\tau\) for its local forward clock, \(d\) for the true reflected cubic, and \(z=\dim U_f\) for the forward invariant rank in \(F_6\).

* In the non-\(C(2)\) case, \(2\le z\le3\). In either stage-order case, a rank-four forward core cannot be fully contained in \(F_5\).
* When \(d\notin U_r\), the genuine quartic scalar profiles, defined below, have rank at most one and their kernel is contained in \(U_f\). There is **no** non-\(C(2)\) cell with at most one off-core weighted clean. If non-\(C(2)\) and \(z=2\), the actual ranks are \(f_4=3,f_5=4,U_f=F_3\).
* Under \(C(2)\), a nonzero quartic profile requires two off-core weighted cleans, at the literal origin and one proper Lobatto root \(r\), and \(\tau\) another distinct proper Lobatto root.
* For \(z=1\), whether \(d\in U_r\) or not, the ordinary pools form the eight-node Lobatto rule and \([qh]\)-pools have exactly ten labels and one barycentric weight line. The entire local trace dimension is exhausted by those eight ordinary directions, ten head directions, and the one forward invariant direction. Outside the core clock this gives literal singleton ordinary and head rows (plus the possible single mask).

These are necessary restrictions and explicitly scoped exclusions; the remaining one-core live-pool branches are not claimed closed.

## 1. Actual common flag, and a rank-four refund exclusion

Use the [nonzero reverse-core ingress](../dirk14-width-twenty-marked-full-eleven-m4-nonzero-reverse-ingress/README.md). Grades are rooted order minus one. The original terminal satisfies \(b_s\ne0,c_s=1,Ae_s=0,\ e_s\in E_7\setminus E_6\). The true reverse bands (written in forward indexing with \(C=\operatorname{diag}(c)\)) are
\[
 M_3=\mathbb Rd\subset U_r+\mathbb Rq,\quad
 M_j=U_r+q\mathcal P_{j-3}\ (4\le j\le6),\qquad
 M_7^0=U_r+q\mathcal P_4 .
\tag{1}
\]
Here \(M_j=\operatorname{Ann}E_{13-j}\), and the superscript denotes terminal-zero. The head \(q\) can be chosen Euclidean-orthogonal to \(U_r\). The actual core is clock-local, all its vectors sum to zero, and \(q,Cq\in M_4\) pay the signed scalar moments through degree ten. At least twelve distinct numerical \(q\)-pools are nonzero by Vandermonde. In particular at least eleven such labels differ from \(\tau\).

The same pure-rank proof as in the ingress gives
\[
 f_6=6,\quad G_7=F_6+CF_6,\quad\dim G_7=7,\quad
 F_7=G_7+\delta\,\mathbb R L_7(\mathbf c),\quad E_7=E_6+CE_6 ,
\]
where \(G_7,F_6\) are terminal-zero, \(\delta\in\{0,1\}\), and \(L_7\) is the shifted Legendre polynomial normalized at one. In particular \(E_7=\mathcal P_7(\mathbf c)+G_7\). From (1) each of \(M_6,M_5,M_4\) is noninvariant, by comparing the head degrees on at least twelve raw labels. Hence the two genuine unit gains give \(E_8=E_7+CE_7,\ E_9=E_8+CE_8\). One-exit compression of the real symmetric clock on \(F_6\), into \(G_7\), gives
\[
 F_6=U_f+h\mathcal P_{5-z},\quad G_7=U_f+h\mathcal P_{6-z},\quad
 F_j\subset U_f+h\mathcal P_{j-1-z}\quad(j\le6),
\tag{2}
\]
with \(h\) Euclidean-orthogonal to \(U_f\). The local characterization of the ingress is
\[
 w\in U_f\iff b\odot w\in U_r,\quad q^{\mathsf T}w=0,\quad w\perp U_r
\tag{3}
\]
for genuine clock-local terminal-zero columns. Each localization of a vector of \(U_f\) has zero ordinary weighted sum, and \(F_3\subset U_f\). In particular failure of \(C(2)\) implies \(z\ge f_3\ge2\).

The outgoing three-detector bound gives \(z\le4+\delta\). The \(z=5\) argument of §2 of the [previous non-\(C(2)\) rank dispatch](../dirk14-width-twenty-marked-full-eleven-m4-corefree-nonc2-live-rank-dispatch/README.md) applies to (2) without any assertion that \(U_f\) is pointwise ordinary-zero. Indeed causal clock-local projection \(\pi\) along \(U_f\) preserves scalar moments with the retained scalar base \(\beta=\pi\mathbf1\) and covector \(bE\) (where \(E\) reinserts zeros at omitted pivots), since every omitted vector is annihilated by \(b\). If \(z=5\), the degree-five primitive error is one-dimensional after at most one cut requiring the omitted part to lie in \(F_5\); this uses \(F_5\subset U_f,\ f_5\ge4\). If there is no base-live zero before the third distinct proper base-live debut, use the three-dimensional input family \(V_3\mathcal P_2\) on that cut, where \(V_3\) is the hull of those three clocks. Its primitive rank is at least two, by the origin root and three distinct double roots in degree at most six. If there is a base-live zero, instead use \(xV_3\mathcal P_2\) of degree at most six with full refund: the three independent primitive values cannot lie in \(g\mathcal P_1+\delta\,\mathbb R\beta L_7\) subject to the actual zero evaluation at that origin. Here \(g=\pi h\). This gives exactly the earlier rank-five contradiction, for the true numerical array.

Similarly any invariant \(F_4\) forces \(f_5\ge f_4+2\) by causal projection along it and the two independent primitive reads \(x(x-a)(x-b)\mathcal P_1\) through the first two distinct proper weighted debuts. If non-\(C(2)\) and \(z=4\), (2) gives \(F_4\subset U_f\) and \(f_4\in\{3,4\}\). The invariant gain excludes \(f_4=4\), so \(f_4=3\). If \(f_5=4\), that gain makes \(F_4\) noninvariant and \(F_5=F_4+CF_4=U_f\). If \(f_5=5\), (2) gives \(F_5=U_f+\mathbb Rh\). Thus in either case \(U_f\subset F_5\).

We now prove that every \(z=4,U_f\subset F_5\) case is impossible, with or without \(C(2)\). Project causally along \(U_f\); all scalar moments transfer for the preceding reason. The true omitted advance \(AU_f\subset F_6\) pays exactly
\[
 \begin{aligned}
 T(\beta p)-\beta Jp&\in g\mathcal P_1&&(\deg p\le5),\\
 T(\beta p)-\beta Jp&\in g\mathcal P_2+\delta\,\mathbb R\beta L_7
                                           &&(\deg p\le6),\\
 Tg,\ T(Cg)&\in g\mathcal P_2+\delta\,\mathbb R\beta L_7 .
 \end{aligned}
\tag{4}
\]
Although the original local \(E_7\)-trace is not necessarily full, retain at each clock the earliest linearly independent pairs \((\beta_i,g_i)\), reconstructing every omitted pair by earlier ones at that clock. If \(P\) selects and \(I_*\) reconstructs, \(P T I_*\) is triangular, and \(I_*P\) fixes all inputs and outputs in (4), including \(\beta L_7\). This is a causal numerical compression only; the scalar functional is now \(bE I_*\) and preserves all its scalar moments. Thus the retained local trace indeed has at most two independent pairs, and all scalar labels remain represented. Normalize the nonzero bases to one.

Section 3 of the [full-refund non-\(C(2)\) proof](../dirk14-width-twenty-marked-full-eleven-m4-corefree-nonc2-zero-complete/README.md) now applies verbatim to (4): the first three proper primitive detector \(V_3\mathcal P_2\) forces a base-live origin before the third debut, while \(xV_3\mathcal P_1\) excludes all residuals, unequal repeat pairs and nonzero origin heads in this prefix. The numerical origin row is zero by scalar Vandermonde, and its evaluation kills the possible extra \(L_7\)-line in every advance in (4). Moving this numerical zero row to first preserves triangularity. The [full-affine array impossibility](../dirk14-width-twenty-marked-full-eleven-m3-corefree-zero-pool-complete/README.md#3-the-invariant-full-affine-projection) uses precisely those scalar and marked laws, independent local pairs, actual numerical first zero, and enough distinct base-live labels. It handles any number of interposed residual labels, hence contradicts the projected array. No local rank statement for the original \(U_r\)-fibre was needed. This excludes \(z=4,U_f\subset F_5\) and proves the stated non-\(C(2)\) rank bound.

## 2. Off-core weighted cleans have the true scalar cardinals

Call a nonterminal raw row an off-core weighted clean if \(c_i\ne\tau,\ q_i=0,\ b_i\ne0\). For every \(F_6\) vector its ordinary product belongs to \(M_6\), so it vanishes at such a clean by (1); \(G_7\) does too. Its axis \(e_i\) annihilates \(M_7^0\). Hence
\[
 e_i=H_i(\mathbf c)+f_i+\lambda_i e_s,\quad \deg H_i\le6,\quad f_i\in F_6,
 \qquad H_i(x)=b_i(1-c_i)K_6^{[1-x]}(c_i,x),
\tag{5}
\]
where the last equality follows by the genuine scalar pairing with \(b(1-c)\mathcal P_6(c)\), and \(K_6^{[1-x]}\) is the reproducing kernel for weight \(1-x\). In particular \(H_i(c_i)=1\), all these clocks differ from one, and are pairwise distinct.

The terminal scalar profile \(H_s\) of \(e_s\in\mathcal P_7(\mathbf c)+G_7\) satisfies \(H_s(1)=1,\ H_s\perp\mathcal P_5\) under \((1-x)dx\), and vanishes at these cleans. Its pencil is the same two-dimensional consecutive orthogonal-polynomial pencil of (5). Its roots are simple, and \(H_i=H_s/[(x-c_i)H_s'(c_i)]\), by the weighted reproducing identity. Since the terminal column is zero, the true clean-column entries are
\[
                      A_{ij}=JH_j(c_i)+\delta\,a_j L_7(c_i)
\tag{6}
\]
at these cleans. The proof in §1 of the previous rank dispatch and §3 of the [non-\(C(2)\) clean-pencil proof](../dirk14-width-twenty-marked-full-eleven-m3-corefree-nonc2-complete/README.md) needs precisely (5)–(6): there are at most two such cleans when \(\delta=0\), at most three when \(\delta=1\), and three requires the degree-seven moving pencil with the checked degree-120 residual at the actual latest clean. Nothing in those cardinal arithmetic hypotheses requires the reverse invariant core to be zero.

Under \(C(2)\), the literal forward origin is a zero row at zero. It gives \(\delta=0\), \(H_s=xD,\ D=L_7'/56\); every off-core clean not that origin has \(H_i(0)=0\), hence its label is one of the six proper roots of \(D\). The [fixed ordered proper Lobatto-cardinal test](../dirk14-width-twenty-marked-live-q-label-cap/README.md#2-with-c2-fixed-proper-clean-pairs-and-the-same-terminal-guard) excludes two proper cleans by (6). Thus there are at most two off-core cleans, at most one proper, and two requires the literal origin.

## 3. The exceptional-clock contrast when the cubic is visible

Assume \(d=\lambda q+u_d,\ u_d\in U_r,\ \lambda\ne0\). This representation follows from \(M_3\subset U_r+\mathbb Rq\), not from an assumed polynomial profile of all pure data.

Call a genuine \(f\in F_6\) admissible if
\[
                  d\odot f\in M_7^0,\qquad b\odot f\in M_4 .
\tag{7}
\]
Every true \(F_4\) vector is admissible: \(d\) annihilates \(E_{10}\), and \(fE_6\subset E_{10}\), so \(d f\) annihilates \(E_6\) and is terminal-zero. The ordinary product is the true grade-four pairing. By (1), (7) gives unique polynomials \(P\in\mathcal P_4,\ T_1\in\mathcal P_1\), with
\[
                     f_i=P(c_i)\ (c_i\ne\tau,\ q_i\ne0),
               \qquad b\odot f=u_b+q T_1(C),\quad u_b\in U_r.
\tag{8}
\]
The first polynomial is the head coefficient of \(df\) divided by the nonzero \(\lambda\). Uniqueness follows from the at least eleven dirty numerical labels off \(\tau\); no division at an actual core value is claimed.

Let \(H\) be the distinct-root hull of \(\{1,\tau\}\) together with all off-core clean labels, and \(m=\deg H\). The contrast \(bP(C)-qT_1(C)\) is supported there, because on off-core dirties \(f=P\), on off-core ordinary-zero/zero-head rows the contrast is zero, and the terminal is included. Accordingly
\[
                   b(HP)(C)=q(HT_1)(C).
\]
Test with \(\mathcal P_{9-m}\). The ordinary degree is at most \(m+4+9-m=13\); the signed degree is at most \(m+1+9-m=10\), exactly the paid budgets. Thus \(HP\perp\mathcal P_{9-m}\) in ordinary integration. If \(m\le3\), its degree is at most seven and the orthogonality includes \(\mathcal P_6\); it is zero, since it vanishes at one whereas the only possible remaining \(L_7\)-line does not. Therefore \(P=0\).

Whenever \(P=0\), (8) makes \(f\) zero on every dirty row off \(\tau\); its ordinary product then has head polynomial zero on at least eleven labels, so \(T_1=0\). It vanishes at weighted off-core cleans as well. Every nonzero component away from \(\tau\) is therefore on joint-zero raw rows. The local \(q\)-pairings of \(f\) are zero at all off-core labels, hence at \(\tau\) too by the actual \(q\)-annihilation of \(E_9\). Its local \(U_r\)-pairing is zero by \(f\in F_6\subset E_7\), and its localized ordinary products lie in \(U_r\). Applying (3) fibre by fibre proves \(f\in U_f\). This proves the kernel assertion.

Under \(C(2)\), there can only be \(m=4\) if the two off-core cleans are zero and a proper root \(r\), and \(\tau\ne0,r,1\). Then the contrast orthogonality is precisely \((x-r)(x-\tau)P\perp\mathcal P_5\) under \(x(1-x)dx\). Its degree is at most six, so it is proportional to \(D\). Thus any nonzero profile requires \(\tau\) a distinct proper root of \(D\), and
\[
                         P\ \propto\ D/[(x-r)(x-\tau)] .
\tag{9}
\]
In particular this profile has rank at most one.

For non-\(C(2)\) with two off-core cleans \(a,b_*\), \(m=4\) still requires \(\tau\ne1\). The weighted contrast puts \((x-a)(x-b_*)(x-\tau)P\) in the degree-seven terminal pencil, and its required root at \(a\) restricts that pencil to \(\mathbb RH_s\). Hence any nonzero profile requires a further distinct root \(\tau\) of \(H_s\), and is proportional to \(H_s/[(x-a)(x-b_*)(x-\tau)]\).

With three off-core cleans, call their actual clocks \(a,b_*,t\) in physical forward order. The paid moving pencil has degree seven and its latest-clean residual at \(t\). Put \(P_*=H_s/[(x-a)(x-b_*)(x-t)]\), of degree four. If \(\tau=1\), the same weighted pencil argument gives \(P\propto P_*\). Otherwise \(m=5\); the polynomial \((x-a)(x-b_*)(x-t)(x-\tau)P\), of degree at most eight, is orthogonal to \(\mathcal P_4\) under \(1-x\). Divide by \(H_s\); the quotient is affine, and the remainder belongs to the span of the weighted orthogonal polynomials of degrees five and six. It vanishes at \(a,b_*,t\). No nonzero such remainder can have even two common roots with the degree-seven pencil member \(H_s\): by the consecutive three-term recurrence, the ratio of the degree-five to degree-six orthogonal polynomials is a fixed affine function at all roots of \(H_s\), with nonzero slope and nonvanishing denominator. Hence the remainder is zero, and
\[
                              (x-\tau)P=P_* A_1,\qquad \deg A_1\le1.
\tag{10}
\]
If \(\tau\) is not a root of \(H_s\), the affine \(A_1\) must be a multiple of \(x-\tau\), giving profile rank at most one. If it is a distinct root, the possible remaining rank is at most two; we exclude every nonzero \(P\) with \(P(1)=0\) to obtain rank at most one.

For this exclusion, including \(\tau=1\) with any nonzero \(P\propto P_*\), the actual contrast
\[
             \theta=(C-\tau I)\big(b\odot P(\mathbf c)
                                -\lambda^{-1}d\odot T_1(\mathbf c)\big)
\]
is terminal-zero, supported only on the three off-core weighted cleans, and has scalar polynomial proportional to \((1-x)P_*\) by (10) or the \(\tau=1\) formula. Its signed part is \(d\) times a polynomial of degree at most two, in true \(M_5\). The exceptional core contribution is killed by \(C-\tau I\); its first nonzero reverse input is at the actual latest clean \(t\), with nonzero value by simplicity of the roots and \(t\ne1,\tau\). In reverse coordinates, the genuine scalar primitive and marked advances give
\[
 (YN-NY-N^2)\theta\in M_7^0,\qquad
 N\theta-vJ\widehat{(x-\tau)P}(Y)\in M_6
\]
where the hat reflects \(x\) to \(1-y\). The first-current diagonal square at \(t\) is zero because the error space vanishes at this off-core clean by (1); hence its actual diagonal is zero. Its primitive output is then zero, forcing \(\int_t^1(1-x)P_*(x)\,dx=0\). The moving-mesh weighted primitive obstruction pinned in §4 of the previous non-\(C(2)\) rank dispatch excludes this exact integral at the actual latest clean with two earlier clean roots. Its hypotheses have all been earned by (5)–(6) and the true grade-five contrast, not by a putative pointwise bound on grade-five signed products. This proves the profile-rank assertion, and even excludes every nonzero three-clean profile when \(\tau=1\).

## 4. Consequences for non-\(C(2)\)

If non-\(C(2)\), \(d\notin U_r\), and at most one off-core weighted clean exists, all admissible profiles are zero. Thus \(F_4\subset U_f\) by §3, and §1 and \(f_4\ge3\) imply \(F_4=U_f\) of rank three and \(f_5\ge5\) by the invariant gain. Then (2) gives \(F_5=U_f+h\mathcal P_1\) and \(F_6=F_5+CF_5\); in particular \(h,Ch\) are genuine grade five. Now \(dh\) annihilates \(E_5+CE_5=E_6\) because \(d\in M_3\) kills \(E_{10}\) and both \(h,Ch\) are grade five. Also \(bh,b(Ch)\in M_5=U_r+q\mathcal P_2\) forces the head multiplier of \(bh\) to have degree at most one, by the degree comparison away from the core on at least eleven labels. Thus \(h\) is admissible. Its zero profile puts it in \(U_f\), impossible. This is a complete exclusion of the stated non-\(C(2)\) clean-count cell.

If non-\(C(2)\), \(d\notin U_r,\ z=2\), then \(F_3=U_f\) by dimension, and the profile-kernel/rank theorem gives \(f_4=3\). If \(f_5=5\), (2) gives \(F_5=U_f+h\mathcal P_2,\ F_6=F_5+CF_5\). Now both \(h,Ch\) are admissible by the same earned clock-shifted grade-five binding (use \(C^2h\) as well), and the ordinary product comparison also gives their true \(M_4\) membership. The profile of \(h\) is nonzero, while that of \(Ch\) is \(xP\) by (8) on at least eleven off-core dirty labels. These two polynomial profiles are independent, contradicting rank at most one. Thus \(f_5=4\). This leaves the rank-four fifth with the full invariant refund; it is not yet an exclusion of that rank-two forward cell.

## 5. Exact local dimension saturation when \(z=1\)

This last argument does not require \(d\notin U_r\). If \(z=1\), \(C(2)\) holds since \(F_3\subset U_f\). The head of \(bh\in M_6=U_r+q\mathcal P_3\) must be zero: compare its fourth clock shift \(b C^4h\in M_6\) from (2) on the at least eleven dirty labels off \(\tau\), where the polynomial degree is at most seven. Since \(bU_f\subset U_r\) by (3), we conclude \(b F_6\subset U_r\) and \(bG_7\subset U_r\). In particular all their local ordinary weighted sums vanish, and away from \(\tau\) these ordinary products vanish pointwise.

The terminal scalar identity is \(e_s=xD(\mathbf c)+u_s+h S(C)\) with \(u_s\in U_f,\deg S\le5\). Its local ordinary pairing therefore proves that the ordinary pooled measure is supported exactly on the eight-node Lobatto grid (including one). More explicitly \(xD(x)B_x=b_s 1_{x=1}\), where \(B_x=[b]_x\). Each grid weight is nonzero by the positive polynomial cardinal-square tests of degree at most thirteen; the true moments determine their unique pooled values. All are statements about pools, not signs of individual weights.

Put \(Q_x=[q]_x,\ H_x=[qh]_x\). Since \(q\) kills \(E_9+CE_9\), and that clock closure contains \(h\mathcal P_8\) by (2) and the true unit gains, the \(H_x\) annihilate scalar degrees zero through eight. Local \(q\)-pairing of the terminal identity gives \(xD(x)Q_x+S(x)H_x=0\), since the localized \(U_f\) pairing is zero and \(q_s=0\). If all \(H_x\) vanished, nonzero \(Q_x\) would fit only the seven roots of \(xD\), contrary to at least twelve live \(q\)-pools. Thus the number of nonzero \(H_x\) labels is at least ten.

For each fibre let \(V_x=(U_r|_x)^\perp\) in its physical coordinate space. Their dimensions sum to \(20-1=19\). It contains the localized \(U_f\), scalar unit and \(h\), by localization of the original reverse core and its annihilation of \(E_7\). The local covector \(b_x\) annihilates both the local \(U_f\) and \(h_x\), whereas its value on the local unit is \(B_x\). Also \(q_x\) kills the local \(U_f\) and evaluates \(h_x\) to \(H_x\). Hence, modulo \(U_f|_x\), the local unit supplies one independent direction whenever \(B_x\ne0\) and the head supplies one whenever \(H_x\ne0\); at simultaneous labels these two directions are independent by the ordinary pairing. Summing gives
\[
                   19\ \ge\ 1+8+\#\{x:H_x\ne0\}\ \ge\ 19 .
\]
All inequalities are equalities. Thus there are exactly ten head-pool labels, and their weights are precisely a nonzero multiple of \(1/V'(x)\) for their monic hull \(V\), by the nine exact moment equations and the Vandermonde nullspace. The actual local trace has no additional direction.

At every clock different from \(\tau\), the actual coordinate fibre equals \(V_x\). Since \(F_3=U_f\) and the joint indicator hides pointwise away from \(\tau\), any nonzero mask there is a single joint-zero axis (all such individual axes belong to \(U_f\)). Its head value is zero by orthogonality. Away from \(\tau\), \(bh=0\) pointwise. In a fibre with both nonzero ordinary and head pools, at least one physical row has \(b\ne0,h=0\) and at least one has \(h\ne0,b=0\). Equality of the local dimension count leaves exactly one of each outside that possible mask. With only an ordinary pool there is just one nonmask row, ordinary weighted and head-zero; with only a head pool there is just one nonmask row, head-live and ordinary-zero. Any remaining clock may carry only its actual invariant direction. The literal terminal is included in the eight ordinary directions, not silently merged with a head at the same clock. At \(\tau\) the single additional physical dimension is accounted for by \(U_r\); no further assertion about its raw amplitudes or pivot placement is made.

In the visible-cubic case \(d\notin U_r\), \(z=1\) also forces a nonzero quartic profile since \(f_4\ge2>z\), so its exceptional clock and nonzero profile have exactly the form (9). The surviving chronology and the invisible cubic alternatives remain to be closed.

## Replay

The direct pins check the actual nonzero-core ingress, invariant refund/no-origin projection and the clean-pencil arithmetic endpoints. No new arithmetic script, native whole-tableau proof or unrestricted stage bound is claimed.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh        | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
