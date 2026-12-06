# Width-twenty full-eleven M4-double: true low products, nine-label zero-pool exclusion, and regular singleton quartic exclusion

**Scope.** Consider an original real ordinary lower triangular width-twenty order-fourteen tableau with
\[
          (e_6,e_7,e_8,e_9,e_{10},e_{11})=(13,15,16,17,19,20)
\]
and zero maximal reverse invariant core. We restore the correct low-degree signed products in this adjacent double-gain tuple, exclude the zero-pool case with nine dirty labels (even without initially assuming \(C(2)\)), and give a narrower \(C(2)\) eight-label dispatch. We also exclude the live-pool \(C(2)\) regular singleton chart having a genuinely visible quartic, forward invariant rank two or three, and all literal masks in \(F_5\). Other live and zero-pool charts, and nonzero reverse cores, are not excluded here.

## 1. The actual two-clock closure of \(E_9\), not full \(E_{10}\) or \(E_{11}\)

The [terminal normalization](../dirk14-width-twenty-terminal-one-cubic-normalization/README.md) pays the literal original \(b_s\ne0,c_s=1,Ae_s=0\), since \(E_{11}\) is full and the actual first two reflected defects vanish. Its width-independent saturated cubic obstruction gives \(\dim M_6^0\ge5\); thus the actual \(M_6=\operatorname{Ann}E_7=M_6^0\) marks the terminal in \(E_7\), and \(\dim M_7^0=6\) by the actual terminal separation from \(E_6\). Here \(M_j=\operatorname{Ann}E_{13-j}\), superscript zero means terminal-zero, and grades are rooted order minus one. The true dimensions from \(M_3\) to \(M_7^0\) are \(1,3,4,5,6\).

Use the actual symmetric one-escape compression of the [M4 band proof](../dirk14-m4-cubic-hiding/README.md#1-reconstructing-the-single-head-local-core-in-this-chart). Its proof needs only the dimensions five and six, actual terminal-zero advances, and retained scalar quadrature. With reverse invariant core zero it gives
\[
       M_j=M_j^0=q\mathcal P_{j-2}(C)\quad(4\le j\le6),\qquad
       M_7^0=q\mathcal P_5(C),
       \qquad M_3=\mathbb R d,\quad d=qL(C),
\tag{1}
\]
where \(q\ne0\), \(d=D_3\ne0\) is the actual cubic reflected defect, \(L\) is a nonzero polynomial of degree at most one, and there are at least seven distinct numerical \(q\)-support labels. Indeed \(M_6\) is noninvariant, \(M_7^0\) cannot be invariant by the three-detector proof given there (project the latter and choose the degree-six nodal family on the single cut that the omitted component lies in \(M_6\)), and the true lower clock advances give all the displayed lower caps. The actual ranks in this tuple give the equalities for grades 4 through 6 and the one-line inclusion for grade 3.

Here \(q,Cq,C^2q\) all annihilate \(E_9\). In contrast to the preceding M3-double tuple, the correct degree-eleven numerical bank annihilated by \(q\) is
\[
                     \mathcal B=E_9+CE_9+C^2E_9 .
\tag{2}
\]
In particular \(q\)'s scalar moments vanish through degree eleven. We do **not** use \(q\perp E_{10}\), \(q\perp E_{10}+CE_{10}\), or \(q\perp E_{11}\).

For the forward ranks, \(f_6=6\), and \(F_6\) is terminal-zero by its genuine grade-\((6,7)\) pairing with the terminal axis. The rank-separation argument of the [adjacent M3 core-free proof](../dirk14-width-twenty-marked-full-eleven-m3-corefree-nonc2-complete/README.md#1-true-terminal-mark-and-a-genuine-degree-eleven-clock-closure) gives
\[
                G_7=F_6+CF_6,\quad \dim G_7=7,\qquad
                E_7=\mathcal P_7(\mathbf c)+G_7=E_6+CE_6 .
\]
This includes the possible extra \(L_7(\mathbf c)\)-line in \(F_7\): \(G_7\) is terminal-zero, whereas that line is terminal-nonzero and already scalar. The argument uses the noninvariance of \(F_6\) (an invariant \(F_6\) would demand three new pure dimensions by the outgoing three-detector test), exactly the rank \(e_7=15\), and the scalar overlap rule. It does not spend the rank of \(E_{10}\). Since \(M_6,M_5\) in (1) are not invariant on at least seven support labels and the actual gains are single, similarly \(E_8=E_7+CE_7,\ E_9=E_8+CE_8\).

Thus (2) pays the exact pointwise low caps
\[
 \begin{array}{lll}
 q\odot f=qP_2(C),&b\odot f=0& (f\in F_2),\\
 q\odot f=qP_3(C),&b\odot f\in\mathbb R d&(f\in F_3).
 \end{array}
\tag{3}
\]
For \(F_2\), use \(E_9=E_7+CE_7+C^2E_7\), testing the actual grade-two product against \(E_7\) (cost nine), then each of the three clock shifts of \(q\). For \(F_3\) the corresponding bank is \(E_8=E_6+CE_6+C^2E_6\), again costing nine before the shifts. These put the signed products in \(M_4,M_5\) respectively. The ordinary products use the genuine order pairings. At grade four, the unconditional result is instead
\[
                  d\odot f=qP_5(C),\quad b\odot f=qT_2(C),
                       \qquad f\in F_4 .
\tag{4}
\]
Indeed \(d\) annihilates actual \(E_{10}\), so \(df\) annihilates \(E_6\), is terminal-zero, and belongs to \(M_7^0\). In particular \(L(c_i)f_i=P_5(c_i)\) on every dirty physical row \(q_i\ne0\), with no division at a possible root of \(L\). We do not upgrade (4) to \(qF_4=q\mathcal P_4\).

Write \(K\) for the literal joint-zero axes \(q_i=b_i=0\), \(k=\dim K\), \(m\) for the number of nonterminal weighted cleans (\(q_i=0,b_i\ne0\)), and \(n\) for the number of distinct dirty numerical labels. Every literal \(K\)-axis belongs to \(F_6\) by the true annihilator \(E_6+\mathbb R e_s\) of \(M_7^0\) and the \((1-x)\)-weighted scalar Gram; its scalar component and terminal coefficient are zero. Also a local invariant vector in \(F_6\) has \(b\)-product zero pointwise (its actual \(b\)-product in \(M_6=q\mathcal P_4\) is clock-local, so its polynomial vanishes at at least six other distinct \(q\)-labels), and local \(q\)-dot product zero. Conversely a terminal-zero local vector with these two properties belongs to \(E_6+\mathbb R e_s\), and its scalar component is zero by the same Gram, placing it in \(F_6\). Thus if \(U_f\) is the maximal clock-invariant part of \(F_6\), it consists precisely of \(K\) together with the local kernels of \(q\) on the ordinary-zero dirty coordinates of each fibre. This description also holds when weighted cleans share a label with dirties.

## 2. True forward clock strip under \(C(2)\)

When \(C(2)\) holds the first row is literally zero at clock zero and \(f_3=1\). The scalar overlap is excluded at that first row, so \(F_7=G_7\) of rank seven. Let \(z=\dim U_f\). Using the same three-detector rank reasoning and symmetric one-escape compression as in §1, now on the forward pure spaces with scalar base one, gives
\[
                z\le4,\quad F_6=U_f+h\mathcal P_{5-z},\qquad
                F_7=U_f+h\mathcal P_{6-z},\qquad
                F_j\subset U_f+h\mathcal P_{j-1-z}\ (j\le6).
\tag{5}
\]
For the detector the omitted invariant components kill \(b\); thus the retained scalar base \(\beta\) and covector \(bE\) preserve exact scalar moments even for arbitrary signs and possible zero base entries. The three-dimensional input family \(x\prod_{i=1}^3(x-a_i)\mathcal P_2\), at the first three distinct nonzero base-live labels, gives rank three by the four double-root test. This proves \(7-z\ge3\). If \(F_7\) were itself invariant, projection along it with the single constraint that the omitted component lie in \(F_6\) would give zero errors, contradictory to the same family. Thus (5) follows by one-exit compression and backwards clock comparison (at least \(8-z\) head support labels by noninvariance). The chosen head \(h\) is orthogonal to \(U_f\) locally.

The actual terminal scalar representation in \(E_7\) is
\[
              e_s=G(\mathbf c)+u_s+h S(C),\quad
              G=xD,\quad D=L_7'/56,\quad
              u_s\in U_f,\ \deg S\le6-z .
\tag{6}
\]
Indeed its scalar profile has values zero and one at the actual endpoints. Pair with \(b(1-c)\mathcal P_5(c)\); the actual grade budget is thirteen. This gives the fixed Lobatto derivative after removing the factor \(x\), by positive \(x(1-x)\) Gram. Normalize by \(G(1)=1\). Since \((C-I)e_s=0\), the scalar degree-eight polynomial \((x-1)G\), with nonzero leading coefficient, reduces all higher scalar clock powers back into the actual scalar degree-seven band and the head/core powers from (6).

Specifically \(E_9=\mathcal P_7(\mathbf c)+U_f+h\mathcal P_{8-z}\), from the two genuine unit gains above. Its successive numerical clock closures through three further shifts are
\[
  \sum_{a=0}^j C^a E_9
    =\mathcal P_7(\mathbf c)+U_f+h\mathcal P_{8-z+j}
                    \quad(0\le j\le3).
\tag{7}
\]
These equalities follow by (6)'s scalar reduction and the actual inclusion \(C\)-powers, not by asserting high pure grades. The annihilators of the left sides, calculated from \(M_4=q\mathcal P_2\), are respectively \(q\mathcal P_2,q\mathcal P_1,\mathbb Rq,0\), by the polynomial degree comparison on seven or more labels. Thus their ranks are \(17,18,19,20\); (7) fills these dimensions, with independent head powers up to \(11-z\). In particular \(h\) has at least \(12-z\) support labels. A physical nonzero \(h_i\) entails \(q_i\ne0\): otherwise \(bh\in q\mathcal P_4\) makes \(b_i=0\), so \(e_i\in K\subset U_f\), contrary to the local orthogonality of \(h\). Hence \(n\ge12-z\).

## 3. Zero numerical pools: fixed scalar grid and complete nine-label exclusion

Assume all numerical \(q\)-pools vanish. By §1 of the [zero-pool projection](../dirk14-width-twenty-marked-rank-six-zero-pool-projection/README.md), applied to the actual \(M_6=q\mathcal P_4,\ M_7^0=q\mathcal P_5\) of (1), \(n\ge8\). This proof uses only the local rank-\(n\) \(q\)-projection, the five-dimensional actual advancing subspace \(q\mathcal P_4\), and the rank-three scalar family. It has no need of \(q\perp E_{11}\). Since each dirty label uses at least two physical dirty rows and the terminal is clean, \(n\le9\).

At least seven nonterminal numerical labels have nonzero ordinary pooled weights by the positive \((1-x)\)-weighted square test. At a label with nonzero ordinary mass on dirty rows, (3) for \(f\in F_3\) gives \(P_3=0\) there, pooling \(bf\in\mathbb R qL\). For \(n=9\) there is at most one nondirty nonterminal coordinate, hence at least six such contributing labels; for \(n=8\) there are at most three, hence at least four. Thus \(F_3\subset K\) in both cases. In particular \(k\ge1\); if \(C(2)\) fails, \(k\ge2\) because \(f_3\ge2\). The nine-label count therefore forces \(C(2)\), exactly eighteen dirty rows (nine pairs), one literal ghost and the terminal. This excludes the non-\(C(2)\) nine-label case without needing a forward terminal scalar model for it.

Now work under \(C(2)\) for either zero-pool count. At each dirty label \(\xi\), the local sum of \(q_i h_i\) over that fibre, denoted \([qh]_\xi\), is nonzero. Otherwise the localized nonzero \(q\)-row kills the unit by its zero pool, all of \(U_f\) by localization of the latter, and all clock powers of \(h\). It therefore kills \(E_9\) by (7), and would be a nonzero clock-invariant row of \(M_6\), impossible. The local \(q\)-pairing of (6) now gives \(S(\xi)[qh]_\xi=0\) at every dirty label, since the terminal \(q\)-entry and scalar \(q\)-pool vanish. Thus \(S=0\) by \(n\ge8,\deg S\le6-z\). Consequently \(e_s-G(\mathbf c)=u_s\in U_f\). Localizing this pure vector at any clock away from the seven nonterminal grid nodes (zero and the six proper roots of \(D\)) shows all ordinary nonterminal weights there are zero **pointwise**, including nonterminal copies at clock one. Indeed the nonterminal local vector has constant nonzero entries there and its pointwise ordinary product must vanish by the local invariant characterization. At clock one the terminal entry of \(u_s\) is zero and all other entries are \(-1\).

The exact ordinary quadrature is therefore supported on the eight fixed Lobatto nodes, with nonzero ordinary pool at each of them. For a proper node \(t\), test \(x(1-x)(D/(x-t))^2\); for zero and one test respectively \((1-x)D^2,xD^2\). These degree-at-most-thirteen integrals are positive and each test is nonzero at just its target grid node. This proves the ordinary pooled statement without any positivity assumption on a raw weight. Since \(n\ge12-z\), ranks \(z\le2\) are impossible for zero pools.

For \(n=9\) there are exactly nine dirty pairs and the one literal ghost, as proved above. All seven nonterminal ordinary grid labels are represented by dirty pairs (there is no other nonterminal weighted clean); their ordinary pools are nonzero, so each of these pairs has at least one nonzero ordinary weight. The other two dirty labels have entirely zero ordinary weights. These two may include nonterminal copies at clock one, which are still an entirely ordinary-zero dirty pair. By the exact local invariant characterization, each contributes one full indicator direction to \(U_f\), and none of the seven contributing pairs can contribute a dirty-local direction, since its at most one ordinary-zero entry has nonzero \(q_i\). Thus \(z=3,\ U_f=K+\mathbb Ru_\rho+\mathbb Ru_\sigma\), where the two actual ordinary-zero dirty-pair indicators are at distinct labels (named below). In particular this count also excludes \(z=4\) for \(n=9\).

For \(f\in F_4\), (4), pooled at each of the seven contributing pairs, gives \(P_5=0\) there: indeed multiply \(\sum bf=0\) by \(L\), and use \(Lf=P_5\) on the dirty coordinate values. So \(P_5\) is identically zero. After clearing its \(K\)-components in \(F_6\), \(f\) is supported only at the possible single root of \(L\), and hence lies in the localized \(U_f\). Since \(f_4\ge2>k=1\), \(L\) must be genuinely affine and its root \(\rho\) must be one of the two ordinary-zero pairs. Then \(F_4=K+\mathbb R u_\rho\) of dimension two, invariant. Denote the other ordinary-zero pair label by \(\sigma\). The true outgoing two-detector primitive argument at grade four gives \(f_5\ge4\) since \(F_4\) is invariant.

By (5) the projection of \(F_5\) to its moving band has affine coefficients: any \(f\in F_5\) has the form \(f=u+hR(C), \deg R\le1\). Since the indicator \(u_\rho\) is a **true grade-four** vector, \(q\cdot(u_\rho\odot f)=0\) by actual \(q\perp E_9\), with no use of the missing grade-ten direction. At this local pair the \(u\)-contribution has zero \(q\)-sum and \([qh]_\rho\ne0\). Thus \(R(\rho)=0\) for every such \(f\). The moving projection has dimension at most one; \(f_5\ge4\) forces \(f_5=4,\ U_f\subset F_5\), and a true moving \(f\) with nonzero \(R\) proportional to \(x-\rho\). In particular the other indicator \(u_\sigma\) now belongs to **grade five**. The actual grade-ten product \(u_\sigma\odot f\) is annihilated by \(d=qL\in M_3\), giving
\[
                        0=L(\sigma)R(\sigma)[qh]_\sigma .
\]
Every factor is nonzero, since the labels differ and \(L,R\) have their unique roots at \(\rho\). Contradiction. This excludes the entire nine-label zero-pool branch of this reverse-core-free tuple.

## 4. Narrow eight-label dispatch (not a closure)

Under \(C(2)\) the remaining zero-pool count \(n=8\) forces \(z=4\) by \(n\ge12-z\). Put \(j=\#\text{physical dirties}-16\). Then \(k+m+j=3,\ k\ge1\), and at least \(7-m\) distinct dirty labels have nonzero ordinary mass. There are at most \(j\) nonpair labels, hence at least \(7-m-j=4+k\ge5\) contributing **pairs**. All these counts use the genuine fixed grid just proved, including possible clean-sharing labels.

For \(f\in F_5\), the actual pooled \(qf\) moments through six vanish: the products \(f\mathcal P_4\) are in \(E_9\) and the two clock advances are allowed by (2). On eight labels the Vandermonde nullspace has dimension one, so there is a genuine linear functional \(\Psi\) with \([qf]_\xi=\Psi(f)/V'(\xi)\), where \(V\) is their monic hull. For \(f\in\ker\Psi\), the two physical entries at any dirty pair are equal because their nonzero \(q\)-weights are opposite. At each contributing pair their common value is zero by pooling \(bf=qT_3\), the true ordinary product. Thus \(T_3\) vanishes at at least five distinct labels and is zero identically. At every dirty fibre \(f\) is therefore supported on ordinary-zero coordinates and has local \(q\)-dot product zero. This gives \(f\in U_f\) by the exact local characterization. Conversely every member of \(F_5\cap U_f\) has these local zero pairings, so \(\ker\Psi=F_5\cap U_f\).

Here \(F_4\subset U_f\) already follows from (5), and \(F_5\subset U_f+h\mathcal P_0\). If \(f_5=5\), or \(f_5=4,\Psi=0\), we have \(U_f\subset F_5\). Project along \(U_f\); the full affine degree-five and quadratic degree-six scalar primitive laws and the two marked laws are precisely (2) of the [full-affine array obstruction](../dirk14-width-twenty-marked-full-eleven-m3-corefree-zero-pool-complete/README.md#3-the-invariant-full-affine-projection), since \(A U_f\subset F_6\). Its other premises hold: the actual local \(E_7\) trace is full because a localized covector of \(q\mathcal P_4\) would vanish at the other seven labels, the projected local trace is spanned by scalar base and head, each zero base has nonzero head and any two nonzero-base peers have unequal normalized heads, the literal origin is retained with base one and head zero, and the preserved scalar moments give at least five distinct nonzero base-live labels. The arbitrary-number-of-residuals extension there therefore excludes both cases.

If \(f_5=3\), strict growth gives \(f_4=2\), and outgoing two-detector rank excludes invariant \(F_4\). Thus \(F_5=F_4+CF_4\subset U_f\), so \(\Psi=0\). An invariant \(F_5\) is impossible here: projection along it kills the actual primitives' discrepancies through degree four and has outgoing correction of rank at most one, since it kills \(AF_4\subset F_5\). The two-dimensional family \(x(x-a)(x-b)\mathcal P_1\) at the first two proper base-live clocks gives independent primitive reads, contradiction. Moreover \(F_3\) must be invariant, since if it were not, \(F_4=F_3+CF_3\subset K\) and then \(F_5\subset K\), rank three, hence invariant. Write \(F_4=F_3+\mathbb R\phi\). Noninvariant rank-three \(F_5\subset U_f\) gives \(F_5+CF_5=U_f\), so the head \(\phi\) modulo \(F_3\) must have at least three distinct supported local clocks (its first three clock powers are independent). If \(m\le1\), (4) pooled at the at least six contributing labels gives \(P_5=0\), so \(\phi\) is supported in \(K\) plus at most one pole fibre of \(L\). In \(U_f/F_3\) that affords at most \(k-1+1=k\) numerical labels. Therefore \(k=3,m=j=0\) is necessary in this subcase, and \(L\) must have its genuine root at the sole entirely ordinary-zero pair; the other two ghost axes and that pair must provide three distinct local components modulo \(F_3\). The \(m=2\) alternative has \(k=1,j=0\), with three ordinary-zero pair indicators and three nonzero local components of \(\phi\) on these. We leave these \(f_5=3\) cases open.

If \(f_5=4,\Psi\ne0\), choose a true \(f_*\in F_5\) with nonzero moving head. At every dirty label its \(qf_*\)-pool is nonzero. For \(u\in F_4\subset U_f\), the local \(quf_*\)-pools vanish individually: their moments through two vanish by the genuine grade-nine product \(u f_*\) and (2), and their support is at at most \(4-k\le3\) dirty labels of \(U_f\), so Vandermonde applies. In particular a component of \(u\) at an entirely ordinary-zero **pair** (a full indicator direction) must be zero, since it multiplies the nonzero local \(qf_*\)-pool. At an all-zero larger fibre the local \(q\)-kernel is restricted by one further nonzero \(qf_*\)-pairing (the entries of \(f_*\) are not all equal there). In the all-pairs case this gives \(F_4\subset K\) and thus \(k\ge2\), excluding the \(k=1,m=2,j=0\) allocation for this moving fifth. For \(m\le1\), the same pooled (4) gives \(P_5=0\), so only the actual pole fibre of \(L\) can carry any \(F_4\) component beyond \(K\). These are rank/census restrictions, not exclusion of the remaining \(f_5=4\) actual arrays. The non-\(C(2)\) eight-label chart is likewise not ruled out here.

## 5. Live-pool quartic contrast and the regular singleton subcase

Return to \(C(2)\), live numerical \(q\)-pools. The true scalar moment budget of (2) forces at least thirteen distinct nonzero \(q\)-pools. The ordinary clean-card argument in the [marked label cap](../dirk14-width-twenty-marked-live-q-label-cap/README.md) applies to the genuine \(E_6+\mathbb R e_s\) and terminal-zero \(F_7\) here: there are at most two nonterminal weighted cleans, at most one proper, and a clean at zero must literally be first. Indeed the clean scalar profiles are the fixed nonterminal Lobatto cardinals by the \((1-x)\)-weighted reproducing Gram and the true origin and terminal; their columns are the corresponding exact primitives plus pure \(F_7\), zero at either other clean. The [ordered proper-cardinal check](../dirk14-width-twenty-marked-c2-thirteen-live-two-clean-missing-mask-complete/README.md) forbids two proper cleans by triangularity. The genuine (3) contrast, multiplied by the clean-label hull including literal one and paired with \(\mathcal P_6\), makes \(F_3\subset K\): the scalar degree-three polynomial times the hull has degree at most six, so vanishes by its positive ordinary integral pairing. (The signed degree is at most eleven.) In particular \(k\ge1\).

For \(f\in F_4\), the actual contrast \(bP_5-qLT_2\) from (4) is supported only on weighted cleans including one. If \(m\le1\), the clean hull times \(P_5\) has degree at most seven and is orthogonal to \(\mathcal P_6\) (the ordinary cost is at most thirteen, signed at most eleven). Since it vanishes at one, it is zero. Thus any genuinely visible \(P_5\) requires exactly two nonterminal cleans, at zero and a fixed proper root \(r\). For \(m=2\), the hull is \(x(x-r)(1-x)\). Pair it times the contrast with \(\mathcal P_5\), again spending exactly degrees thirteen and eleven; the scalar polynomial \((x-r)P_5\) is orthogonal to \(\mathcal P_5\) under \(x(1-x)dx\). It is a constant multiple of \(D=L_7'/56\), so \(P_5\) is a multiple of \(P=D/(x-r)\). The kernel of this visible scalar map is supported on \(K\) and at most the actual single pole fibre of \(L\), hence contained in \(U_f\) by clearing \(K\) in \(F_6\) and localizing the pole. Thus the \(F_4\) moving projection has rank at most one (zero when \(m\le1\)). We do not identify the true high numerical and pure bands beyond those already paid.

We now exclude the following exact live chart: all dirties are singleton labels, \(z=\dim U_f\) is two or three, \(K\subset F_5\), and some \(f\in F_4\) has nonzero scalar \(P_5\), with \(L\) constant or genuinely affine whose root \(\rho\) has \(P(\rho)\ne0\). The last condition allows \(\rho=0\) or \(r\). Singleton local characterization gives \(U_f=K\), including when a clean shares a dirty label. Normalize \(f\) and \(L\) so its actual dirty profile is \(Lf=P\), and \(L=1\) or \(x-\rho\). Clearing its literal \(K\)-entries using \(K\subset F_5\) gives a true grade-five mark \(v\), with \(Cv\) also genuine grade five (the original \(Cf\in F_5\) and \(K\) is invariant). By (5),
\[
                   v=h R(C),\quad \deg R\le3-z,\qquad
                   P= S h\ \text{on dirties},\quad S=LR .
\tag{8}
\]
The true \(w=Lv\in F_5\) has precisely the fixed \(P\)-values on all dirties, vanishing at cleans and cleared masks. If a root of \(R\) occurs at a dirty label, (8) is kept undivided. In contrast, \(L\ne0\) at every actual dirty row by the stipulated regular profile.

Deleting the genuine literal \(K\) and terminal gives a principal causal matrix \(T\), with primitive error in \(h\mathcal P_{5-z}\) for grade-five scalar/marked inputs, and \(h\mathcal P_{6-z}\) for degree-six scalar/marks \(h Q,\deg Q\le5-z\). The omitted mask corrections are paid because \(K\subset F_5\). The proper-clean diagonal is the same fixed nonzero \(J(xP)(r)/(rP(r))\) and its entire column has scalar primitive plus \(h\mathcal P_{6-z}\). Every dirty predecessor is head-live: otherwise (8) puts its clock at a proper root of \(P\) and the earlier zero clean-column entry contradicts the ordered fixed proper-cardinal primitive. The at-least-three-distinct-proper-donor test and \(m\le4\) compensated pivot of §1 of the [rank-two slot proof](../dirk14-width-twenty-marked-full-eleven-m3-corefree-two-mask-literal-rank-two-complete/README.md) apply to the count of distinct dirty predecessors (denote it here by \(a\), to distinguish from the clean count \(m\)). They spend just the exact clean primitives and diagonals, the genuine \(w=P\) on all dirties, and the commutator of a grade-five input vanishing at a clean. Thus \(a\ge5\).

Since \(v,Cv\in F_5\), for every \(p\in\mathcal P_6\) there is a true compensated grade-five input \(g+v A_1\) with
\[
                  Lg+P A_1=p,\quad g(0)=0,\quad
                  \deg g\le5,\quad\deg A_1\le1 ,
\tag{9}
\]
with dirty values \(p/L\) and clean values \(0,g(r)\). The interpolation and exact division construction is exactly §2 of the rank-two slot proof, with numerator denominator \(L\) rather than its former \(R\) (constant case cancels leading coefficient; affine case interpolates at zero and \(\rho\), Hermite at zero if needed). It uses only \(P(\rho)\ne0\) and the true marked grade. The \(a=5\) argument of its §3 applies with these precise inputs. The two numerator hulls \(V_5,xV_5\) force both clean scalar values zero by the actual pivot, and hence corresponding scalar parts \(g,xg\) with \(\deg g\le4,\ g(0)=g(r)=0\); this includes the distinct-pole and endpoint Hermite cases described there. The scalar \(g\ne0\) because otherwise those five predecessors would all be roots of \(P\), dead heads or actual \(R\)-poles. At such a root a live head *could* occur if \(R=0\), but \(\deg R\le1\) allows at most one, whereas all five roots would be required. All three exact clean integrals \(Jg(r),J(xg)(r),J(x^2g)(r)\) vanish. The sign-square test on \(g=x(x-r)Q_2\) contradicts \(g\ne0\). Thus \(a\ge6\).

For \(z=3\) the grade-five commutator multiplier has degree at most three. The actual numerator hulls of the first four and five dirty predecessors in (9) force fifth and sixth diagonals zero and their direct tap zero, by the same physical pivot calculation (intermediate true primitive errors are in the paid quadratic/cubic bands). The grade-six inputs \(p+hQ,\ p\in x\mathcal P_5,\ Q\in\mathcal P_2\), vanishing through the first four dirty rows, have dimension at least five with injective scalar projection. Their actual images vanish through six. The scalar primitive evaluation rank on six nonzero distinct labels is at least five, exceeding the cubic band rank four. If a dirty zero occurs, the primitive rank is at least four (kernel at most one) while its live head forces the cubic multiplier to vanish at zero, rank at most three. This closes \(z=3\).

For \(z=2\) the degree-five/degree-six laws and commutator multiplier bounds are exactly those in the cited rank-two slot proof, but the fixed head relation is \(S h=P\) instead of \(R^2 h=P\); \(\deg S\le2\), and the numerator denominator in (9) is \(L\). If \(a=6\), its §4 differential argument gives \(H=J^2g=B^3 T_1,\ B=x(x-r)\), \(\deg T_1\le1\), and, with the same seven-head comparisons, an exact identity
\[
               S B^2T_1+P L_2=\gamma(x-t_7)V_6,\quad \deg L_2\le2 .
\]
Here use numerator \(V_6\) in (9); \(g\ne0\) since \(V_6=P A_1\) would put all five simple roots of \(P\) among the six predecessors but at most one can have live head and \(S=0\) (a root of \(R\), since \(L\) is nonzero there). The seventh head is live by the extra double-root argument if it were zero, and no division by \(S\) is needed. The cross and endpoint cancellation are identical, multiplying by \(S\) instead of the former squared denominator. At zero and \(r\), \(V_6=P A_1\), so \(L_2=\gamma(x-t_7)A_1+\kappa B\). Subtraction and division by \(B\) give
\[
                         S B T_1+\kappa P=\gamma(x-t_7)Lg/B .
\]
For constant \(L\), \(S\) has degree at most one, the first term and right side have degree at most four, and \(\deg P=5\) forces \(\kappa=0\). For genuinely affine \(L\), evaluate at its root \(\rho\); \(S\) is divisible by \(L\), \(g/B\) polynomial, and \(P(\rho)\ne0\), so again \(\kappa=0\). Undo the division and cancel \(L\) to get \(R B^2 T_1=\gamma(x-t_7)g\), contradictory endpoint multiplicities at both zero and \(r\). Therefore \(a\ge7\).

The actual grade-five numerator hulls \(V_5,V_6\) then force sixth/seventh diagonals zero and their direct tap zero by the same commutator pivot. The full grade-six \(x\mathcal P_5+h\mathcal P_3\) rank comparison of §6 of the rank-two slot proof applies unchanged. A numeric dirty zero is contradictory directly by scalar rank; otherwise seven distinct nonzero labels force \(h_i=x_i^2 L_1(x_i)\) for an affine \(L_1\) by the actual double-origin primitive interpolation and barycentric nullspace argument there. Thus \(P-x^2 S L_1\), a polynomial of degree at most five, has seven distinct roots and is identically zero, contrary to \(P(0)\ne0\). This closes the stated regular singleton quartic chart, even if the affine \(R\) has an actual dirty root. No assertion is made about a true \(L\)-pole at a root of \(P\), missing \(K\)-refunds, repeated dirties, invisible quartics, or nonzero reverse core.

## Replay

The shared verifier pins the actual terminal/adjoint proofs, original clean and zero-pool projections, full-affine endpoint and the rank-two compensated primitive result used here. The new claims are mathematical grade and rank/count deductions, not a whole-tableau native certificate or a new unrestricted stage floor. No duplicate arithmetic script is needed.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh | diff -u replay.txt -
~~~
