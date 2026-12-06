# Complete thirteen-live DIRK14 count in the nonterminal C(2) rank tuple

**Scoped theorem.** In the original real ordinary order-fourteen lower triangular width-twenty rank window
\[
 b_s\ne0,\quad c_s\ne1,\qquad(e_6,e_7,e_{11})=(13,15,19),
\]
no tableau satisfying \(C(2)\) has thirteen distinct numeric labels in the support of the true quadratic reflected defect \(d\) with live numerical signed pools. This closes this support count only. Other rank windows and the unrestricted stage count are not part of this theorem.

## 1. Slot ledger and universal scalar profiles

Apply the general rank facts of the [cyclic ingress](../dirk14-width-twenty-nonterminal-rank-thirteen-cyclic-ingress/README.md), [fifteen-live census](../dirk14-width-twenty-nonterminal-c2-fifteen-live-census/README.md), and [thirteen-live effective-mask cap](../dirk14-thirteen-live-high-mask-complete/README.md). In particular \(f_6=6,\ f_7=7\), the seventh scalar/pure split is direct, \(F_7=F_6+CF_6\), and \(F_7\) is not clock-invariant (the genuine projection detector argument in the last packet). All pure vectors vanish at the literal first zero row. Every \(F_6,F_7\) value is zero at every weighted clean; their numerical labels are distinct and a clean at zero can only be the literal first row.

Let \(K\) denote the literal joint-zero coordinate space, \(k\) its rank, and \(m\) the physical weighted clean count. Let \(K_*\) exclude the first axis if it is itself a ghost, and \(k_*=\dim K_*\). Then \(k+m\le7\), \(k_*\ge1\) by the actual nonzero jointly silent cubic, and \(K_*\subset F_6\) by the general noninvariance refund. The effective-mask cap already excludes \(k_*\ge4\). Thus \(1\le k_*\le3\).

Write \(U\) for the maximal \(C\)-invariant part of \(F_6\), \(u=\dim U\le4\). It contains \(K_*\). A same-clock-localized invariant vector with literal masks cleared has zero clean values and zero first value if the first is a ghost, and its local dirty entries are constrained by the nonzero \(d\)-row functional at that label. In particular if all dirty rows are singleton, \(U=K_*\). If there is precisely one dirty pair, \(u\) is either \(k_*\) or \(k_*+1\); in the latter case the extra direction is supported on that pair, with both entries nonzero by its local \(d\)-annihilation. Its actual \(b\)-product in \(M_6=d\mathcal P_4\) is zero: a representing polynomial would vanish at the twelve other dirty labels and hence identically. Thus in this latter case both ordinary weights of the pair vanish, and the pair cannot include the first row.

The one-exit compression gives
\[
             F_6=U+h\mathcal P_{5-u},\qquad
             F_7=U+h\mathcal P_{6-u}.
\tag{1}
\]
Here \(h\) is a genuine head with independent powers modulo \(U\); clear it on \(K_*\). The actual thirteen-label hull \(V\) and barycentric weights \(\mu_\xi=1/V'(\xi)\) give
\[
   [d]_\xi=\mu_\xi D,\quad [dh]_\xi=\mu_\xi H(\xi),
       \qquad D\ne0\text{ constant},\qquad \deg H\le u+1 .
\tag{2}
\]
Indeed scalar signed moments through eleven on thirteen labels leave exactly the constant barycentric numerator; the \(d\odot h\) moments through \(10-u\) use \(hC^{5-u}\in F_6\) and the true \(d\perp E_{11}\). At every singleton dirty row \(Dh=H\). The comparison of \(b\odot h, b\odot C^{5-u}h\in M_6=d\mathcal P_4\) at thirteen distinct dirty labels also gives
\[
                         b\odot h=dQ(C),\qquad \deg Q\le u-1.
\tag{3}
\]
This compares two polynomial representatives of degrees at most four after multiplication by \(X^{5-u}\), hence gives an identity in degree at most eight. In the cases below with at most one dirty pair \(H\ne0\): otherwise the cleared head is supported on at most that one repeated clock, contradicting the independent powers in (1). In the larger repeated cases below the corresponding \(H\ne0\) guard is justified separately.

We will use the genuine universal cubic and quartic signed-contrast gates of §1 of the [fourteen-live completion](../dirk14-fourteen-live-complete/README.md). A clean-supported signed contrast \(bP-dQ_0\) of scalar/signed degree caps \(3,1\) forces \(P=0\); with caps \(4,2\), nonzero \(P\) requires at least four clean labels. These statements use only actual signed inputs, their degree budgets and reverse cyclic bands, not membership of a forward pure vector in the corresponding small grade.

## 2. All singleton and small effective-mask allocations

If all dirties are singleton, then \(k+m=7\), \(u=k_*\), and the actual contrast
\[
                             \theta=bH-d DQ
\tag{4}
\]
is supported only on the weighted cleans by (2),(3). If \(k_*\le2\), its degrees \((u+1,u-1)\) are at most \((3,1)\), impossible since \(H\ne0\). If \(k_*=3\) and the first row is a ghost, then \(k=4,m=3\); the actual quartic contrast cannot have only three clean labels, contradiction. If \(k_*=3\) and the first row is not a ghost, then \(k=3,m=4\). The quartic contrast must have all four clean labels; its clean hull \(S_4\) gives \(S_4H\perp\mathcal P_5\) by ordinary/signed degree budgets thirteen and eleven, and this mesh is anchored at zero, either by the literal dirty first value \(H(0)=D h_1=0\) or by the weighted clean origin. Consequently its degree is seven or eight, by positive \(x\,dx\) Gram after dividing out the anchor. The exact reflected fixed/moving primitive closure of §4 of the fourteen-live completion applies directly to (4): first reverse pivot cannot be forward zero, reflected nonzero non-one pivot gives two zero primitives forbidden by the fixed Radau or moving Jacobi norm, and a first reflected origin is covered by the fixed Lobatto and true \(M_7\)-origin refund. This excludes the last singleton allocation.

For repeated dirties \(k+m\le6\). The universal joint quartic gate and the fifth two-clean gate give the following exhaustive reductions, using true \(f_4\ge2\). We recite the small-count checks with the effective first-ghost distinction.
* First row not a ghost: \(k=1,m\le3\) is impossible by \(F_4\subset K\); \(k=2,m\le2\) gives invariant \(F_4=K\) and \(f_5\ge4>k+1\). For \(k=2,m=3\), the invariant fourth forces a visible fifth quotient of rank at least two, since \(\Gamma=0\). Choose a nonzero clean contrast vanishing at one clean. Its two-clean complementary quintic at two Gauss labels contradicts a dirty first zero (nonzero polynomial at zero), or a weighted clean origin by choosing to vanish at one of the two proper cleans. Thus the small-clean \(k=2\) cases are impossible. For \(k=3,m=1,2\), the same first-row/at-most-two-clean fifth gate makes \(F_5\subset K\), hence \(F_5=K\) rank three. The genuine two-debut primitive rank contradicts the exterior \(A\)-map on \(K\) killing rank-two \(F_4\). This argument only needs \(X(X-a)(X-t)\mathcal P_1\) zero at the first two proper exterior labels and their full earlier prefix, including repetitions. It also excludes \(k=3,m=0,\Gamma=0\).
* First row ghost: \(k=2,m\le3\) is impossible by \(F_4\subset K_*\) rank one. For \(k=3,m\le2\), \(F_4=K_*\) invariant requires \(f_5\ge4\), but \(\Gamma=0\) and at most one visible fifth direction give \(f_5\le3\). Here \(\Gamma=0\) follows even without cleans since otherwise a first ghost axis in \(E_6\) has zero scalar profile by its zero ordinary weight and positive Gram, contrary to pure first zero. For \(k=4,m\le1\), \(\Gamma=0\) and the one-clean square gate force \(F_5=K_*\) rank three, again the forbidden two-debut rank.

This leaves the following repeated-dirty table:
\[
\begin{array}{c|c|c}
\text{first row}&k&m\\ \hline
\text{not ghost}&1&4,5\\
\text{not ghost}&2&4\\
\text{not ghost}&3&0,3\\
\text{ghost}&2&4\\
\text{ghost}&3&3\\
\text{ghost}&4&2
\end{array}
\]

In the first-not-ghost \(k=1,m=4\) case, \(F_3=K\). The actual grade-four clean-supported input \(P_4-v-k_0\) from §2 of the fourteen-live completion is available, since the true quartic visibility profile agrees with \(v\) at **every physical dirty row**, including repeats, and \(k_0\in K\) is already paid. Its first two nonzero clean pivots would contradict the true three-plus-two determinant, so a weighted clean origin must be literally first. The exact anchored reflected norm closure then applies to the four-clean contrast. This proof depends on no count or distinctness of the dirty peers, so it excludes the present two-extra-dirty option too.

For first-not-ghost \(k=1,m=5\) or first-ghost \(k=2,m=4\), \(k_*=1\) and there is precisely one dirty pair at a label \(\sigma\). If \(U=K_*\), (2),(3) give \(H,Q\) of degrees at most two and zero. Multiplying (4) by \(X-\sigma\) kills every dirty row, and the resulting clean-supported signed contrast has caps \(3,1\) with nonzero scalar polynomial. The cubic gate excludes it. If \(u=2\), the extra invariant direction is supported on the pair with both ordinary weights zero, as proved in §1. Equation (3) then gives \(Q(\sigma)=0\) too, so (4) is already clean-supported. Its caps \(3,1\) give the same contradiction. This excludes both effective-one-mask cases.

For first-not-ghost \(k=2,m=4\), again there is precisely one dirty pair at \(\sigma\). If \(u=2\), multiply (4) by \(X-\sigma\) to give a clean-supported contrast with caps \(4,2\). If \(u=3\), use (4) itself, because the local invariant pair has zero ordinary weights and \(Q(\sigma)=0\). Its caps are again \(4,2\). Denote the resulting nonzero scalar polynomial by \(P\); it is nonzero at all four clean labels by the quartic gate. The clean hull \(S_4P\) is orthogonal to \(\mathcal P_5\) by the same true degree budgets. It is anchored at zero: if the literal first dirty is at the repeated pair's zero clock, the multiplier \(X-\sigma\) (in the \(u=2\) case) anchors it; in the \(u=3\) case the invariant pair cannot include the first row. At a singleton first dirty \(H(0)=0\); a literal weighted clean origin belongs to \(S_4\). Thus the mesh is degree seven or eight, and the exact reflected primitive closure of §4 of the fourteen-live theorem applies as above. This excludes all these two-mask cases.

For first-ghost \(k=3,m=3\), \(k_*=2\), and \(F_4=K_*\) invariant gives \(f_5\ge4\). The true fifth contrast has support at least two on three cleans, hence visible rank at most two; \(\Gamma=0\), so the silent kernel is exactly \(K_*\) and visible rank two. Exactly as in §1 of the [fourteen-live three-clean proof](../dirk14-fourteen-live-three-mask-three-clean-complete/README.md), each two-clean supported line shows its clean pair consists of actual Gauss roots; all three clean labels are therefore Gauss. Taking genuine linear combinations of their complementary-quintic fifth profiles gives a true \(v_1\in F_5\) equal to \(XP_4\) on **all physical dirties**, where \(P_4=L_7\) divided by the three clean factors (up to monic normalization). The actual grade-five input \((XP_4)(\mathbf c)-v_1-k_0\), \(k_0\in K_*\), is supported solely on the three proper cleans, because the first ghost's value is zero at zero. Its earliest clean commutator has true grade seven and vanishes there, making its actual diagonal zero. Its primitive \(J(XP_4)\) is then zero at that first clean, contrary to the exact 105-role weighted primitive norm in the cited proof. One dirty pair is allowed because the physical dirty profiles agree pointwise; no singleton restriction was needed.

Consequently only the **effective-three** repeated allocations remain:
\[
 \text{first not ghost: }(k,m)=(3,0),(3,3);
 \qquad
 \text{first ghost: }(k,m)=(4,2).
\tag{5}
\]

## 3. The exact fifth mark in (5)

In all three remaining allocations \(F_4\subset K_*\) and
\[
                      f_4=2,\qquad F_5=K_*+\mathbb R w .
\tag{6}
\]
To see this, first-not-ghost \(k=3,m=0\) must have nonzero \(\Gamma\) by the excluded silent case. Its kernel lies in \(K_*\), so \(f_5\le4\); invariant rank-three \(F_4\) would need growth to at least five, while rank-three \(F_5\) would be a unit clock advance of rank-two \(F_4\), keeping it silent, contradiction. Thus \(f_5=4\), with one nonzero \(\Gamma\) direction and silent kernel exactly \(K_*\).

For first-not-ghost \(k=3,m=3\), \(\Gamma=0\) and every nonzero fifth contrast must use all three cleans by the same first-row complementary two-Gauss proof as in §2: the dirty first zero conflicts with the nonzero quintic value at zero, and a literal first weighted clean origin cannot be omitted by a two-Gauss contrast since its ordinary weight times that value is nonzero. Thus its visible rank at most one, \(f_5\le4\); the same invariant/clock-gain argument forces \(f_4=2,f_5=4\), since otherwise the two-debut silent \(F_5=K_*\) case arises. Here \(w\) equals a nonzero polynomial \(P\) of degree at most five on all actual dirty rows and zero at all cleans, with \(P\ne0\) at each of the three clean labels.

For first-ghost \(k=4,m=2\), \(\Gamma=0\) and the universal two-clean fifth gate again gives visible rank at most one. The same rank-three fourth invariant and rank-three fifth unit-gain exclusions give (6), with visible rank one and two clean labels actual Gauss roots. Here \(w\) is their nonzero complementary quintic \(P\) on all physical dirties, zero at both cleans and literal first ghost (and cleared on the genuine \(K_*\)). In particular \(P(0)\ne0\) and \(P\) is nonzero at both cleans. All these steps use only the true cyclic gates of the fifteenth/fourteenth-live census proofs, not singleton dirty assumptions. The two clean-containing allocations in (5) have one physical extra dirty row; the zero-clean allocation has four.

## 4. Exclude every rank-four invariant extension

Suppose \(u=4>k_*=3\). A clock-localized extra invariant vector \(v\) lies at one repeated dirty label \(\sigma\), with all mask entries cleared. By the true local \(d\)-annihilation and \(b\odot v\in d\mathcal P_4\), it has at least two nonzero entries and all ordinary weights on its support vanish, exactly as in §1. Also \(\langle d\odot w,v\rangle=0\) since \(d\odot w\in M_7=\operatorname{Ann}E_6\). Let \(U=K_*+\mathbb Rv\) in (1), so the exterior bands are \(h\mathcal P_1,h\mathcal P_2\) modulo \(U\).

Every dirty local \(E_7\)-trace must have full physical coordinate rank: otherwise a nonzero local covector lies in \(M_6=d\mathcal P_4\), impossible due to its twelve other distinct dirty roots. Local ranks are at most two away from \(\sigma\) and at most three there, from constant, \(v\), \(h\) values. Thus the support size of \(v\) is two or three.

If size two at \(i<j\), the true local \(d\) and \(d\odot w\) annihilations give \(w_i=w_j\) (both actual \(d\) and \(v\) entries nonzero). All \(E_5\) entries agree there by (6). If \(d_i+d_j\ne0\), the [same-clock grade-six shear](../dirk14-degree-six-causal-same-clock-shear/README.md) with parameter \(d_i/(d_i+d_j)\) is fully paid. It creates one more **nonfirst** literal ghost (neither supporting index can be the first pure-zero row), preserves all dirty label pools and the terminal marks, \(C(2)\), and the actual ranks. This gives four effective masks, already excluded by the thirteen-live high-mask theorem.

If instead \(d_i+d_j=0\), then \(v\) is a multiple of their two-row indicator. This can only occur on part of a triple, since every full dirty pool is nonzero by the constant \(D\) in (2). Their head values differ, otherwise all \(E_7\) values agree on the pair (the \(v\) entries agree), contradicting local rank. Modulo \(U\), \(w,Cw\in F_6\) imply \(w\) is a constant multiple of \(h\). Its equal peer values force that multiple zero, so \(F_5=U\). Project causally along \(U\), deleting the three literal axes and the earlier indicator row, and taking the later row difference. The retained scalar base is one everywhere except the single zero-base residual with nonzero projected head; the third member of the triple remains base-live. All other repeated base-live labels have unequal heads by the same local rank argument. The first row and its zero head are retained. As \(F_5=U\), the exact projected scalar primitive errors through grades five/six are affine/quadratic head multiples, and both head advances are quadratic. This is the optional-zero-base full-affine array obstruction of §§3--4 of the [fifteen-live invariant completion](../dirk14-fifteen-live-three-mask-invariant-and-triple-complete/README.md). Its proof permits multiple repeated base-live labels and a residual sharing a base-live clock, including a residual before that proper debut (it counts one root constraint per completed exceptional clock). Thus this branch is also impossible.

If size three, the actual local trace cap shows it is a full dirty triple and all three ordinary weights vanish there. The only count in (5) permitting a triple is first-not-ghost \(k=3,m=0\). Its physical dirty excess four forces exactly two other dirty pairs at distinct labels \(\tau,\rho\ne\sigma\). The first literal row cannot belong to the triple because all supporting \(v\)-entries are nonzero. Modulo \(U\), again \(w\) has a constant \(h\)-multiple \(\alpha h\), by \(w,Cw\in F_6\) and independence of the additional second head power in \(F_7\).

If \(\alpha=0\), \(F_5=U\). Normalize the causal projection along \(U\) as follows. Delete \(K_*\) and the earliest triple axis \(i\); in the two retained triple rows \(j,\ell\) subtract \(v_j/v_i\) and \(v_\ell/v_i\) times the earlier input coordinate respectively. Their scalar bases are \(1-v_j/v_i,\ 1-v_\ell/v_i\). They cannot both be zero, since constant nonzero \(v\) on the triple would violate \(d\)-annihilation against their nonzero numerical pool. The local \(E_7\) trace at the triple has rank three, so its \(1,v,h\) columns are independent and the two projected columns (base and head) independent. Scale every nonzero base coordinate to one by diagonal similarity of the retained array (scaling its base and head by the same nonzero factor). Thus there are either two base-live unequal heads there or one base-live row and a single nonzero-head zero-base residual, possibly sharing the live row's clock and preceding it. All other labels retain their base one and repeated unequal-head property. The first row was not projected out and is a literal zero row at zero of head zero; at least twelve distinct nonzero base-live clocks remain. As \(F_5=U\), the same exact projection budget gives full affine and quadratic scalar laws and quadratic marked advances, precisely the optional-residual full-affine obstruction just cited. Its argument counts arbitrary completed repeats and applies with zero or one residual, so this is impossible.

If \(\alpha\ne0\), use the rank-two \(h\)-band (1) and the thirteen-label profile (2) with \(\deg H\le5\). We have \(H\ne0\) here: if zero, \(h\) is supported on at most the three repeated labels; its first three independent powers modulo \(U\) would make \(h\mathcal P_2\) itself invariant by local interpolation, hence make \(F_7\) invariant, impossible by §1. Since the extra \(v\) is triple-supported, the actual \(w=\alpha h+\lambda v\) off masks agrees with \(\alpha h\) at all singleton dirties. Thus
\[
                     z=H(\mathbf c)-(D/\alpha)w-k_0,\qquad k_0\in K_*,
\]
is supported on the triple and two pairs and is a **genuine grade-five input**: its scalar degree is at most five and its pure part \(w\in F_5\). This saves one full grade compared with a contrast involving an unrefunded sixth head. All weights at the triple are zero. Genuine ordinary scalar/pure pairing with every polynomial \(\varphi\in\mathcal P_8\) is therefore
\[
         \int_0^1 H(x)\varphi(x)\,dx
                          =B_\tau\varphi(\tau)+B_\rho\varphi(\rho)
\]
where the two masses are the actual sums of \(b_i z_i\) on the pairs. The scalar and pure budgets both spend at most thirteen. Consequently \((X-\tau)(X-\rho)H\) is orthogonal to \(\mathcal P_6\); its degree at most seven and \(H\ne0\) make it a nonzero multiple of shifted \(L_7\). But it vanishes at zero: if either pair has clock zero, one factor does; otherwise the literal first dirty origin is singleton and gives \(H(0)=D h_1=0\). The triple cannot contain that first origin because all three supporting entries of \(v\) are nonzero. This contradicts \(L_7(0)\ne0\).

All rank-four invariant extensions in (5) are thus impossible.

## 5. Four exceptional labels in the noninvariant three-mask bands

We are left in (5) with \(U=K_*\). The exact bands and mark are
\[
          F_6=K_*+h\mathcal P_2,\quad F_7=K_*+h\mathcal P_3,
                       \quad w=hR(C),\quad 0\ne R\in\mathcal P_1
                       \quad\text{off }K_* .
\tag{7}
\]
The mark degree follows from \(w,Cw\in F_6\) and the independent next head power. Exterior \(E_7\) values at one clock span constant and head, so any actual numerical multiplicity is at most two, with unequal heads at any pair; otherwise a nonzero local covector in \(M_6=d\mathcal P_4\) is impossible by the twelve other dirty labels.

The seventeen exterior physical rows consist of thirteen distinct dirty labels and four extra rows. Precisely:
* no cleans, first not ghost: four dirty pairs;
* three cleans, first not ghost: one dirty pair and three weighted cleans;
* two cleans, first ghost: one dirty pair, two weighted cleans and the literal first ghost.
The corresponding four exception labels are pairwise distinct. Two dirty additions at one clock, a clean sharing a dirty pair, or a dirty pair at the retained first ghost zero would give multiplicity three. Cleans cannot share one another's labels and none can have the literal first ghost's zero. Individual extras may share singleton dirty labels, which is permitted. Let \(S_4\) be the monic hull of these four distinct exception labels.

From (2) in this rank, \(D\ne0\) is constant and \(\deg H\le4\). We have \(H\ne0\): otherwise the cleared \(h\) is supported on at most four repeated dirty labels (zero on cleans and first ghost), and its four independent powers in \(F_7/K_*\) would force support on exactly four numerical clocks and make \(h\mathcal P_3\) invariant, hence \(F_7\) invariant. This contradicts the general refund. In the clean-containing cases, \(w=P(c)\) on every dirty, so their actual pooled identities give \(RH=DP\) on all thirteen dirty labels, and identically in degree at most five. As \(P\ne0\) at each weighted clean, \(H,R\) are nonzero there. In the first-ghost case \(P(0)\ne0\) likewise gives \(H(0)R(0)\ne0\).

A numerical relation in the genuine \(E_8\) exterior span \(\mathcal P_8+h\mathcal P_4\) now implies \(Dp+Hq=0\) at at least nine singleton dirty labels, hence identically in degree at most eight. Write \(p=HL,q=-DL,\deg L\le4\) because \(D\) is constant. At a repeated dirty pair unequal heads force \(p=q=0\) there, hence \(L=0\); at an individual extra clean or first ghost its head is zero and \(H\ne0\), giving the same condition. Conversely the four exception roots suffice. Thus relation space \(\mathbb R S_4\) is one-dimensional and the rank \(9+5-1=13=e_8-3\) gives the entire true \(E_8\) exterior. All \(h\mathcal P_4\) are genuine \(F_8\).

Exactly as in the [fourteen-live rank-eight refund](../dirk14-fourteen-live-low-mask-invariant-reduction/README.md), every \(F_8\) vector can be written in that span, and subtracting genuine head components and correcting on \(K_*\) leaves a scalar pure polynomial of degree at most eight anchored at zero and orthogonal to \(\mathcal P_5\). This two-dimensional plane is spanned by \(XJ_6^{[x]}, XJ_7^{[x]}\). The known nonzero line \(S_4H\) is absorbed into \(h\mathcal P_4\) and vanishes at every possible proper repeated clock. The two spanning polynomials cannot share a proper root by the positive consecutive-orthogonal-polynomial norm argument. Thus at any chosen proper repeated clock \(r\) we have a scalar line \(S_0\) with \(S_0(r)\ne0\), giving the actual containment
\[
                       F_8|_{\rm ext}\subset h\mathcal P_4+\mathbb R S_0(\mathbf c).
\tag{8}
\]

The only remaining extra guard for repeat chronology is \(R(0)\ne0\) if numeric zero repeats. In the first-ghost case it is already nonzero by \(P(0)\ne0\), and at a repeated weighted clean origin it is nonzero by \(P\ne0\) at the clean. Otherwise a repeated origin is a dirty pair with the literal first dirty. If \(R(0)=0\), its two \(w\)-values agree at zero and their true \(E_5\) profiles agree. The actual \(b\odot h=dQ_2\) (from (3)) gives \(Q_2(0)=0\) at the first dirty \(h_1=0\), so the later peer with nonzero head has zero ordinary weight. Their numerical \(d\)-pool is nonzero since it is the full dirty pool (constant \(D\)). The genuine grade-six causal shear therefore sends the earlier \(d\) to zero, leaving the entire pool on the later row and preserving all original marks and ranks.
* From the zero-clean allocation this creates either a first weighted clean with three literal masks and one clean (excluded by §2's small-clean census), or a fourth ghost which is first and no cleans (also excluded there).
* From the three-clean allocation it creates either a first weighted clean with \(k=3,m=4\), or a first ghost with \(k=4,m=3\). Both have thirteen singleton dirties, already excluded in §2.
Thus every actual repeated origin has \(R(0)\ne0\). Proper repeated roots of \(R\) are not presumed absent.

## 6. The genuine repeat chronology now excludes all four-exception arrays

Principal deletion of the true \(K_*\subset F_5\) gives the same scalar/marked laws as (4) of the [complete fourteen-live three-mask zero-clean proof](../dirk14-fourteen-live-three-mask-zero-clean-complete/README.md):
\[
 Tp-Jp\in h\mathcal P_2\ (\deg p\le5),\quad
 Tp-Jp\in h\mathcal P_3\ (\deg p\le6),\quad
 T(h\mathcal P_2)\subset h\mathcal P_3,\quad Tw\in h\mathcal P_2.
\]
They are genuine pure grade refunds, not order of a smaller array. The retained literal first zero row has head zero. At least twelve distinct nonzero dirty labels exist. All repeated multiplicities are two with unequal heads, and (8) gives the very same genuine grade-eight scalar refund at a proper copied label. We have established \(R(0)\ne0\) whenever zero repeats.

The proof of §§2--4 of the cited three-pair theorem applies to these hypotheses, with only one extra rank check to accommodate **up to four** actual pair labels rather than three:
* No proper copy can complete before fourth, by its actual combined peer scalar primitive through six. If an added origin occurs before fourth, the first three proper heads and actual fourth/fifth explicit diagonals follow by the same marked Vandermonde and four-witness cubic commutators. Otherwise the first four proper heads are live and the fifth explicit by its scalar fourth-hull commutator, even allowing copies after fourth.
* For \(k'\) completed pair labels strictly before the distinct fifth, if \(2\le k'\le4\) take the actual input pairs \(p-hq\) with \(p\in X\mathcal P_5,\ q\in\mathcal P_2\), enforce \(q=0\) on all \(k'\) copied labels and match on the first four proper witnesses. Their dimension is at least \(6+\max(0,3-k')-4\), projection to \(p\) injective by the first three nonzero heads. All prior numerical inputs and images vanish, and the image at the explicit fifth vanishes too. By the cubic primitive error band, equal scalar values on copied peers require the multiplier to vanish at their distinct labels; output rank is at most \(\max(0,4-k')\), strictly smaller than the input dimension. Hence a nonzero \(p\) has \(Jp\) zero at all five proper labels, giving \(Jp=\lambda X^2 V_5\), \(\lambda\ne0\), with double origin root. A completed proper pair among the first four (at least one exists if \(k'\ge2\)) gives \(p=0\) there from its matching equation and \(q=0\), contradictory to the nonzero derivative of the hull primitive. This generalizes the earlier count to four.
* With at most one extra before fifth, the exact early chronology of that packet applies unchanged; an earlier origin uses \(R(0)\ne0\) if the necessary swap past fifth is needed. Thus the original first five are uninterrupted. At least one copy must complete before sixth by the generic uninterrupted-six obstruction. Its first extra cannot be origin, or a donor distinct from fifth, by the actual swap and guarded donor-copy Groebner exclusion of §3 of the cited packet. That latter gate also covers \(R=0\) at a proper donor. An own-fifth copy must be live with normalized \(s=-1\) and is explicit by the same two scalar/adjusted-mark primitive comparisons; this also did not assume \(R(1)\ne0\).
* At that proper copied fifth, the true quartic grade-eight refund (8) applies to the two clock-multiplied probes. The earlier packet forbids any **second** extra before the distinct sixth: the first such second extra of any higher count is either a proper copy giving too many triple roots, or a numeric origin giving incompatible zero quartic multipliers. This uses no constraint on the total number of later copies. Thus its exact sixth cross forces \(M=20,\ z_6=(8-A)/9,\delta_6=0\) on the genuine first-six prefix, with the same hull and reciprocal guards. If \(R(1)\ne0\) both actual fifth taps vanish by the paid moving-mark and scalar commutators, contradicting the exact paired residuals; if \(R(1)=0\), its grade-five scalar interpolation of \((X-1)W\) modulo \(XV\) matches the moving mark on both fifth peers and the entire earlier prefix, and its exact sixth residual is nonzero. Both alternatives have been proved and exactly replayed there.

All comparisons here depend only on numerical scalar/head laws, actual chronological row multiplicities and the true grade-eight containment. Thus they apply equally when a physical copy is a clean or shares the first ghost's numeric origin. No physical rows were identified by numerical label pooling. This eliminates the last three-mask cases in (5).

Combining §§1--6 with the previously sealed effective-four-mask theorem exhausts every thirteen-live allocation in the stated original nonterminal \(C(2)\) rank tuple. This does not assert exclusion of other rank tuples.

## Replay

This is a mathematical rank, scalar-profile and chronology transfer using the exact previously proved primitive, norm and algebraic endpoints. The replay pins the direct endpoint manifests without duplicating their scripts. No new standalone Lean certificate or unrestricted stage bound is asserted.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
