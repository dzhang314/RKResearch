# Three weighted exterior cleans at a zero-pool double: exact blocked chronologies

**Exact scope.** Take a real ordinary width-20 DIRK14 tableau with \((e_6,\ldots,e_{12})=(12,14,15,16,18,19,20)\), \(\dim U=0,\ f_5=3\), hidden cubic and a zero-\(\xi\)-pool active double. There are three ordinary weighted exterior cleans and the one nonfirst unweighted pure axis; in particular there is no literal unweighted exterior ghost. We prove that the proper pole has a nonzero **ordinary** pool and is distinct from the three cleans, that the cleans are non-Gauss, and that only the physical straddles listed below remain. This does not exclude all three-clean doubles, any live-pool triple, or unrestricted width twenty.

## 1. The exact contrasts and the actual support of both primitives

Use §1 of the [active-pole census](../dirk14-width-twenty-low-nineteen-fourth-double-rank-zero-hidden-fifth-three-active-pole-census/README.md#1-protected-local-square-and-the-two-exact-raw-counts), not its triple-only conclusions. The original cyclic support \(R\) consists of fourteen off-pole singletons and two raws at \(\rho\), with physical indices \(i<j\) and opposite nonzero \(\xi_i,\xi_j\). It pays \(Z=K_0=\mathbb R e_s\), \(F_6=K_0+w\mathcal P_3,\ F_7=K_0+w\mathcal P_4\), and the two different actual entries \(w_i,w_j\). Clear the real \(K_0\) coordinate and normalize so that \(v=(C-\rho I)w\), \(v|_I=0\), \(v=P_4(c)\) on \(R\setminus I\), where \(P_4\) is a nonzero polynomial of degree at most four and \(P_4(\rho)\ne0\). Both \(v,w\) vanish at all exterior cleans by the true forward bands. Those clean axes are in \(E_7\), their clock labels are distinct, and an exterior clean with clock 0 is necessarily literal first. This uses only the [common exterior argument](../dirk14-width-twenty-low-nineteen-fourth-double-rank-zero-hidden-fifth-three-regular-reduction/README.md#1-common-hidden-cubic-and-raw-versus-pool-bounds). The nonfirst unweighted \(s\) remains an actual pure axis and is not an exterior clean.

Use \(b\odot v=\xi T_3(C)\in M_4\), \(\deg T_3\le3\), paid by the grade-four pairing. Since \(v_i=v_j=0\) and \(\xi_i,\xi_j\ne0\), \(T_3(\rho)=0\), with no assumption on \(b_i,b_j\). The actual contrast \(bP_4(C)-\xi T_3(C)\) is zero on \(R\setminus I\); it equals \(b_\ell P_4(\rho)\) at each pole raw, and \(b_\ell P_4(c_\ell)\) at each exterior clean. Define \(\beta=b_i+b_j\), their ordinary output weight sum, not the zero signed pool. The whole contrast gives, for \(\deg p\le9\),
\[
 \int_0^1 P_4(x)p(x)\,dx
    =\sum_{\ell\ {\rm clean}} b_\ell P_4(c_\ell)p(c_\ell)
                 +\beta P_4(\rho)p(\rho).
\tag{1}
\]
Indeed the budgets are \(4+9=13,\ 3+9=12\), and \(M_4=\xi\mathcal P_3(C)\) gives the signed moments of \(\xi\) through twelve. The ordinary pairing \(b\odot w\in M_6=\xi\mathcal P_5(C)\) at grade \(6+7=13\) separately gives \(b_i w_i+b_jw_j=0\). Since the \(w\) entries are unequal, if \(\beta\ne0\) and \(b_j=0\), then \(b_i=\beta\ne0,w_i=0\). If \(b_j\ne0\), then \(w_i\ne0\). These are ordinary-weight conclusions, not consequences of signed cancellation alone.

For a **forward** polynomial \(D\) of degree at most two, use the actual input
\[
                       D(C)\bigl(P_4(c)-v\bigr)
\tag{2}
\]
and clear the \(s\) entry by the real pure axis. This is grade at most six with scalar primitive \(J[DP_4]=\int_0^x D P_4\); its error lies in \(F_7\). Its actual support is only the exterior cleans and the two pole raws for which the displayed value is nonzero. Every possible off-pole \(R\) origin is already zero in (2). A factor \(x\) kills the literal weighted origin if present; a factor \(x-\rho\) kills **both** pole raws. If the input vanishes through a physical exterior-clean receiver, that row's primitive is zero, since the pure error vanishes there. If it vanishes through both physical pole raws, take their \(b_i,b_j\)-weighted reads: their pure errors cancel by the \(w\) relation, so \(\beta\ne0\) makes the primitive zero at \(\rho\). At a single first pole raw with \(w_i=0\) the pure error also vanishes there, even if the second pole raw is later.

For a **reverse** polynomial \(D\) of degree at most one, use the actual covector
\[
             h_D=b\odot D(C)P_4(C)-\xi\odot D(C)T_3(C).
\tag{3}
\]
The scalar degree is at most five and the mark \(\xi D(C)T_3(C)\) lies in \(M_5\) with degree at most four. Therefore \(A^\mathsf{T}h_D-b\odot J^{\rm rev}[DP_4](c)\in M_6\), where \(J^{\rm rev}f(x)=\int_x^1 f\). To see the grade directly, test the scalar part against any grade-at-most-seven rooted stage column. In \(b^\mathsf{T}(D P_4)(C)A\phi\) the grades are at most \(5+8=13\), and for \(b^\mathsf{T}J^{\rm rev}[DP_4](C)\phi\) they are at most \(6+7=13\). The exact polynomial integrals agree by Fubini. The subtracted \(M_5\) mark advances into \(M_6\) since \(A E_7\subset E_8\). Thus the standard reflected primitive test here uses the actual transpose, not a sign-normalized or pooled tableau.

The support of (3) is only **weighted** clean or pole raws (with \(D\) factors possibly killing entries); at the pole this uses \(T_3(\rho)=0\), not an assumption that its axes are in \(E_7\). If all remaining supports are strictly earlier than a weighted exterior receiver \(t\), lower triangularity gives zero transposed output at \(t\), and the \(M_6\) error is zero there since \(\xi_t=0\). This pays the true reverse primitive at \(t\). If all remaining supports precede **both** pole raws, both transposed outputs are zero. Summing the two error entries, without multiplying them by another weight, kills the error since \(\xi_i+\xi_j=0\) and \(M_6=\xi\mathcal P_5(C)\). This pays the scalar reverse primitive at \(\rho\) since its remaining coefficient is \(\beta\ne0\). In particular a lone later weighted pole raw must not be treated as a complete reverse pole read.

## 2. Nominal labels and the zero pole

If \(\beta=0\) or the pole shares a clean clock, (1) has at most three supported labels, all exterior clean labels. At most two is impossible: for their hull \(B\) use \(p=B^2P_4\) (degree at most eight) to force \(\int (BP_4)^2=0\). With exactly three, their hull times \(P_4\) lies on the \(L_7\) line by orthogonality to \(\mathcal P_6\). Thus all three exterior labels are proper Gauss. The literal first zero is then in \(R\), since it is neither a clean nor the nonfirst \(s\). If \(\rho\ne0\), its true pure value forces \(P_4(0)=0\), impossible by the same Gauss factorization. If \(\rho=0\), use \(D=x(x-a)\) at the earliest physical clean \(a\); it kills the complete pole and the actual receiver. Writing \(u,t\) for the other two distinct clean labels, its primitive is proportional to \(J[xL_7/((x-u)(x-t))](a)\), forbidden by the [fixed 105-role Gauss gate](../dirk14-width-twenty-deficient-twelfth-low-nonplateau-complete/README.md#2-fixed-gauss-and-three-later-gates). Thus \(\beta\ne0\) and the pole clock is distinct from every clean clock.

Let \(B\) now be the hull of the three cleans and distinct pole. By (1), \(BP_4\in\operatorname{span}(L_6,L_7,xL_7)\). The actual clean reciprocity in [the exact clean source, §1](../dirk14-width-twenty-deficient-twelfth-low-nonplateau-complete/README.md#1-the-exact-profiles-available-at-the-weighted-clean-rows) applies to the three **exterior** axes, not to a pole axis: these weighted clean axes are in \(E_7\) and their scalar models use the ordinary \(E_7\) Gram and the literal first anchor. Consequently the cleans are either all Gauss or all non-Gauss.

If all three are Gauss, one such root kills the \(L_6\) coefficient of \(BP_4\). Thus \(BP_4=L_7\) times a nonzero affine factor, up to a nonzero common scale. If \(\rho\) is Gauss, it is nonzero and the literal first is in \(R\) off the pole; \(P_4(0)=0\) forces this affine factor proportional to \(x\). At the earliest physical clean \(a\), (2) with \(D=(x-\rho)(x-a)\) then gives the fixed Gauss gate, using the other two cleans physically later. If \(\rho\) is not Gauss, the affine factor is proportional to \(x-\rho\), so \(P_4(0)\ne0\). Then the literal first cannot be off-pole in \(R\), so \(\rho=0\), and \(D=x(x-a)\) gives the same gate. No ordering by numerical size was assumed.

If all three are non-Gauss, let \(\Lambda\) be the **clean** reciprocity parameter (not a first-three primitive multiplier), and put \(H=(L_6+L_7)/x\). They satisfy \(L_6(a)/L_7(a)=\Lambda a-1\) at each clean label. Substituting at two distinct clean labels in the span \(L_6,L_7,xL_7\) gives
\[
                  BP_4\ \propto\ x(H-\Lambda L_7) .
\tag{4}
\]
A proper nominal label is then a root of \(H-\Lambda L_7\), not a Gauss root since \(H,L_7\) have no common proper root. If \(\Lambda\ne0\), \(H\) is nonzero at each such proper label.

In the case \(\rho=0\) all three cleans are proper (distinct from \(\rho\)). The literal first zero is the earlier pole and its true \(w_i=0\). Hence \(w_j\ne0\) and \(b_j=0\), so the entire nonzero **ordinary** pole contribution is at the literal first. Write \(r,a,t\) for the clean clocks in physical order. Use \(D=x(x-r)\) at \(r\). If \(\Lambda=0\) this gives the [fixed 60-role \(H\) gate](../dirk14-width-twenty-deficient-twelfth-low-nonplateau-complete/README.md#2-fixed-gauss-and-three-later-gates). If \(\Lambda\ne0\), it gives equation (3) of [the paired endpoint](../dirk14-width-twenty-deficient-twelfth-low-nonplateau-complete/README.md#3-the-last-origin-clean-case) because \(P_4\propto(H-\Lambda L_7)/[(x-r)(x-a)(x-t)]\). In reverse take \(D=x-t\) in (3) of this packet. Its only possible supports are earlier clean \(r,a\) and the literal weighted pole; the other pole raw has zero ordinary weight and zero signed mark. The true last-clean primitive at \(t\) is therefore equation (4) of the paired endpoint, proportional to \(\int_t^1 Q_r(x)/(x-a)\,dx\), where \(Q_r=[L_7(r)H-H(r)L_7]/(x-r)\). Both equations have exactly the three distinct proper labels and nonzero \(H(r)\) required there. This excludes \(\rho=0\).

## 3. All three cleans proper

Now \(\rho\ne0\) and all three cleans are proper. Let \(a\) be the earliest physical clean, with the other two physically later. If \(\Lambda=0\), using \(D=(x-\rho)(x-a)\) at \(a\) always kills the entire pole. Its scalar primitive is the fixed 60-role \(H\) gate at \(a\), so this is impossible.

If \(\Lambda\ne0\) and both pole raws precede \(a\), use \(D=(x-\rho)\mathcal P_1\) through both pole raws, followed by their ordinary weighted read. The three physically later cleans provide the three proper labels after the receiver \(\rho\). If both pole raws follow \(a\), use \(D=(x-a)\mathcal P_1\) at \(a\), with the two other cleans and the pole as the three later nominal labels. Both choices give exactly the [real three-later gate](../dirk14-width-twenty-deficient-twelfth-low-nonplateau-complete/README.md#2-fixed-gauss-and-three-later-gates), with the necessary two scalar primitives, proper \(r\), nonzero \(H(r)\), and the actual quotient of \(H-\Lambda L_7\). This invocation concerns only the necessary scalar test, not an identification of the physical pole with an exterior clean axis. If \(i<a<j\) but \(b_j=0\), then \(w_i=0\); use the first of these same forward supports at actual \(i\) alone. The three cleans are all later than \(i\), and the whole pole is killed. The very same gate applies. Thus in the all-proper allocation we retain only \(i<a<j,\ b_j\ne0,\ \Lambda\ne0\).

## 4. The weighted literal origin

Let the physical clean order be \(0,a,t\), where \(a,t\) are proper; \(\rho\) is distinct and proper. Again \(P_4\propto(H-\Lambda L_7)/[(x-\rho)(x-a)(x-t)]\). The first forward primitive needed is at a proper nominal label, with both other proper labels supplying the divisor, and has the factor \(x\) to kill the actual literal origin.

* If both pole raws precede \(a\), use \(D=x(x-\rho)\) and the ordinary summed pole read; the forward receiver is \(\rho\).
* If both follow \(a\), use \(D=x(x-a)\) at \(a\); the forward receiver is \(a\).
* If \(i<a<j\) and \(b_j=0\), use \(D=x(x-\rho)\) at actual \(i\), with \(w_i=0\); the forward receiver is \(\rho\).

For \(\Lambda=0\), each listed forward primitive contradicts the fixed 60-role \(H\) gate outright. For \(\Lambda\ne0\), each is equation (3) of the paired endpoint. When its receiver is \(\rho\), the weighted pole raws are strictly before \(t\). The reverse at \(t\) with \(D=x-t\) uses support only at literal clean 0, clean \(a\), and any weighted pole raw strictly before \(t\); it gives precisely the reverse equation (4) so the paired test excludes these cases.

When its receiver is \(a\), there are two possible reverse endpoints:
* If all weighted pole raws precede \(t\), take \(D=x-t\) at \(t\) as above. Its scalar integral is \(Q_a(x)/(x-\rho)\), up to nonzero scale, from \(t\) to 1. An unweighted later pole raw does not interfere because its ordinary contribution and its signed mark in (3) are both zero.
* If both pole raws follow \(t\), take \(D=x-\rho\) and use the summed reverse read across both poles. All three exterior supports are physically earlier, and the signed \(M_6\) errors cancel by the zero \(\xi\) pool. Its scalar integral is \(Q_a(x)/(x-t)\), up to nonzero scale, from \(\rho\) to 1.

Either is again exactly equation (4), using respectively \(t\) or \(\rho\) as the terminal nominal label of that scalar test. This proves the exclusions without treating a single later weighted pole as a usable summed reverse endpoint.

## Remaining physical cases

Here inequalities with a clock symbol denote the actual index of that exterior clean. All retained cases have a proper non-Gauss pole distinct from the cleans, \(\beta\ne0\), and a nonzero **ordinary** weight \(b_j\) at the later pole.

| Exterior allocation | Exact remaining physical guards |
| --- | --- |
| Three proper cleans, earliest \(a\) | \(\Lambda\ne0,\ i<a<j\). |
| Weighted literal zero, \(0<a<t\) in physical order, \(\Lambda=0\) | \(i<a<j\). |
| Weighted literal zero, \(0<a<t\) in physical order, \(\Lambda\ne0\) | \(i<a<j\), or \(a<i<t<j\). |

In the first row count, any actual additional off-pole origin in \(R\) is allowed. In the weighted-origin rows, the notation \(0<a<t\) does not impose the numerical size of \(a,t\). The two last straddles are not resolved by the reverse probes: a nonzero weighted entry can survive on their wrong side. All exact arithmetic is inherited from the named gates; this packet adds only the explicit support transfer and does not claim a further rank or stage-count bound.
