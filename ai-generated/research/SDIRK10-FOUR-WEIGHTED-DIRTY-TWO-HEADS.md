# Four weighted dirty labels: two-head obstruction without Gauss poles

**Result.** Suppose a real strict 15-stage SDIRK tableau has ordinary rooted order at least 10. Assume it has at least six distinct numerical abscissae among its individually weighted rows, every one of these labels has nonzero pooled weight, and exactly four of these labels have a nonzero quadratic defect at an individually weighted row. Each such label has one common nonzero defect on all its individually weighted dirty rows. If these four values are not the reads of a quadratic in the abscissa, then there are exactly six nonzero pooled labels, with exactly one individually zero weight, at a physical stage among the first four. In particular seven nonzero pooled labels under the stated four-dirty/nonquadratic assumptions are impossible. This excludes the all-active slice and restricts this six-pool slice; it does not assert that the remaining early dead case, quadratic branch, any zero pooled weighted label, or the unrestricted 15–17 stage interval is closed or changed.

## Genuine weighted carriers and the reflected active suffix

Normalize \(L=A/\gamma,\ x=L\mathbf1,\ X=\operatorname{diag}x,\ Y=\lambda I-X,\ \lambda=1/\gamma,\ q=b^\top,\ N=L-I\). Put \(g=Lx-x^2/2,\ G=\operatorname{diag}g,\ M=XL-LX-L^2,\ K=qM\). Weighted means \(q_i\ne0\), dirty means \(g_i\ne0\). Multiplying abscissae or all defects by their common nonzero normalization does not change quadratic interpolation. Use the genuine saturated forward and dual flags \(E_j,F_j,D_j\) of the tracked width-15 Gauss-clock proof, before any Gauss specialization: \(F_3=ME_1\), \(F_4=ME_2\), \(\dim E_8=\dim D_8=15\), \(\dim\operatorname{Ann}E_5=4\), \(\dim\operatorname{Ann}E_6=2\), \(\dim\operatorname{Ann}E_7=1\), and \(qL=qY\). In particular \(D_2M=\operatorname{Ann}E_5\), \(D_1M=\operatorname{Ann}E_6\). These are rank and order identities, not quadrature-node assumptions.

The true grade-\(2j\) weighted powers \(qg^j\) for \(j=1,2,3\) can be marked through degree \(9-2j\); degree-three cardinals on precisely the four weighted dirty labels therefore zero all their individual pooled values on those labels. Every such label has at least three individually weighted sites: zero first and second defect moments on one or two sites force all active defects zero unless the entire pooled mass there is zero. Thus at least \(m+8\) sites carry individual weights for \(m\) weighted labels. In particular \(m=6\) or \(7\), with at most one extra site beyond this minimum. For a minimum triple, the first three moments give a Vandermonde on the distinct nonzero defect values (multiply its columns by those values). Each nonzero-defect subgroup has weight sum zero, requiring at least two of its nonzero-weight sites. Nonzero pooled mass then requires a clean site, so there are two equal dirty reads with opposite weights and one clean. If there is a four-active dirty fibre, all other fibres already have zero fourth defect moment, so the paid global \(qg^4=0\) gives its own zero fourth moment. Four powers give the same Vandermonde argument: it has clean mass and only one distinct nonzero dirty value, with its two **or three** individually weighted dirty weights summing to zero. No claim of a pair is made when there are three such copies.

Now \(K\) and \(qG\) are nonzero in \(\operatorname{Ann}E_7\), so \(K=\eta_0 qG\) for a nonzero scalar. Let \(K_i^{\rm fib}\) be the restriction of \(K\) to its \(i\)-th weighted dirty numerical label. The four rows \(K,KX,KX^2,qG^2\) are in \(\operatorname{Ann}E_5\) and expand in the four disjoint supported \(K_i^{\rm fib}\). Their coefficient determinant is, up to the nonzero factor \(\eta_0^{-1}\), the four-label determinant of \((1,x,x^2,g)\). Hence \(\operatorname{Ann}E_5\) is exactly the span of the four \(K_i^{\rm fib}\). In particular it vanishes at every individually weighted clean coordinate. The same determinant gives \(F_4=GE_2=\operatorname{span}(g,Xg,X^2g,g^2)\) forward, so every clean site has zero grade-four defect reads. We use neither individual positivity nor any orthogonal-polynomial identity of the pooled clocks.

Reflect a consecutive active physical suffix by its true normalized adjoint, \(\widehat L=B^{-1}L^\top B\) on that block with reverse order, where \(B\) is the actual weight diagonal. Its clocks are the reads of \(Y\) by \(qL=qY\). Its quadratic defect is \(\widehat g_i=-K_i/(2q_i)=-(\eta_0/2)g_i\). The reflected \(\widehat M\) is the corresponding weighted transpose of \(M\). On weighted clean reverse rows it kills \(1,\widehat x,\widehat x^2,\widehat g\) by the four independent dual rows \(qY^j M\) for \(0\le j\le2\) and \(KM\) in \(\operatorname{Ann}E_5\). The actual reverse quartic defect \(\widehat L\widehat x^3-\widehat x^4/4\) there is likewise zero by the true dual row \(qY^3L-qY^4/4\in\operatorname{Ann}E_5\). This uses scalar adjoint primitives against \(E_5\), not ordinary reflected rooted order.

The last stage is active or deletes. The penultimate is active or its sole later raw tap is zero by \(qL=qY\), so it also deletes. Padded duplicate active reflected strict rows are impossible by full \(D_8\): their normalized dual word reads agree under induction in \(L,Y\), giving a dual-null column with the two nonzero weights divided out. The first two actual reflected clocks therefore differ. The restriction of \(D_1M\) to them is invertible by the negative-unit triangular \(\widehat M\) and the two distinct pure reads. Thus the genuine grade-three rows
\[
 q[L,M]=0,\qquad K(Y-I)=\widehat\kappa KN,\qquad
 \widehat\kappa=1+2(\widehat x_2-1)-(\widehat x_2-1)^2
\]
hold globally: their differences vanish on these two reads. They are paid against \(E_6\). Since \(K\) has four different labels in its support, \(\widehat\kappa\ne0\).

If the next reverse position were dead with active successors, use the strict raw functional \(\Lambda(F)=\sum_{j>i}q_j L_{ji}F_j\) on those successors, and set \(\xi=Y_{ii}\). Consistency and \(K_i=0\) give \(\Lambda(1)=0,\ \Lambda(\widehat x)=-K_i/2=0\). With two distinct active reads these alone delete a dead third. The actual first three reflected active clocks are distinct by the low-grade calculation below. A dead fourth also gives \((KN)_i=-2\Lambda(\widehat g)=0\) and
\[
 q[L,M]_i=\Lambda((\xi+1)\widehat x-\tfrac32\widehat x^2+\widehat g)=0.
\]
For the latter sign, \(q[L,M]_i=\xi(qYL)_i-2(qY^2 L)_i+(qYL^2)_i\), and \((qYL^2)_i=\Lambda(\widehat x+\widehat L\,\widehat x)\) includes the physical dead unit diagonal. The three distinct pure reads give zero raw taps, deleting a dead fourth as well. All deletions contradict the unconditional 15-stage floor and need not preserve a numerical abscissa census. Consequently the last four physical weights are nonzero; no dead weight was divided out.

## Each active head uses exactly the four dirty labels

The forward low-grade comparison \([L,M]\mathbf1=0,\ (X-I)g=\kappa Ng,\ \kappa=1+2u-u^2,\ u=x_2-1\), is proved by the injective first-two restriction of \(F_3=ME_1\). The first two clocks differ or their padded strict rows duplicate. Here \(\kappa\ne0\) since \(g\) has at least four different supported clocks. In reverse the preceding two global dual identities give the same literal local comparisons with the reflected quantities. In either head write \(x_1=1,x_2=1+u\), and \(x_3=1+w\). The commutator read is \(L_{32}u(2u-w)=0\). If the mutual tap is nonzero the head is AP, \(w=2u\); exact third taps give \(L_{32}H=2u(3u-2)\) with \(H=-2+u+4u^2-u^3\). This pays \(H,3u-2\ne0\), since \(H(2/3)=4/27\). If the tap is zero, two repeat targets would give padded duplicates; the second comparison then gives equal second and third defects and \(x_3=3-u\), STAR. In particular all first three clocks in either head differ. Both end heads use the physical triangular order, regardless of numerical clock ordering.

The first two are dirty (\(1/2,\kappa/2\)). A clean third would have zero \(M(1,x,x^2)\) read at three distinct clocks, contradictory to the negative diagonal (apply \(M\) to the quadratic zero on the first two clocks). For the fourth the true grade-three comparisons give \(Lg=H_1(x)g,\ Lx^2-x^3/3=2(x+H_1(x))g/3,\ H_1(t)=1+(t-1)/\kappa\). If \(U(t)\) is the true quadratic on the first three defects, \(m=\mu U,\ \mu=J-I\), \(B(t)=H_1(t)-1-U_1-\tfrac23(t+H_1(t))U_2\), the true fourth with clock \(v\) satisfies \(B(v)g_4=m(v)\) from the strict null \(N(g-U(x))=0\) there. A repeated dirty **weighted** fourth has the same \(g\) as the earlier copy by the fibre result; equality of the strict pure targets for \(1,x,x^2\) forces its padded row to coincide. A repeated clean fourth instead makes the four-by-four read of \((1,x,x^2,g)\) invertible (subtract the different defect at the repeat), so its nonzero diagonal \(M\)-row cannot kill it. A fresh clean fourth must have \(U(v)=m(v)=0\) by the same four-read argument and the fourth scalar equation.

For either head let \(T(t)=(t-1)(t-1-u)(t-x_3)\). The exact identity \(m-BU=\eta T\) has \(\eta=2/(3\kappa)\) in STAR and \(-u^3(u-2)(u-1)^2/(3\kappa H^2)\) in AP. These follow by expansion from \(U=2t-1-t^2/2\) in STAR and the added AP correction \((3u-2)(t-1)(t-1-u)/H\). A fresh clean fourth would thus require AP \(u=1\) or \(2\). At \(u=2\), \(U=1/2\) has no root. At \(u=1\), \(U=t/2\), so \(v=0\). Its true strict pure moments \(N1,Nx,Nx^2\) are \((-1,0,0)\); \(x^3=6x^2-11x+6\) on its three predecessors \(1,2,3\), so its actual grade-four defect \(Lx^3-x^4/4=-6\) cannot vanish. This excludes a clean fourth in either head. For a fresh dirty fourth on the weighted quartet, \(g_4-U(v)\ne0\) by nonquadraticity. AP \(u=1,2\) are then excluded too: \(B=(t-2)/2\) respectively \(B=t-1\) is nonzero at a fresh fourth and \(m=BU\) identically.

Assume now all first four physical rows are active. The two literal end quartets therefore each read the same four dirty numerical labels, all distinct in each quartet. The reverse scale is \(\lambda=1+x_{\rm terminal}\). At every paired label the reverse and forward defects have one common proportionality constant \(-\eta_0/2\), whether or not some middle dirty fibre has a third copy.

## Small exact comparison of the two heads

Label the forward quartet \(1,1+u,z,v\), with \(z=1+2u\) or \(3-u\). Choose ordered reverse triple \((a,b,c)\) of original labels among these four. Its reflected clocks are \(1,1+a-b,1+a-c\). The relevant AP or STAR equation on the original labels is \(c-2b+a=0\) or \(b+c-2a+2=0\). If the reverse triple includes \(v\), its coefficient there is a nonzero integer; solve \(v\) as an affine function of \(u\). The two shared old labels pay a cross of their actual defect ratios, and the remaining pair of fourth scalar reads pays two further comparisons of the same ratio. Explicitly write the first-three defect bank as numerators \((h,\kappa h,\kappa)\) in STAR (\(h=1\)) or \((h,\kappa h,-\kappa D_3)\) in AP (\(h=H,\ D_3=4u^3-12u^2+3u+2\)), each over \(2h\). The earlier strict third formula gives these reads. Use \(B^\#=6\kappa h B,\ m^\#=6\kappa h m\) as exact polynomial arrays. For a shared index \(i\), bank numerators \(f,r\) in the forward and reverse directions, and the original head index \(j\) omitted by the reverse triple, the two cleared fourth comparisons are
\[
 B_F^\#(v)r_v f_i-2h_F m_F^\#(v)r_i=0,\qquad
 B_R^\#(\lambda-x_j)r_i f_j-2h_R m_R^\#(\lambda-x_j)f_i=0 .
\]
No \(B\) is inverted. In the same-set triples retain the explicit geometric equation and all shared defect crosses. The only necessary extra condition is the AP triple with the opposite endpoint first in reverse. Both spacings then equal \(u\); the common middle defect \(\kappa/2\ne0\) makes the scale one and equal end defects make \(U(\lambda-X)=U(X)\). Also \(T(\lambda-X)=-T(X)\). Summing the two actual fourth identities written as \(B(g-U)=\eta T\) forces \(B(1+u)=0\), since \(g_4-U(v)\ne0\). Include its cleared numerator in this role only.

The small checker computes the gcd of the indicated polynomial rows over \(\mathbb Q[u]\) and removes only factors supported where a paid guard vanishes. Guards are \(\lambda\ne0\), distinct relevant clocks, nonzero \(\kappa\) in both directions, and for AP the already paid \(H,3u-2,D_3,u-1,u-2\ne0\). The \(D_3\) guard is the actual dirty third. Six configurations have an identically forbidden clock equality or guard. For each of the other 66 different triples and all 24 same triples the retained gcd is constant; largest raw gcd degrees are \(5,1\). No reduction or leading-degree inference is required. This closes the two active head hypothesis. Counting \(m+8\) now shows precisely six pools and one zero weight before or at stage four as claimed.

**Exact replay.** The sibling checker has 2,891 bytes and SHA-256 `1f3488ab3a08160c21fb7f9347f02070f933618d53615f2c05af0abbcc54e556`. Run `python3 -B sdirk10-four-weighted-dirty-two-head-check.py` with SymPy and assertions. Exit zero, empty stderr, stdout SHA256 `ca10717d408c2664347f33720ac7e95d07a681e79cf678f5cdf4fb6bfc2b4930`. The replay is a small independent rational head comparison, not a fork or alteration of the historical five-Gauss verifier.

## Extension to cancelling weighted labels

Drop the no-cancelling-weighted-label premise of the audited two-head proof, retaining **at least six nonzero pools**, exactly four weighted dirty labels, and the nonquadratic condition on their common nonzero weighted dirty defects (whose existence is proved below). Its conclusion is unchanged: exactly six nonzero pools and exactly one physically dead stage among the first four. In particular seven nonzero pools are excluded under these nonquadratic four-dirty hypotheses regardless of cancelling weighted labels elsewhere. The two-head checker and its exact result are unchanged.

Let \(m\) count nonzero pools, and let \(r\) count the nonzero pools among the four weighted dirty labels. The degree-three cardinals on the weighted dirty labels kill each pooled \(qg,qg^2,qg^3\): \(g^j\) is grade \(2j\), and all its potentially nonzero weighted terms lie on those four labels. A dirty nonzero pool needs at least three individually weighted stages, by the first two defect moments. A cancelling weighted dirty label needs at least two, irrespective of the moments. The other \(m-r\) nonzero pools each require one. Therefore at least
\[
                  3r+2(4-r)+(m-r)=m+8
\]
stages are individually weighted. In particular \(m=6\) or \(7\), with at most one extra weighted stage over this lower count. Any all-clean cancelling weighted label would use at least two extras, so none occurs. Labels occupied solely by dead stages remain unrestricted.

At a minimum cancelling dirty pair, the two nonzero weights are opposite, and pooled \(qg=0\) forces their equal nonzero \(g\). At an exceptional cancelling dirty triple, use the actual three local moments of \(g^0,g,g^2\), zero including the cancelling total. A Vandermonde on its at most three distinct defect values kills the weighted sum at every defect value. Every occupied defect subgroup needs at least two nonzero individual weights; a triple can therefore contain only one nonzero dirty defect value. No fourth stage can be added to a cancelling dirty pair within the count.

The nonzero-pool groups are the same as in the audited proof: three minimal stages give at most three nonzero defect values, whose individual subgroup masses are zero by the moments of \(g,g^2,g^3\) (an invertible Vandermonde times the nonzero defect factors). Nonzero total mass requires at least one weighted clean, so the two dirty stages have one nonzero common \(g\). With an exceptional four-stage nonzero-pool dirty group, every other dirty group is minimal, cancelling or noncancelling, and already has zero pooled \(qg^4\). The genuine unmarked \(qg^4=0\) gives the fourth moment on that exceptional group. The same Vandermonde leaves at least one weighted clean and at most three weighted dirty; all dirty copies share one nonzero defect with weighted sum zero. This includes three dirty copies, not only a pair.

Thus \(K=\eta_0 qG\), its four disjoint label components and the common defect value at each label are exactly the ingredients used after the census in the audited two-head proof. The pairings, four-label determinant, forward and reflected actual head comparisons, raw deletions, and rational gcd check do not use the pooled masses. If the initial four are active, both heads still read the same four dirty labels; if there is such a tableau their comparison forces the single early zero individual weight. Source SHA remains 1f3488ab3a08160c21fb7f9347f02070f933618d53615f2c05af0abbcc54e556. This addendum does not address a quadratic defect profile on the four labels, fewer nonzero pools, or the residual early-dead case.

## Four weighted dirty labels: the early-dead forward AP head keeps full degree

**Result.** In the audited real, strict 15-stage, rooted-order-at-least-10 four-weighted-dirty-label chart with at least six nonzero pools and nonquadratic common defects on those four labels, the literal forward \(V_4=(1,x,x^2,g)|_{1,\ldots,4}\) is invertible, and the lost AP spacings \(u=1\) and \(u=2\) are impossible. Cancelling weighted labels are allowed by the separate proved census. In particular the remaining six-pool early-dead branch is regular: \(\eta\ne0\) in \(m-BU=\eta T\). The proof does not exclude regular first-four repeats involving the dead stage, or the regular fresh fourth.

Use the normalization and rank/chronology of the audited four-label proof: \(L=A/\gamma,\ x=L\mathbf1,\ X=\operatorname{diag}x,\ N=L-I,\ g=Lx-x^2/2,\ G=\operatorname{diag}g,\ M=XL-LX-L^2,\ K=qM\). There are exactly six nonzero pools and exactly one dead row among the actual first four. The minimum count gives exactly two individually weighted dirty rows at each of the four dirty labels, with the same nonzero \(g\) there, and six weighted clean rows at distinct labels. The last four physical rows are individually weighted, dirty, and read the four different labels. We use the first-four proof's \(F_4=GE_2=ME_2\), \(\kappa\ne0\), and the true proportionality of the reflected defects \(\widehat g=-\eta_0 g/2\) on that active suffix. Forward and reverse heads are literal STAR/AP in the first three, and those clocks are distinct. The fifth-row calculation below uses **forward** \(F_4\); no reflected rooted order is assumed.

The first four forward stages are dirty even if one is dead. The true clean fourth exclusion in the base proof did not use the weight of that fourth: a repeated clean read would make \(V_4\) invertible and could not have zero \(M E_2\) read; a fresh clean fourth similarly needs \(U(v)=m(v)=0\). When \(\eta=0\) this would be AP \(u=1\) at \(v=0\), with true quartic error \(-6\), or AP \(u=2\) where \(U=1/2\) has no zero. So the first four have three weighted dirty occurrences, necessarily of distinct labels: their matches are already in the last four. Only one more weighted dirty occurrence lies between these two windows.

Write \(v=x_4,\ f=g-U(X)\mathbf1\), where \(U\) is the true initial quadratic defect interpolant and \(m=\mu U,\ \mu=J-I\), as in the base proof. At every stage the actual strict primitive is \(Nf=B(X)g-m(X)\mathbf1\). In particular its fourth read is zero and gives
\[
                   B(v)f_4=\eta T(v),\qquad
 T(t)=(t-1)(t-x_2)(t-x_3).
\]
If \(f_4=0\) and \(\eta\ne0\), \(v\) is an earlier clock with the same actual defect, hence the same strict \(N1,Nx,Nx^2\) targets by the true cubic relations. The three distinct earlier clocks solve these targets uniquely, giving a padded duplicate, impossible. Since \(f_4=0\) is exactly the singular-four-read condition, it remains to exclude \(\eta=0\). The audited formula for \(\eta\) pays this only in AP with \(u=1,2\). In these two cases respectively,
\[
\begin{array}{c|c|c|c}
u & (x_1,x_2,x_3)&U(t)&B(t)=c(t-a)\\ \hline
1 &(1,2,3)&t/2 &(t-2)/2\\
2 &(1,3,5)&1/2 &t-1 .
\end{array}
\]
In either case \(m=BU\) identically, so \(Nf=B(X)f\), including at the physical dead row.

### Actual weighted quartet when \(u=1\) or \(2\)

**Singular fourth.** If \(f_4=0\), the fourth clock is fresh within the true first four, since an old clock with equal defect would give the same padded duplicate. Let \(e\) be the time of the remaining weighted dirty occurrence before the terminal four. All actual rows from five through \(e-1\) are weighted clean. Inductively \(f\) is zero there: if all earlier reads are zero, \((Mf)_i=-f_i\), whereas \(Mf\in F_4=GE_2\) has a zero clean read. At \(e\) the grade-two \(f_e\ne0\), since the other three weighted dirty labels already read \(U\) and the four weighted defects do not fit a quadratic. Still \(Nf_e=0\) by strictness, forcing \(B(x_e)=0\), or \(x_e=a\). This label did not yet occur with nonzero weight, so its first-three physical copy is the sole dead row. Thus the weighted quartet is the old three labels plus one distinct new label. On the old label \(a\) the weighted defect differs from the old dead \(U(a)\); all three other weighted dirty labels read \(U\).

**Nonsingular fourth.** If \(f_4\ne0\), strict \(Nf_4=0\) forces \(x_4=a\), a repeat of an old numerical clock with a different \(g\). Because two weighted dirty copies at one label have equal \(g\), this pair has the sole dead row. If fourth is dead, the old first three are all active and read \(U\), and the fourth weighted dirty label has an as-yet unknown defect. This is the same four-label set with only its **new** label exceptional (the physical fourth being a dead old repeat).

If the old stage at \(a\) is dead and fourth is weighted, \(g_4\ne0\). The actual first-three null line in \(F_4=GE_2\) gives
\(Mf=-Gf/g_4\): both are true grade-four defects zero on the first three and their fourth reads are \(-f_4\). Here the first-four \(V_4\) is invertible, with these four dirty reads, so this comparison is injective. From \(Nf=c(X-a)f\) we get
\[
 Mf=\Theta(X)f-(1+1/c)N^2 f,\qquad
 \Theta(t)=c(t-a)^2-2c(t-a)-1 .
\]
Indeed \(Xf=af+(1/c)Nf\), which gives the actual commutator. Since \(Nf\) is zero through the fourth, \(N^2 f_5=0\). At a clean fifth with clock \(w\), this implies \(\Theta(w)U(w)=0\). Independently its literal quartic error vanishes. Let \(C(t)=t^3\bmod T(t)\) (degree at most two); all four predecessors read \(x^3=C(x)\) because the fourth repeats. The true clean moments of \(N1,Nx,Nx^2\) therefore require
\[
 E(w)=0,\quad
 E(t)=t^3-t^4/4+C_0(t-1)+C_1(t^2/2-t)+C_2(t^3/3-t^2).
\]
The exact gcd of \(E,U\Theta\) is 1 in each of the two cases. Thus fifth is the one remaining weighted dirty occurrence (all later slots are individually active, and each dirty label is already represented once at the terminal four). Its clock \(w\) is the distinct new weighted label. If \(f_5=0\), this is the same old-exception pattern as in the singular fourth. Otherwise literal \(Mf_5=\Theta(w) f_5=-g_5 f_5/g_4\) gives
\[
                       g_w=-\Theta(w)\,g_a
\]
for the two unknown weighted defect reads. Both are nonzero, so \(-\Theta(w)\ne0\). The two other weighted dirty labels have the genuine known \(U\)-values. The fourth remains the actual repeat, rather than substituting the unseen new label into a physical fourth equation.

### Bounded exact comparison with the actual reverse head

For each of \(u=1,2\) the weighted dirty label set is exactly \(1,1+u,1+2u,w\), all distinct. The actual defect records just earned are: only old \(a\) unknown; only new \(w\) unknown; or both unknown with the indicated paid ratio. No scalar quadrature assumption on these labels is added. Choose an ordered reverse triple among these four original labels, denoted \((p,q,r)\). The reflected clocks are \(1,1+p-q,1+p-r\) by the genuine \(\lambda=1+p\). The reverse AP and STAR comparisons respectively give \(r-2q+p=0\) and \(q+r-2p+2=0\). If \(w\) occurs here this fixes it by a nonzero integer coefficient; otherwise the condition is constant. Apply the same paid reverse guards as in the base checker: distinct clocks, \(\lambda\ne0,\ \widehat\kappa\ne0\), and in AP \(H,3u_{\rm rev}-2,D_3,u_{\rm rev}-1,u_{\rm rev}-2\ne0\). The last two are paid by **reverse** nonquadraticity on its distinct actual weighted quartet exactly as in the base proof. They do not assume that forward AP already keeps degree.

The reverse initial defects given by the shared head formulas are \(\widehat g_i=r_i/(2h)\). On known shared labels their ratios are fixed by their genuine proportionality to the forward known read \(U\). In the linked two-unknown case, if both are in the reverse triple additionally \(r_w=-\Theta(w)r_a\). These crosses eliminate every linked case. For any other remaining reverse role the literal reverse fourth is a known forward label \(j\) and the cross from any common known index \(i\) is
\[
 B^\#(1+p-x_j)\,r_i\,U(x_j)-2h\,m^\#(1+p-x_j)U(x_i)=0 .
\]
This compares \(B\,\widehat g_4=m\) using their common scale. No \(B\)-inverse is taken. All such residual crosses are nonzero. The proof merely lists the algebraic reverse orientations; there is no imposed numerical order of clocks.

**Exact receipt.** Run `python3 -B sdirk10-four-weighted-dirty-two-head-check.py --lost-forward-ap` with SymPy and assertions exits zero, empty stderr, stdout SHA256 86596a6038c2e390b5ae940ad85a6b2c5a40f0c3e7c7cb651b0a4122a3d44385. The default mode stdout is byte-identical to the base ca10717d…. Six groups of 48 roles are counted: geometry veto, identically forbidden guard, proportionality cross, or nonzero fourth cross. Both exact pure quartic gcds equal 1. This adds no duplicate bank or selector to the older five-Gauss runner.

## Four weighted dirty labels: preterminal rank and the literal fifth or sixth

**Result.** In the audited real strict width-15 order-at-least-10 chart with at least six nonzero pools, four weighted dirty labels, and a nonquadratic profile of the common weighted defects, the remaining weighted dirty label after the first four physical stages occurs at physical stage five or six. Exactly one of stages five and six is weighted dirty, and stages seven through eleven are weighted clean. Cancelling weighted dirty labels are allowed. This is independent of the separate lost-forward-AP check and does not exclude the two surviving chronologies.

Use the proved census and actual first-four/terminal-four facts from the two-head and cancelling-label results. There are exactly six nonzero pools and one dead physical stage among the first four. The two individually weighted dirty rows at each of the four dirty labels have common nonzero \(g_i\), opposite weights, and one of their copies is in the actual last four. The six weighted clean rows are at distinct labels: each carries the sole clean mass of one nonzero pool; a cancelling dirty pair carries no clean mass. The true first four physical stages are dirty (the clean fourth veto uses the actual \(F_4\) and does not divide by its weight). Thus the first four have three weighted dirty rows and the only dead row, and exactly one further weighted dirty row is before the last four. Use \(L=A/\gamma,\ x=L\mathbf1,\ X=\operatorname{diag}x,\ Y=\gamma^{-1}I-X,\ N=L-I,\ M=XL-LX-L^2,\ G=\operatorname{diag}g,\ K=qM,\ \mu=J-I\) as in the two-head proof.

### True prefix rank from the paired adjoint space

The four nonzero components \(K_\alpha\) of \(K\) on its weighted dirty labels span \(\operatorname{Ann}E_5\); their values on each dirty pair are opposite. The saturated dual word space has
\[
                 D_4=q\mathcal P_4(Y)+\operatorname{span}\{K_\alpha\},
           \qquad \operatorname{Ann}E_3=D_4M .
\]
The first equality follows from the five independent pure dual models modulo the four-dimensional zero-model space; for the second, the nine-dimensional \(D_4M\) pairs to zero with \(E_3\) since \(M\) has zero scalar model, and the total grade is at most \(4+2+3=9\).

A row of \(D_4\) supported in a physical prefix ending at or before stage eleven vanishes on all the weighted dirty rows: on each dirty pair its two coefficients are opposite and the terminal one is zero. It is also zero at the dead stage. The rows of \(D_4\) supported on such a prefix are exactly the pure-polynomial rows \(q p_4(Y)\) restricted to the included clean sites, with \(p_4\) vanishing at the other clean labels. Indeed the \(K_\alpha\) terms cancel the weighted dirty coefficients independently, even when a dirty label is also a clean label. If \(k\) distinct clean sites lie in the prefix, this space has dimension \(\max(0,k-1)\) by the \(6-k\) distinct clean zero conditions on a polynomial of degree at most four. Because both \(M,M^{-1}\) are invertible lower triangular, right multiplication by either preserves support within the prefix. The true \(E_3\) read rank on its \(s\) stages is therefore
\[
                         s-\max(0,k-1).
\]
In particular, the rank rises at each preterminal dirty read and at the first clean, but not at a second or subsequent clean before the last four.

A related useful restriction is \(\operatorname{rank}(GE_3)=5\). Any putative \(\operatorname{Ann}E_3\) row supported on the five preterminal dirty sites has its \(M^{-1}\) preimage in \(D_4\), supported before the last four and therefore only at clean sites. Its last nonzero index is dirty and survives right multiplication by the negative-unit triangular \(M^{-1}\), contradiction. Hence the five actual dirty reads are independent, and the weighted dirty copies of the same label give equal \(E_3\) profiles by \(\operatorname{Ann}E_5\). In particular the clean restriction of \(F_5\) is one-dimensional: it is at most one by the five pure marks \(qX^j\), \(0\le j\le4\), since all weighted dirty contributions in a true \(F_5\) column cancel in their pairs. It is at least one because \(\dim F_5=6\) whereas the pair-equal subspace supported only on dirty sites has dimension five. On the six distinct clean labels, its weighted reads are the one-dimensional null line of a five-row Vandermonde, with every coordinate nonzero. Thus a true \(F_5\) defect vanishing at one clean site vanishes at every clean site.

### Two clean rows cannot intervene before the last early dirty read

Suppose the fourth weighted dirty label has not yet appeared by stage six. Then stages five and six are distinct weighted clean reads \(s,t\). By the true prefix formula, \(E_3\) has rank five on both the first five and the first six stages. Take a nonzero true first-five null \(f\in E_3\); it vanishes through the actual sixth. Its scalar model is a polynomial \(p\) of degree at most three. If \(p=0\), then \(f\in F_3=\operatorname{span}(g,Xg)\), and its zero reads at the two distinct initial dirty clocks force \(f=0\); so \(p\ne0\). At the clean \(s,t\) we have \(f=p\), and the genuine \(Nf-\mu p(X)\mathbf1\in F_4\) vanishes because \(F_4=GE_2\). Strict \(Nf=0\) there therefore gives
\[
                         p(s)=p(t)=\mu p(s)=\mu p(t)=0 .
\]
Thus \(Jp(s)=Jp(t)=0\). Rolle's theorem implies that \(p\) is cubic and has a third real root strictly between \(s,t\). The condition \(\int_s^t p=0\) makes that third root their midpoint: for roots \(s,t,r\), the \((x-s)(x-t)\) weight has nonzero integral and mean \((s+t)/2\) on the interval. Consequently for a nonzero constant \(A\),
\[
 p(X)= A(X-s)(X-t)(X-(s+t)/2),\qquad
 Jp(X)=\tfrac A4[(X-s)^2(X-t)^2-s^2t^2].
\]
Its zeros at \(s,t\) force \(st=0\). Denote the nonzero one by \(t_*\).

Now the true \(F_5\) defect \(N^2 f-\mu^2 p(X)\mathbf1\) has zero read at the clean clock zero: the strict \(N^2f\) is zero through six and the scalar value is zero there. By the clean \(F_5\) null line, its read at the other clean clock \(t_*\) is also zero. But \(N^2 f\) still vanishes there and
\[
                   \mu^2 p(t_*)=J^2p(t_*)=A\,t_*^5/120\ne0 .
\]
This contradiction is independent of numerical clock order, individual weight signs, and the dead clock value. It proves the asserted actual stage-five or stage-six chronology without an extra verifier.

## Four weighted dirty labels: the regular forward fourth must be fresh

**Result.** In real strict 15-stage SDIRK of ordinary rooted order at least ten with at least six nonzero pools, exactly four weighted dirty labels, and their common nonzero defects not fitting a quadratic, the **literal** first four forward clocks are distinct. Weighted cancelling labels are allowed. Use the proved early-dead census and the separately proved full-rank, regular literal forward head. This result leaves the fresh forward fourth and the unrestricted 15–17 stage interval alone. It does not depend on where the remaining weighted dirty label occurs between the two windows.

Normalize \(L=A/\gamma,\ x=L\mathbf1,\ X=\operatorname{diag}x,\ g=Lx-x^2/2\), \(N=L-I\), and \(f=g-U(X)\mathbf1\), with the actual quadratic \(U\) on the initial three defect reads. Use the genuine \(m=\mu U,\ B,\ \eta,\ T,\ m-BU=\eta T\) of the audited two-head proof. The true forward first-three clocks are \(1,1+u,z\), \(z=1+2u\) for AP and \(z=3-u\) for STAR. Here they are distinct and dirty, \(u\ne0,\kappa\ne0\), and in AP the actual third and non-lost case pay \(H,3u-2,D_3,u-1,u-2\ne0\). Full \(V_4\) was proved separately, hence \(f_4\ne0\).

Suppose the literal fourth repeats an earlier label \(a\in\{1,1+u,z\}\). All strict predecessor reads of \(f\) are zero, so \(B(a)f_4=\eta T(a)=0\) and therefore \(B(a)=m(a)=0\). Up to paid factors, the exact old conditions are the following (computed by the same \(B^\#=6\kappa H B\) for AP and \(6\kappa B\) for STAR):
\[
\begin{array}{c|ccc}
 &a=1&a=1+u&a=z\\\hline
\text{AP}&4u^2+u-2&u^5-9u^4+14u^3+16u^2-6u-4&2u^3-8u^2+u+2\\
\text{STAR}&1&u^3-6u^2+3u+4&u^3-9u+6 .
\end{array}
\]
No nonzero coefficient of a strict tap was divided out. The two repeated physical \(g\)-reads are different because \(f_4\ne0\). Both cannot be weighted, by the common-defect property at each weighted dirty label; hence this repeat contains precisely the sole dead row.

Consequently the four weighted dirty labels are exactly the three old labels and one distinct new label \(w\). If physical fourth is dead, all three old weighted defects are known from the true old head. If the repeated older copy is dead, the other two old defects are known, and the replacement weighted defect at \(a\) need not equal \(U(a)\). The new weighted defect is left completely unknown in both cases. This deduction uses only the two-copy census and the actual last four weighted dirty labels; it makes no first-fifth-stage assumption.

### Shared exact reverse check

Choose the actual reverse triple of original numerical labels \((A,B,C)\) among those four. Its normalized reflected clocks are \(1,1+A-B,1+A-C\) by the true last-column comparison, and its paid AP/STAR equation is \(C-2B+A=0\) or \(B+C-2A+2=0\). If \(w\) occurs here its coefficient is a nonzero integer, giving \(w\) affine in \(u\); if not, retain the old equation in \(u\). The true reverse head is fresh at its fourth and sees the same four common dirty defect values up to one nonzero proportionality constant. Thus the reverse guards \(\lambda=1+A\ne0,\widehat\kappa\ne0\), distinct clocks, and in AP \(H,3u_{\rm rev}-2,D_3,u_{\rm rev}-1,u_{\rm rev}-2\ne0\) are paid exactly as in the audited head proof. The last pair follows from its own nonquadratic fresh quartet, not from the forward repeat.

The shared head helper supplies proportional numerator banks \(f_i\) and \(r_i\) for the known forward first-three and actual reverse first-three defects (over \(2h_F,2h_R\)). Retain the necessary crosses \(f_i r_j-f_j r_i=0\) between the known shared labels. For any remaining role, the exact comparisons show \(w\) was fixed by the affine reverse equation and its reverse fourth label \(j\) is one of the **known** forward labels. Its literal fresh reverse fourth equation \(B_R^\#(1+A-x_j)\widehat g_4=m_R^\#(1+A-x_j)\) then gives
\[
 B_R^\#(1+A-x_j)\,r_i f_j-2h_R m_R^\#(1+A-x_j) f_i=0
\]
for a common known index \(i\). Both \(B_R^\#\) and \(m_R^\#\) at the actual reverse fourth are nonzero: \(\widehat\eta T_R\ne0\) and the reverse fourth is dirty. Neither is used as a division. There is no reverse fifth comparison and no reconstruction of a putative missing forward defect.

The exact common-polynomial checks are all in \(\mathbb Q[u]\); a factor is removed only if it divides a paid nonzero guard, repeating to remove its supported multiplicity. The five nonconstant retained old polynomials have degrees \(2,5,3,3,3\) (AP then STAR). Each has 48 literal reverse orders and types for each of the two dead placements. For dead fourth the 240 outcomes are 54 geometry vetoes, 20 paid guard vetoes, 162 common crosses, and 4 true reverse-fourth crosses. For dead old these counts are 54,20,60, plus 4 reverse-fourth guard vetoes and 102 true reverse-fourth crosses. Every retained gcd is constant. In particular the argument has no modular lift or real-root selection.

**Exact replay.** Run `python3 -B sdirk10-four-weighted-dirty-two-head-check.py --regular-forward-repeat` uses SymPy exact rational arithmetic and assertions; exit zero, empty stderr, stdout SHA256 6f6271e740be180f23c7084d20896c871894ae716f4ae50780c04d8dd72e56a3. The old default and `--lost-forward-ap` stdout digests ca10717d… and 86596a60… are unchanged. This is an optional short shared head continuation, not a fork of the five-Gauss replay.

## Four weighted dirty labels: the sole dead stage is not fourth

**Result.** In the audited real strict 15-stage, ordinary rooted order-at-least-ten chart with at least six nonzero pooled labels and exactly four weighted dirty labels whose common nonzero defects are not quadratic, the sole individually zero weight is among physical rows 1–3. This allows weighted cancelling labels. Use the already proved two-head census, the actual dirty at stage 5 or 6, and the full-rank regular fresh first four. No assertion about the remaining dead rows, quadratic defect values, fewer pools, width sixteen, or the unrestricted 15–17 interval.

The proof first uses the reverse **first clean** to turn the sole surviving head orientation into a fixed quartic algebra. In that algebra the two actual forward chronologies use the same small pair of polynomials.

### True first clean, with either orientation of the operator

Use the established \(L=A/\gamma,\ X=\operatorname{diag}x,\ N=L-I,\ M=-I+[X,N]-2N-N^2,\ g=Lx-x^2/2,\ G=\operatorname{diag}g,\ K=qM,\ Y=\lambda I-X,\ \lambda=1/\gamma\). Here \(J\) is integration from zero in the normalized scalar coordinate and \(\mu=J-I\). The genuine reflected clock is \(Y\) on the active suffix and its defect there is \(\widehat g_i=-K_i/(2q_i)\). The last four physical stages are active and dirty, with their four different numerical labels; stage 11 is clean and active. Each weighted dirty fibre is an equal-defect opposite-weight pair. The four components \(K_\alpha\) span \(\operatorname{Ann} E_5=D_2M\), while forward \(F_4=GE_2\) vanishes on clean sites. The supported components or their polynomial multiples are only used at their already paid grades, not as a reflected rooted-tree hypothesis.

For the literal first four of either dirty head, let \(U\) interpolate its true first three defects, \(T\) be their monic nodal cubic, \(v\) its fourth clock, \(m=\mu U\), \(B\) the true affine row, and \(m-BU=\eta T\) the paid regular identity. The actual fourth defect is \(g_4=m(v)/B(v)\); both \(B(v)\) and \(m(v)\) are nonzero since \(\eta T(v)\ne0\) and \(g_4\ne0\). The cubics
\[
 C_3=U+(\eta/B(v))T,\qquad D_3=XU+v(\eta/B(v))T
\]
interpolate respectively the true \(g\) and \(xg\) of that quartet. If the first forward clean follows immediately (physical fifth), \(g-C_3(X)\mathbf1\) and \(Xg-D_3(X)\mathbf1\) are true grade-three columns vanishing through the first four. Their strict advances vanish at that clean row, and their grade-four discrepancies vanish there by \(F_4=GE_2\). Thus \(\mu C_3(s)=\mu D_3(s)=0\) at that clock \(s\).

For the reverse (always applicable here) use the true dual rows
\[
 q C_3(Y)+K/2,\qquad q D_3(Y)+KY/2 .
\]
Both belong to \(D_3\) and are supported only on the six actual clean sites: on every weighted dirty copy the reflected \(g\)-read of its label is \(-K_i/(2q_i)\), and at the dead row both \(q_i,K_i\) are zero. Subtracting \(q(JC_3)(Y)\) or \(q(JD_3)(Y)\) after right multiplication by \(L\) gives rows in \(\operatorname{Ann} E_5\), by the paid degree-four adjoint primitive and the true \(KL,KYL\) zero-model rows. Consequently these discrepancies are zero at clean coordinates. At physical column 11 a clean-supported row times \(L\) reads solely the diagonal, because all later stages are dirty. Dividing by that actual nonzero clean weight gives the same two equations at \(s=\lambda-x_{11}\), without any inversion at the dead stage.

In both cases subtract \(v\mu C_3\) from \(\mu D_3\), and combine with the affine \(B=\beta_0+\beta_1X\) and \(m-BU=\eta T\). This gives the useful small necessary equations
\[
 R(s):=\mu^2U(s)=0,\qquad \mu(XU)(s)-v m(s)=0 .
\]
Indeed \(\mu^2U=\beta_0m+\beta_1\mu(XU)+\eta\mu T\). Also \(\mu(XU)=(X-2)m-U-R\) by \(JX=XJ-J^2\). Hence whenever \(m(s)\) is a unit, \(v=s-2-U(s)/m(s)\). The exact certificate below pays this unit, rather than imposing it throughout the wider chart.

### Dead fourth: the only remaining head is AP/AP mirror

Now assume physical fourth has the sole dead weight. All three original old labels \(1,1+u,x_3\) are weighted dirty, and the fourth weighted label \(W\) is different from them; the physical dead clock is not used as \(W\). Choose each actual reverse triple among these four weighted labels. Its reflected clocks are \(1,1+a-b,1+a-c\) if its original ordered labels are \(a,b,c\); use its actual AP or STAR affine equation to solve for \(W\) when it occurs in the triple. Known shared old values pay their true proportional crosses. When the omitted reverse fourth is known, include its actual unsolved \(B_R g_R=m_R\) cross, using the already calibrated common scale. This is the prior head helper with the same guards: distinct weighted labels, dirty evaluations, \(\lambda=1+a\ne0\), the actual nonzero spacings and nonlost AP factors, plus the two fresh fourth numerators where used. Remove a gcd factor only on the support of a proved nonzero guard; a guard still involving unknown \(W\) is never used for a univariate division.

The four ordered head-type rows AA, AS, SA, SS give respectively \((6,17,0,1),(0,22,2,0),(0,24,0,0),(0,24,0,0)\) in the columns forbidden geometry/guard, head crosses, reverse first-clean cut, mirror. The three nonconstant old gcds are all \(u^3-3u^2+1\). Both STAR survivors have actual reverse fourth \(\widehat v=1+2u\); the exact padded degree-four resultant in \(s\) of \(R(s)\) and \(\mu[(X-\widehat v)U](s)\) is coprime to the old cubic in each. There is no unknown-real-root reduction here.

The sole AP/AP orientation puts the three original old labels in opposite order in reverse. Both spacings are \(u\), \(\lambda=2+2u\), and the common nonzero middle read gives reflected-to-forward scale one. The old end defects agree, so the actual model in both heads is
\[
 U(X)=\tfrac12+\frac{u-2}{2u}(X-1)(X-1-2u).
\]
For the first reverse clean \(s\) put \(V=\mu(XU)(s)/m(s)\), the actual reflected fourth, and thus
\[
 W=\lambda-V,\qquad d=g_W=m(V)/B(V),\qquad f_W=d-U(W),\qquad n_W=B(W)d-m(W).
\]
Only \(m(s)\) and \(B(V)\) are inverted, both certified in the full finite quotient below. In particular no assumption that \(W\) differs from the physical dead clock is needed.

### Same two polynomial rows for dirty fifth or dirty sixth

Use \(v=x_4\) for the actual dead clock and \(f=g-U(X)\mathbf1\). The true global \(Nf=B(X)g-m(X)\) vanishes through the fourth. Since \(Mf=-f_4\) at the fourth and zero at the first three, comparison in the genuine \(F_4=GE_2\) using its full dirty first-four detection gives \(Mf=-Gf/g_4\). Here \(f_4=\eta T(v)/B(v)\ne0\) and \(g_4=m(v)/B(v)\ne0\).

Let \(Q_2\) be the quadratic interpolating \(R(x_i)/g_i\) at the literal first three. The true grade-four column \(N^2 f+R(X)\mathbf1\) has reads \(R(x_i)\) through the fourth. Again by full dirty first-four detection,
\[
 N^2 f+R(X)\mathbf1=G[Q_2(X)\mathbf1+\theta f],\qquad
 \theta=\frac{B(v) Z(v)}{\eta m(v)},\qquad
 Z=\frac{BR-mQ_2}{T}.
\]
The three exact \(T\)-factors in \(BR-mQ_2\) follow at the old clocks from \(m=B g,\ R=g Q_2\); \(\deg Z\le2\). No unknown root is discarded. Define the two polynomial rows
\[
\begin{split}
 C(v)&=[-f_W+(W-v-2)n_W]\,m(v)+d f_W B(v),\\
 H(v)&=[R(W)-dQ_2(W)]\eta m(v)-d f_W B(v)Z(v).
\end{split}
\]
Their full degree caps are four and three, respectively.

* **Dirty fifth.** Only the fourth can precede it with nonzero \(f\), and \(N^2 f_5=0\). The actual commutator and the actual \(N^2f\) fit give \(C(v)=H(v)=0\).
* **Dirty sixth.** The clean fifth has clock \(b\), \(R(b)=0\), and the previous true first-clean equations give \(v=b-2-U(b)/m(b)\). Put \(k=N_{65}\), \(S=(N^2f)_6=-m(b)k\). Only the fourth and fifth can contribute to \(Nf\) at sixth. In the actual commutator the extra clean tap contributes \([(b-v)U(b)+m(b)]k=-(b-v-1)^2 S\), since \(U(b)=(b-v-2)m(b)\). Comparing \(Mf_6=-d f_W/g_4\) and using \(H(v)=-\eta m(v)S\) yields the single necessary cross
\[
                     \eta C(v)+(b-v-1)^2H(v)=0 .
\]
The fifth and sixth alternatives use only literal chronology and the true same \(F_4\) bank. They neither reconstruct a tableau nor select an arbitrary tap.

### Exact residue certificate and receipt

Localize at 19. The monic old cubic splits into three distinct roots 11, 13, 17. The rational scalar formulas have their displayed old denominators invertible: the replay tests \(u,\kappa\) and the genuine old \(g_i\)/spacing denominators, and \(R\) has degree four with a unit lead in all three factors. The one- and two-quartic quotient algebras are therefore finite free, with bases from the old cubic and one or two monic quartics. In the one-quartic algebra \(m(s),B(V)\) are units by explicit quotient inverses in every residue factor. The same \(m\)-unit applies to the separate forward clean clock \(b\). No simplicity of either quartic and no assumption about how an unknown real root reduces is needed. Invertible residue multiplication matrices lift through their unit determinants.

In the dirty-fifth case the padded \((4,3)\) Sylvester map over the one-quartic algebra has seven coefficient columns; use the four-element power basis to test the entire 28-by-28 map in each old component. In the clean-fifth case the cleared cross is checked by its full multiplication determinant in the 16-dimensional double-quartic component. The tuples \((u,\eta,[X^4]R,\det_{28},\det_{16})\) are \((11,6,5,12,18),(13,4,18,12,4),(17,11,8,4,4)\). These are unit-ideal certificates in each actual finite module before arbitrary specialization. In particular, a finite common real root in either chronology would contradict a lifted exact identity; no claim is made about other locations of the dead stage.

Run `python3 -B sdirk10-four-weighted-dirty-two-head-check.py --regular-dead-fourth` exits zero with empty stderr, stdout fed0bada9e382b26c898d957954ba86c8c7507348dfd419057518d9570a20f07. Default, lost-forward-AP and regular-forward-repeat all retain their exact exit/stdout/stderr triples ca10717d…, 86596a60…, 6f6271e7…. No five-Gauss runner change.


## Four weighted dirty labels with at least six pools: the older-dead exit

**Result.** A real strict 15-stage SDIRK tableau of ordinary rooted order at least ten cannot have at least six nonzero pooled labels and exactly four weighted dirty labels whose common nonzero defects do not fit a quadratic. This includes cancelling weighted labels. The already audited dead-fourth exclusion and the three older dead positions below exhaust this chart. It does not change the unrestricted real interval 15–17, exclude width sixteen, or treat the quadratic four-label profile or other dirty counts.

Use the previously proved signed census, full regular fresh first four, stage-five/six chronology and dead-fourth exclusion. There are exactly six nonzero pools and one zero individual weight, in physical 1–3. The literal first four are dirty with four distinct clocks. Two of the first three are weighted; the active physical fourth has clock \(v\). The remaining weighted dirty label \(W\) occurs at stage five or six. The active last four have these four distinct weighted dirty labels, once each, with the same defects as their early partners. In particular \(W\) differs from the three known **weighted** labels but may equal the **dead** clock. Stages 7–11 are clean. These are physical, not numerically sorted, statements.

### The same first reverse clean pays the endpoint fourth

Write \(U,T,B,m=\mu U,\eta\) for the true first-three model, nodal cubic, affine primitive row and scale of either actual head, with \(m-BU=\eta T\). In the reverse head the coordinates are reflected by \(\lambda-x\), \(\lambda=1+x_{\rm terminal}\), not by an imposed numerical sort. Its first three are literal AP or STAR, and its fresh dirty fourth at \(V\) has \(B(V)g_4=m(V)\). All these scales and both numerator and denominator at that actual dirty fourth are nonzero by the existing regular fresh proof.

As in the dead-fourth proof, the cubics \(C_3=U+\eta T/B(V)\), \(D_3=XU+V\eta T/B(V)\) interpolate the reflected dirty \(g,xg\) of the four weighted labels. The genuine dual rows \(qC_3(Y)+K/2,\ qD_3(Y)+KY/2\) are supported only on clean sites. Right multiplication by \(L\), after subtracting their scalar adjoint primitives, gives two rows in \(\operatorname{Ann}E_5\), hence zero on clean sites. At physical column 11 only the actual diagonal contributes, all later rows being dirty. At the true first reverse clean \(s=\lambda-x_{11}\), this gives \(\mu C_3(s)=\mu D_3(s)=0\), equivalently
\[
          R(s)=\mu^2 U(s)=0,\qquad \mu(XU)(s)=V m(s).
\]
The same two equations are available for the forward head if the fifth is clean, using the two true \(E_3\) nulls \(g-C_3(X)\mathbf1,\ Xg-D_3(X)\mathbf1\) and the clean-zero \(F_4\) discrepancy.

The quotient \(V=\mu(XU)(s)/m(s)\) is paid in every actual regular head. In fact \(\mu(XU)=(X-2)m-U-R\). A zero of \(m(s)\) would give \(U(s)=JU(s)=J^2U(s)=0\). Regularity gives \(U_2\ne0\), because otherwise \(\deg(m-BU)\le2\) while \(\eta T\) is cubic. For \(s\ne0\), the other root \(k\) of \(U=U_2(X-s)(X-k)\) must be \(s/3\) from \(JU(s)=0\), giving \(J^2U(s)=U_2s^4/36\ne0\). If \(s=0\), \(U(0)=0\) implies \(T(0)=0\) by \(m-BU=\eta T\), making an actual old dirty \(U\)-read zero, impossible. This guard does not require residue inversion of \(m\).

In the algebra below \(A=(s-2)m(s)-U(s)\). The physical graph is \(V=A/m(s)\). For a polynomial \(F(V)\) we use its own exact padded homogeneous read \(m(s)^{\deg F}F(A/m(s))\), so none of the residue checks has to choose or reduce an unknown actual root.

### Actual shared crosses

Let \(h_F,f_i\) and \(h_R,r_i\) be the already audited head scales and numerators for the literal first three, with actual defects \(f_i/(2h_F)\) and \(r_i/(2h_R)\). The true dirty defect scale is common on all four weighted labels. If \(i,j\) are shared old reads, use \(f_i r_j-f_j r_i=0\). If forward fourth \(v\) is in the reverse triple, use
\[
 B_F^\#(v)f_i r_v-2h_F m_F^\#(v)r_i=0 .
\]
If reverse fourth \(V\) is another known old forward label \(j\), use
\[
 B_R^\#(V)r_i f_j-2h_R m_R^\#(V)f_i=0 .
\]
If the fourth is the same weighted label in both directions, use
\[
 B_F^\#(\lambda-V)m_R^\#(V)h_Rf_i-
 B_R^\#(V)m_F^\#(\lambda-V)h_Fr_i=0 .
\]
These are literal calibrated scalar comparisons, not reconstruction of a missing stage. Guard deflations in rational or number-field polynomials are only by exact divisors of a proved nonzero quantity: clock differences where the physical labels must differ, nonzero dirty/head numerators and regular scales, and \(\lambda\ne0\). A still-variable guard cannot be deleted from an old-parameter polynomial. In particular the missing \(W\) is **not** tested distinct from the dead old clock.

### Reverse fourth is W or forward fourth

If one of \(W,v\) is reverse fourth, the reverse triple reads both known older weighted labels. The true AP/STAR clock equation solves for the included third label \(v\) or \(W\) affinely. In the first case the known forward fourth value gives its second cross in the old forward spacing \(u\); in the second case the two known older reads give an old polynomial from their proportionality, before imposing the actual same-fourth comparison on the true reverse-clean quartic.

* **Reverse fourth W.** The 72 ordered head choices leave only two head survivors, with forward STAR and reverse AP. They differ only in which of the physical second/third is dead. In both, the reverse spacing \(r\) satisfies \(r^3-3r^2+1=0\) and \(\lambda=2+2r\). The forward fourth is \(v=1+2r\) with actual \(g_4=1/2\), and the common defect scale is one. The forward old clock set is \(1,1+r,3-r\) and the two orientations have the same scalar data. The reverse model is the same symmetric AP model as the dead-fourth proof. Reuse its complete quartic algebra for \(W=\lambda-V,\ d=g_W=m_R(V)/B_R(V)\) at 19 and no other field interpolation.

  In the forward direction now use the STAR \(U_F\), \(m_F,R_F\), \(f=g-U_F(X)\mathbf1\) and the quadratic \(Q_2\) interpolating \(R_F(x_i)/g_i\) at the first three. The true \(N^2f+R_F=G[Q_2+\theta f]\) is the same genuine first-four fit as in the dead-fourth proof; here \(\theta=[2R_F(v)-Q_2(v)]/[1/2-U_F(v)]\). If fifth is dirty, \(N^2f_5=0\), so with \(f_W=d-U_F(W)\) the necessary cleared row is
  \[
   (1/2-U_F(v))[R_F(W)-dQ_2(W)]+d f_W[Q_2(v)-2R_F(v)]=0 .
  \]
  Its three exact quartic multiplication determinants at 19 are \(8,6,7\). If fifth is clean, its true \(R_F=0,\ \mu(XU_F)-v m_F=0\) have unit multiplication determinants \(16,10,10\) in the separate forward quartic over the same three old roots. Both physical five/six chronologies are covered.

* **Reverse fourth v.** There are 25 direct old-ratio cuts, 45 finite old polynomials and two continuous STAR/STAR cases. In those two the sole dead stage is physical first, \(W=3,\lambda=4\), the reverse spacing is \(u\) or \(2-u\), and the common defect scale is one. The same-fourth equality has the exact numerator \((16/3)(v-2)(v-y)(v-z)\), where \(y,z\) are the true older weighted STAR clocks. Only \(v=2\) is allowed, so the reflected \(V=2\); the fixed STAR quartic and \(\mu[(X-2)U]\) are coprime over \(\mathbb Q\). For each finite old polynomial, the padded same-fourth comparison is a unit in the monic old-times-reverse-quartic algebra at 1019. This directly excludes the role without new fifth or sixth equations.

### Reverse fourth is one of the older weighted labels

The other two possibilities put both \(v,W\) into the actual reverse triple alongside one older weighted label \(k\). Let \(j\) denote the omitted older weighted label. In original coordinates the reverse triple has offsets \(\sigma=(0,-r,-2r)\) for AP or \((0,-r,r-2)\) for STAR from the actual terminal \(a\). Thus \(a=x_k-\sigma_k,\ \lambda=1+a,\ V=1+x_k-x_j-\sigma_k\). Here the subscript on \(\sigma\) is the position of that literal label, and \(x_k-x_j\) is affine in the forward spacing \(u\) with nonzero integer slope. Hence \(u\), the literal \(v\), and the missing \(W\) are affine in \(r,V\) under every actual role. The two shared crosses \(P,Q\) are the forward-fourth and reverse-fourth ones above with the common older \(k\). The count is 72 for each reverse type; \(W\) still may share the dead numerical clock.

* **Reverse STAR.** The first-clean polynomial is the fixed irreducible quartic \(s^4-16s^3+72s^2-96s+24\), up to a constant. In its characteristic-zero number field use the true \(V=A/m\). Both crosses are then univariate in \(r\). Their retained gcds are constant in all 72 roles, after only the exact physical guard divisions above. The field generator is algebraic, not a selected floating real root; irreducibility makes the exact test valid at every actual embedding.
* **Reverse AP.** Use separate formal \(r,V\) in those same two true crosses. Divide each only by factors of actual nonzero guards. The characteristic-zero Sylvester resultant in \(V\) gives a nonzero old \(r\)-polynomial in every role; remove again only factors of guards depending on \(r\) alone (including the regular nonzero \(U_2(r)\)). This resultant is a necessary relation even if a formal \(V\)-degree drops at a real \(r\), because any finite common actual \(V\) makes the padded Sylvester singular. The retained old degrees are 9–88. Over each old algebra impose the true monic reverse quartic and homogenize **both** crosses with \(V=A/m\). All 72 joint unit-ideal tests pass at 1019. Individual norms are not treated as a common-root condition; the joint test uses the same \(s\) and thus the same actual fourth.

### Why the exact reductions retain every physical root

The finite old polynomials are taken monic, check their reductions have the full degrees at the stated prime, and require the true quartic coefficient \(U_2/12\) to be a unit on every irreducible residue factor of the old base. These are precisely the free old and monic clean-quartic extensions over the prime-local coefficient ring. Coefficients and both padded homogeneous reads are defined before specialization. At every residue old factor the program tests the joint ideal by the exact Euclidean algorithm in the finite coefficient field; modulo a repeated old factor the same maximal ideal criterion applies. A surjective residue multiplication map \((a,b)\mapsto aP+bQ\) therefore has a unit maximal minor over the prime-local base and lifts to an actual unit ideal, or use one multiplication map for the single-cross cases. Neither simplicity of a quartic root nor reduction of the unknown real clock is used. The finite-model proof would still apply at a degree drop of a cross, since its homogeneous degree is fixed before reduction and the old module is finite free independently of those crosses.

The exact residue and replay counts are given below. No proof beyond the stated width-fifteen, at-least-six-pool, four-weighted-dirty nonquadratic chart is included.


### Exact reproduction

From the repository root, run `python -B ai-generated/research/sdirk10-four-weighted-dirty-two-head-check.py --regular-older-dead` with assertions enabled. The independent replay verified 144 roles with the reverse fourth at either of the two newly introduced labels, 72 reverse STAR roles with an earlier reverse fourth, and 72 reverse AP roles with an earlier reverse fourth. The last group used 429 irreducible residue factors. The 522-byte stdout SHA-256 is `36df07a64fc3ef3d099b807de85cdbb094aaafbba6fa0a6cb88b1b5098522c01`; the replay exits zero with empty stderr. The original four modes are preserved. This is a written proof with exact arithmetic checks, not a Lean theorem.


## Four weighted dirty labels with a quadratic profile: no width fifteen above five pools

**Result.** A real strict \(15\)-stage SDIRK tableau of ordinary rooted order at least ten cannot have at least six numerical abscissae with nonzero pooled output weight, exactly four numerical labels with a nonzero quadratic stage defect at an individually weighted row, and one polynomial \(U\) of degree at most two giving the common weighted dirty defect at each of those four labels. Constant and affine profiles are included. Cancelling weighted labels, repeated physical clocks, and an unweighted physical stage of either defect status are allowed. This is the quadratic complement to the separate four-weighted-dirty nonquadratic exclusion. It is not an unrestricted stage bound, a result for five or fewer nonzero pools, or a width-sixteen result.

The key is to pay a literal pair-equality space for the actual grade-five columns. Its annihilator is supported on dirty rows, while a quadratic profile produces a useful left row supported on clean rows. The same triangular operator cannot send a nonzero row into that disjoint support. A repeated clean clock requires one extra true stage direction; we earn it rather than assume its value.

### Paid operators and a signed census

Normalize \(L=A/\gamma\), \(x=L\mathbf1\), \(X=\operatorname{diag}x\), \(q=b^\top\), \(\lambda=1/\gamma\), \(g=Lx-x^2/2\), \(G=\operatorname{diag}g\), and \(M=XL-LX-L^2\), with \(K=qM\). A stage is weighted when \(q_i\ne0\), dirty when \(g_i\ne0\), and clean when \(g_i=0\). Unweighted stages are counted physically. There is no assumption of numerical clock ordering or individual weight signs. Use the full rooted stage span \(E_j\) through grade \(j\), with \(\mathbf1\) of grade zero and the established unconditioned width-fifteen identities \(\dim E_5=11\) and \(\dim\operatorname{Ann}(E_7)=1\); see the paid flags in the existing four-weighted-dirty two-head proof.

The scalar operation of \(M\) is zero, since \(XJ-JX=J^2\) for \(J\) integration from zero. Thus \(M E_j\subset E_{j+2}\), and its genuine marked equations give \(qX^k M E_j=0\) for \(k+j+2\le9\). Also \(g\) is a true grade-two zero-model column. In particular \(K,qG\in\operatorname{Ann}(E_7)\). Both are nonzero: \(M\) is lower triangular with diagonal \(-1\), and there are weighted dirty sites. Consequently \(K=\eta_0 qG\) for a nonzero scalar. For \(0\le j\le3\), \(KX^j\) kills \(E_4\), since \(X^jE_4\subset E_7\). The four-label Vandermonde on the actual support of \(K\) then gives its separate four label restrictions in \(\operatorname{Ann}(E_4)\).

For completeness, the local signed census is the same as in the nonquadratic proof and makes no nonquadratic assumption. Degree-three cardinals on the four weighted dirty labels kill their pooled \(qg,qg^2,qg^3\), with total grades at most nine. If \(m\) is the number of nonzero pools and \(a\) of them are dirty labels, each of those \(a\) uses at least three weighted sites: the first two defect moments at one or two sites would instead give no dirty weight or a zero pool. Each of the other \(4-a\) dirty labels uses at least two weighted sites, and the \(m-a\) other nonzero pools use at least one. Thus there are at least \(m+8\) weighted sites. So \(m=6\) or \(7\), there is at most one excess weighted site above these minima, and an extra cancelling clean-only label cannot occur, as it would take two extras.

A cancelling dirty pair or triple has pooled moments \(g^0,g^1,g^2\) all zero. The Vandermonde on its at most three actual distinct defect values, including a possible zero, forces every nonempty subgroup to have zero weight sum. Each would cost two weights, so there is exactly one subgroup, with common nonzero defect. At a minimal nonzero dirty fibre, the three positive powers isolate its nonzero defect subgroups. They all have zero sum, and there must be a clean site for the nonzero mass, so the other two sites are a single equal-defect opposite-weight pair. If a nonzero dirty fibre has size four, all other dirty labels are minimal and contribute zero to the global paid \(qg^4=0\). This pays its own fourth power; the same subgroup argument gives one clean mass or two clean masses and a single common dirty value at the remaining two or three sites. In all cases the dirty weights sum to zero at each label. Thus the pure output quadrature uses exactly the clean weights, with precisely \(m\) distinct clean labels and nonzero pooled mass at each. This also proves the existence of the common dirty value at each label without assuming polynomial fit.

There are exactly the following physical censuses:
* One unweighted stage: eight weighted dirty sites in four pairs, and six weighted clean sites at distinct clocks.
* Every stage weighted and nine dirty sites: one dirty triple, three dirty pairs, and six clean sites at distinct clocks.
* Every stage weighted and eight dirty sites: four dirty pairs and seven clean sites, at either six or seven distinct clocks.

### Two triangular uses of the same actual defect

Put \(f=g-U(X)\mathbf1\), a true \(E_2\) column, and \(r=Mf\in E_4\). At weighted dirty sites \(f=0\). For each dirty label its \(K\)-restriction kills \(r\); since \(K_i=\eta_0 q_i U(x_i)\) there with a common nonzero \(U(x_i)\), this says that the weighted dirty contribution to \(r\) is zero separately at each dirty label. Moreover, in a pair the two \(K_i\)'s are opposite nonzero, so the two \(r\)-reads are identical. The same pair equality holds for every \(E_4\) column.

The six actual zero-model marks \(qX^j r=0\), \(0\le j\le5\), now read just the weighted clean values, because all dirty contributions cancel labelwise. In particular when there are six weighted clean sites at distinct clocks, the Vandermonde and their nonzero individual weights give \(r_i=0\) on every such site. Whenever \(r_i=0\) on weighted clean sites, a forward induction gives \(f_i=0\) at them up to the first unweighted stage: each earlier dirty \(f\)-read is zero, and at a clean stage with all earlier \(f\)-reads zero, \(r_i=M_{ii}f_i=-f_i\). With no unweighted stage, or with an unweighted stage whose \(f\)-read is also zero, this already forces \(U\) to vanish at every weighted clean label.

For the second triangular use suppose that there are four dirty pairs and that \(E_5\) equals the space \(\mathcal S\) of stage vectors equal across each of those four pairs. Its dimension is eleven, since these are four disjoint physical equalities; there is no imposed equality between dirty and clean stages at coincident numerical labels. Its annihilator consists of the four corresponding pair contrasts, supported only on weighted dirty sites. Define \(h=q\,\operatorname{diag}f=qG-qU(X)\), which is supported only on weighted clean sites even if the unweighted stage has nonzero \(f\). Then \(hM\in\operatorname{Ann}(E_5)\): the term \(qGM\) is a multiple of \(KM\), with \(ME_5\subset E_7\); the term \(qU(X)M\) is paid by the zero-model primitive of total grade at most \(2+2+5=9\). Thus \((hM)_i=0\) at every weighted clean \(i\). Descend in the actual physical indices: all later coefficients \(h_j\) have vanished, so at a clean \(i\), \(0=(hM)_i=-h_i\). At a dirty or unweighted \(i\), \(h_i=0\) by definition. This proves \(h=0\), and \(q_i\ne0\) on the weighted clean sites gives \(U(x_i)=0\) at all their labels. This is an original triangular row calculation; no reflected rooted order or division by a zero weight is used. In either induction, at least six different roots are incompatible with a nonzero \(U\) of degree at most two.

### One unweighted stage, at any physical position

Here the six clean weighted reads of \(r\) are zero, as above. The forward induction either disposes of a matched unweighted stage or shows that all \(f\)-reads strictly before the sole unweighted stage \(d\) are zero. In the remaining case \(f_d\ne0\), construct its coordinate axis inside the true \(E_5\). If \(g_d\ne0\), the genuine \(Gf\in E_4\) has only the \(d\)-read nonzero: at every weighted dirty site \(f=0\), at every weighted clean site \(g=0\). If \(g_d=0\), then \(r_d=-f_d\ne0\) by the forward induction. Subtract from \(r\) a true \(g\,p_3(X)\) matching its value on each weighted dirty pair, with \(p_3\) interpolating \(r_i/g_i\) at the four distinct dirty labels. This column is in \(E_5\), vanishes on weighted clean sites and at the clean unweighted \(d\), and the difference is supported precisely on \(d\). In both cases the true \(E_5\) contains the \(d\)-axis.

Now the six pure directions \(\mathcal P_5(x)\) are independent on the six weighted clean sites. The four other directions \(g\,\mathcal P_3(x)\) vanish there and detect the four dirty pair values independently. The \(d\)-axis adds one more direction without changing either set of reads. All eleven directions lie in \(\mathcal S\), so \(\dim E_5=11=\dim\mathcal S\) proves \(E_5=\mathcal S\). The descending row induction finishes. No location, numerical novelty, or nonzero defect of the unweighted site was imposed.

### Every physical stage weighted, including a repeated clean clock

With nine dirty sites, there are six distinct weighted clean clocks and \(r\) vanishes on all of them. The forward induction already gives the contradiction; it used vanishing pooled dirty contributions, not pair equality in the dirty triple.

With eight dirty sites, the four are pairs. If the actual clean restriction of \(r\) is zero, the same forward induction applies. Otherwise we earn a seventh clean direction in \(E_5\) in addition to the six pure degrees at most five. The column \(r\) itself works unless its restriction on the seven clean sites equals some pure \(p(X)\) of degree at most five. In that exceptional situation, the six paid clean marks say \(\sum_{\rm clean}q_i x_i^j p(x_i)=0\) for \(0\le j\le5\). If these sites have six distinct clocks, group those marks. Their pooled clean masses are nonzero, so the six-label Vandermonde forces \(p=0\) on every clean site, contradicting \(r\ne0\) there. This specifically covers repeated clean clocks without dividing by individual signs. If they have seven distinct clocks, \(\deg p\le4\) is impossible: the marks paired with \(p\) would give zero for \(\sum_{\rm clean}q_i p(x_i)^2\), whereas cancellation of the dirty weights and pure degree-eight order make this \(\int_0^1 p(\lambda t)^2\,dt>0\). Hence \(\deg p=5\). Now the true \(Xr\in E_5\) restricts to \(Xp\), of degree six, which cannot equal a polynomial of degree at most five on seven distinct clocks. It supplies the seventh clean direction.

Both \(r,Xr\) agree across the four dirty pairs, so the six pure columns and the one added clean-direction column lie in \(\mathcal S\). The four independent \(g\,\mathcal P_3(x)\) directions vanish on clean sites and also lie in \(\mathcal S\). Together they give eleven independent \(E_5\) directions in \(\mathcal S\), hence again \(E_5=\mathcal S\), and the descending support argument finishes.

This is a proof-only supplement to the existing nonquadratic theorem and does not change its source, chronology, replay or assumptions. Combined with that theorem it removes exactly four weighted dirty labels when at least six pools are nonzero, regardless of their common defect profile. It does not address the five-pool front or any other count of weighted dirty labels; the unrestricted real strict SDIRK10 interval remains 15–17.
