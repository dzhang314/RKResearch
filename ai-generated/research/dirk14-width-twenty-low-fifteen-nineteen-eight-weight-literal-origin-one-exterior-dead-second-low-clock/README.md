# Both low-clock one-exterior dead-second layouts are impossible

Use the normalized real width-twenty DIRK14 seven-pair chart with ranks \((12,15,19,20)\), eight ordinary nonzero weights, a weighted literal first class, and one ordinarily weighted exterior singleton. Suppose that the second proper retained debut is head-dead. By the [dead-second tail theorem](../dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-one-exterior-dead-second-tail/README.md) this is an actual weighted raw at stage \(8\) with clock \(r\), diagonal zero, and an earlier exterior ghost at stage \(7\) with the same clock \(r\) and diagonal zero.

**Low-clock exclusion.** Neither \(c_4=0\) nor \(c_4=c_2\) is possible, whether the first live proper row is stage \(5\) or stage \(6\).

**Surviving-prefix theorem.** Under the same dead-second assumptions, the first three ghost clocks \(c_2,c_3,c_4\) are distinct and nonzero. The first live proper row is \(5\) or \(6\), and the mask has a noninvariant \(U=F_6^0\). These three-proper-clock prefixes remain open. The dead-third case and the unrestricted real stage bound are not changed.

## 1. Physical prefix and real affine identities

The [dead-prefix theorem](../dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-one-exterior-dead-prefix/README.md) gives five ghosts before stage \(8\), no pair completion in this prefix, and a noninvariant \(U\). The only non-ghost raws before stage \(8\) are the literal origin and the first proper live raw, with clock \(a\ne0,r\). At every non-ghost raw the true scalar \(C(5)\) identities hold, since \(F_5\) is supported on the exterior ghosts.

At least three ghosts precede the first proper row. Otherwise the exact degree-four sign test \(x(x-a)(x-u)^2\) forces there to be exactly two earlier ghost raws with distinct nonzero clocks other than \(a\), both with nonzero taps from this row. The first of those ghosts is the earliest physical nonzero clock, so the true cubic head \(\mathbf g=A\mathbf c^{\odot2}-\mathbf c^{\odot3}/3\in F_3\) is nonzero there by \(C(2)\). The two pure advances \(A\mathbf g\in F_4\) and \(AC\mathbf g\in F_5\) vanish at the first proper row. Solving its two clock moments on those two distinct earlier ghost clocks forces its tap into the earliest ghost to be zero, a contradiction. Hence stages \(2,3,4\) are ghosts, \(a\) occurs at \(5\) or \(6\), and the other of \(5,6\) is a ghost, denoted by its clock \(d\).

As in the [exact rooted clone argument](../dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-four-ghost-clock-obstruction/README.md#1-exact-rooted-duplicates-can-be-deleted), \(c_2,c_3\) are distinct and nonzero. A zero among these first two, or a repeat of their first proper clock at the other, clones the origin or the earlier proper row, respectively, by equal grouped taps and \(C(2)\). Deleting a clone transfers all later taps to its equivalent earlier row and preserves every rooted weight; such a deletion is forbidden by the paid original width-twenty lower bound. In the same way a zero at row \(4\) with \(g_4=0\) would clone the origin, and a repeat of either earlier proper clock at row \(4\) with equal \(g\) would clone that row by the first two scalar moments.

In the present five-axis mask, \(F_3\) is the kernel of the first four clock rows of \(\alpha\), as earned in the dead-prefix theorem. If \(F_3\) is moving, this requires five distinct support clocks and nonzero \(\mathbf g\) on all five ghosts; the first two pure advances then give \(F_4=\mathbf g\mathcal P_1(C),F_5=\mathbf g\mathcal P_2(C)\). Thus a repeated \(c_4=c_3\) is impossible: different values of \(g\) at the two repeated raws and \(g_2\ne0\) would make \(F_3\) moving despite the repeated clock. In the case \(c_4=c_2\), \(F_3\) is invariant at \(c_2\) and \(g_4\ne g_2\). In the case \(c_4=0\), \(g_4\ne0\) and \(F_3\) is moving.

Use time units \(a\), so the first proper live clock is now \(1\), and write \(s=c_2/a,\ t=c_3/a,\ y=r/a\). Use \(d\) below for the fourth ghost's clock divided by \(a\), and \(\delta_i=A_{ii}/a\). Set \(S=s+t,\ p=st,\ Q=x(x-s)(x-t)\). In the two cases being excluded, the proof of the [low-clock affine identities](../dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-low-clock-last-ghost/README.md#1-the-two-affine-identities) applies with these meanings. That derivation uses the \(F_4,F_5\) ranks and the values on precisely the first three ghost raws, not that there are four ghost axes in total: in the zero case the moving flag just proved gives the same \(\mathbf g\mathcal P_1,\mathbf g\mathcal P_2\); in the repeated case it gives the same invariant \(\mathbf g\)-line with its unequal repeated values. The first true \(C(2)\) and \(g_3=0\) tests in that repeated case again earn the denominators \(s-2t,2s-t\) before taking affine ratios. Thus the genuine columns
\[
   \mathbf u=AQ(\mathbf c)-\mathcal JQ(\mathbf c),\qquad
   \mathbf v=A[(x+S)Q](\mathbf c)-\mathcal J[(x+S)Q](\mathbf c)
\]
in these normalized units obey \(\mathbf v=w(C)\mathbf u\) and \(A\mathbf u=\eta\mathbf g+z(C)\mathbf u\) with exactly the coefficients there. In particular the two equations of that proof apply to the fourth ghost even though a fifth ghost comes later here: they evaluate only its original strict prefix and its own diagonal.

The fifth ghost has clock \(y\), by the true dead-second tail constraint. If \(c_4=0\), moving \(F_3\) forces all five ghost clocks distinct; if \(c_4=c_2\), the four required \(\alpha\)-support clocks across \(s,t,s,d,y\) also force \(d\ne s,t,y\). The corresponding \(d=0\) possibility in the repeated case is excluded in each layout below.

The trimmed prefix of seven stages has full order seven and first two adjoint primitive rows zero, by the earlier dead-second results. Write its data scaled to step \(1\) as \(\widehat A,\widehat b,\widehat c\); thus \(\widehat c_7=1,\widehat A_{77}=0\). Its last weight \(\widehat b_7\ne0\) by the width-seven floor. Also \(\widehat b_6\ne0\): if not, the first adjoint equation at column \(6\) would give \(\widehat b_7\widehat A_{76}=0\), allowing exact deletion of stage \(6\). Since \(\widehat c_6\ne1\) (it is \(d/y\) or \(1/y\)), the second adjoint equation at column \(6\) gives
\[
                         \delta_6=(y-c_6/a)/2 .
\tag{1}
\]
Here the only possible later contribution in that column has factor \(1-\widehat c_7=0\); division uses the earned nonzero weight and clock difference.

## 2. First live proper row at stage 5

The [actual two-clock Radau lemma](../dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-four-ghost-clock-obstruction/README.md#3-two-available-proper-clocks-force-the-exact-radau-data) applies to the row \(5\), since its scalar exactness and the two pure advances do not use the total number of ghost axes. It gives \(S=6/5,\ p=3/10,\ \delta_5=0\). In this case the affine primitive ratio is \(w(x)=4/5+8x/5\).

For completeness, \(d=0,1\) cannot be allowed in transferring the interposed quadratic. For \(d=0\), only the invariant \(c_4=c_2\) case survives the distinct ghost clocks. At actual ghost \(6\), \(v_6=(1+S)u_6\), while \(v_6=w(0)u_6\). Thus \(u_6=0\) and its tap into row \(5\) is zero. Also \(g_6=0\), so \((A\mathbf g)_6=0\) by \(F_4=\operatorname{span}(\mathbf g,\mathbf u)\). The two initial scalar moments and this last identity annihilate all proper taps into rows \(2,3,4\), splitting the repeated \(s\) because \(g_2\ne g_4\). Hence row \(6\) clones the origin and can be deleted. For \(d=1\), both primitives of \(Q\) and \((x+S)Q\) vanish there, and \(v_6=(1+S)u_6\) conflicts with \(w(1)u_6\) unless \(u_6=0\). This gives aggregate zero tap into \(\{5,6\}\), since \(Q(1)\ne0\). In the moving case \(\mathbf u=\beta C\mathbf g\) with nonzero \(\beta,g_6\) makes this impossible. In the invariant case \(g_5=g_6=u_5=u_6=0\), so their \(A\mathbf g\) values also vanish. The first two moments give identical pooled \(s,t\) taps at rows \(5,6\), the \(A\mathbf g\) test splits the two \(s\) taps identically, and their equal row sums give equal origin taps. Both have zero pooled tap into their own duplicate group. Rooted induction therefore clones row \(5\) at ghost \(6\), including the possibly nonzero actual diagonal at \(6\), and transfers all later taps upon deletion. This is impossible. Consequently \(d\notin\{0,s,t,1,y\}\) here.

The interposed cross product in the low-clock proof is now legitimate on the actual row \(6\). It yields \(-5\delta_6^2+(2-4d)\delta_6+d^2-d=0\), because its outer factors \(d(d-1)Q(d)\) are nonzero. With (1) this is
\[
                            E=-5y^2+2dy+7d^2+4y-8d=0.
\]
The trimmed order-seven scalar quadrature on \([0,y]\) has every node among \(0,s,t,1,d,y\), hence gives the degree-six nodal product \(Q(x)(x-1)(x-d)(x-y)\) primitive zero at \(y\). Put
\[
                       L=4200\,y^{-3}
                              \int_0^y Q(x)(x-1)(x-d)(x-y)\,dx .
\]
This is a polynomial, with \(y\ne0\) already earned. The resultant of the quadratic \(E\) and the affine \(L\) in \(d\), computed with their displayed degrees, is
\[
              21y^2(8y-5)\,P(y),\qquad
              P(y)=20(y-1)^2(y-2)^2+(4(y-1)-1)^2>0
\]
for all real \(y\). The two squares have no common root. An actual common root makes the fixed Sylvester determinant zero even at a degree drop, so \(y=5/8\) is necessary.

This cannot hold for two actual distinct proper weighted labels in this chart. Indeed form the product of \(5a-8r\) over all 42 ordered distinct root roles in \(W_T\), now in any common units of \(a,r\). The product is a polynomial over \(\mathbb Z[1/6435]\), and its degree is at most twelve: at infinity only twelve roles involve the single linearly growing root. The two independent interpolations in the replay give full degree twelve and irreducible-factor degrees \([2,10]\) modulo \(19\) and \([1,5,6]\) modulo \(29\). Their proper subset degree sums are disjoint. The leading degrees are full in both reductions, so clearing the fixed denominators and using Gauss's lemma proves irreducibility over \(\mathbb Q\). The simple quadratic factor \(T^2+10T+15\) at \(19\) has a root \(12+4u\), \(u^2-u+2=0\), where the proper \(W\) is square-free. Hensel's lemma and irreducibility give all roots of the characteristic-zero product a place with that residue. The [square-free quadratic place exclusion](../dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-squarefree-quadratic-complete/README.md) applies to this original real chart, so \(5a=8r\) is impossible. This eliminates the stage-5 live low-clock case.

## 3. First live proper row at stage 6

The fourth ghost is now stage \(5\), before the first non-ghost proper raw. If \(d=0\) in the invariant repeated case, it has \(u_5=0\) since \(Q\) vanishes throughout its prefix and its clock is zero. Also \(g_5=0\) and therefore \((A\mathbf g)_5=0\). The same zero-moment and duplicate argument as in §2 kills all its proper taps and deletes it. The moving case already excludes \(d=0\). Hence \(d\ne0,s,t\), and there is no earlier proper retained tap into the fourth ghost. The zero-tap result of the low-clock identities gives
\[
                           B_0=6p-S^2\ne0,\qquad
                           d=Sp/B_0,\qquad \delta_5=0 .
\]
In particular \(S\ne0\). Thus at every ghost preceding row \(6\), the value of \(\mathbf u\) is \(-\mathcal JQ\) at its clock, including at the fourth ghost because its diagonal is zero and earlier inputs vanish. Put \(\delta=(y-1)/2\) by (1).

Three equations follow from the actual \(C(5)\) row \(6\) and the trimmed scalar order seven:
\[
 \begin{aligned}
 F&\coloneqq 60B_0\left[(1-d)Q(1)\delta-\int_0^1 (x-d)Q(x)\,dx\right]=0,\\
 G&\coloneqq 120\left[\delta\mathcal JQ(1)-\int_0^1\mathcal JQ(x)\,dx\right]=0,\\
 H&\coloneqq 4200B_0\,y^{-3}\int_0^y Q(x)(x-d)(x-1)(x-y)\,dx=0 .
 \end{aligned}
\tag{3}
\]
For \(F\), the polynomial \((x-d)Q\) is zero at all preceding raws, so the actual output only uses the diagonal at \(1\). For \(G\), \(A\mathbf u\in F_5\) and \(u_6=0\); spend exact \(C(5)\) on \(\mathcal JQ\) of degree four. For \(H\), use the degree-six product vanishing on all trimmed actual nodes, even if some clocks coincide. After inserting \(d=Sp/B_0\), all three expressions are polynomials. No division by \(Q(1)\) or \(1-d\) was used.

Explicitly \(G=-20Sy+30S+30py-50p+15y-21\). When \(y=5/3\), it forces \(S=6/5\), and the two specialized equations \(F,H\) are coprime in \(p\) by the exact replay. Otherwise substitute
\[
                     p_*(S,y)=\frac{20Sy-30S-15y+21}{10(3y-5)} .
\]
If \(S=6/5\) in this branch, it gives \(p=3/10,\ d=1\). The actual trimmed support then has only the clocks \(0,s,t,1,y\), so scalar degree-six exactness applies not just to the padded product in \(H\), but also to \(Q(x)(x-1)(x-y)\) and its \(x\) multiple. Their two primitives at \(y\) have monic gcd \(y^3\) in this special hull, so \(y\ne0\) excludes it. This handles the \(d=1\) hull forced by the exceptional \(S=6/5\) branch, without silently dividing away that coefficient.

For the remaining \(y\ne5/3,\ S\ne6/5\), make the two polynomials
\[
       F_2=10(3y-5)^2 F(S,p_*,y)/(5S-6),\qquad
       H_3=10(3y-5)^2 H(S,p_*,y).
\]
Their degrees in \(S\) are at most two and three respectively. The replay checks the fixed Sylvester determinant
\[
 \operatorname{Res}_S(F_2,H_3)=72900(2y-3)(3y-5)^3(5y-7)^7P(y)T(y),
\]
where \(P\) is the positive quartic from §2 and
\[
                 T(y)=200y^6-1400y^5+4274y^4-7269y^3+
                                    7253y^2-4032y+980 .
\]
The signed Sturm lists at \(-\infty,+\infty\) are respectively \(+,-,-,+,+,-,-\) and \(+,+,-,-,+,+,-\), both with three changes, so \(T\) has no real root. An actual common finite \(S\) zero implies the indicated determinant is zero regardless of leading-degree losses. Thus only \(y=3/2,7/5\) remain. With \(G\) enforced, the exact gcd of the specialized original \(F,H\) as polynomials in \(S\) is respectively \(1,S^2\). The latter gives \(S=0\), already excluded by the zero-tap formula. This closes the stage-6 live low-clock case without any new valuation argument.

## Replay

The exact small replay checks both eliminations, the signed Sturm counts, the exceptional smaller hull, and the degree-twelve proper-pair norm. Its modes use independent interpolation methods in the same audited splitting infrastructure. It does not rerun the full quadratic residue exclusion.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
