# Both normalized endpoints are impossible in the visible three-clock pair

**Theorem.** Let a real strictly explicit 25-stage tableau satisfy the rooted order conditions through order sixteen, with \(f_8=9\), zero first reverse seed, and \(\dim L_6=7\). Assume the physical quadratic reverse seed has three numerical labels and six nonzero sites, the forward quadratic defect \(\mathbf q=2A\mathbf c-\mathbf c^{\odot2}\) has \(\mathbf b\odot\mathbf q\ne0\), and \(\mathbf b\odot F_4=L_3\). Then the two literal endpoint weights cannot both be \(1/72\). Together with the preceding [endpoint exclusion](../erk16-width25-eighth-nine-three-quadratic-labels-visible-pair-endpoints/README.md), this leaves both endpoint weights different from \(1/72\), with no zero ordinary weight except possibly at the original origin. No restriction is imposed on whether the fourth scalar primitive contributes to \(L_3/U\).

The proof uses a count of the **actual** head and clean sites. A factor common to two polynomials can create an exceptional numerical clock; its head weights are either governed by the same rational formula, cancel, or consume at least three actual physical sites. The count leaves only a finite list of genuine stopped primitives.

## 1. An actual combination of endpoint pure columns supplies a rational head law

Suppose \(b_o=b_t=1/72\), with \(o,t\) the literal origin and terminal. The endpoint exclusion proves all weights are live. As in the [visible-fit proof](../erk16-width25-eighth-nine-three-quadratic-labels-visible-triple/README.md), we have a genuine \(\mathbf u\in F_4\) with \(\mathbf h=\mathbf b\odot\mathbf u\), where \(\mathbf h\) is the normalized generator of \(L_3/U\). The six physical seed sites and the head sites \(h_i\ne0\) are disjoint, both endpoints are outside them, the \(b\)-pool on the physical seed sites at each clock is zero, and there are at least thirteen distinct nonzero \(\mathbf h\)-pools. Call a live site outside the seed and head supports *clean*.

Write \(W=F_7+CF_7\). It has rank eight and \(\mathbf b\odot W=U+\mathbf h\,\mathbb R[X]_{\le4}(\mathbf c)\) by the actual weighted fit in the endpoint proof. The endpoint pure columns \(\mathbf f_o,\mathbf f_t\) belong to \(F_8\); as \(F_8/W\) is one-dimensional, some nonzero pair of coefficients gives their linear combination in \(W\). By the explicit endpoint formulas there, its scalar profile is
\[
                        P(X)\coloneqq M(X)L'(X),\qquad
 L(X)\coloneqq\frac1{8!}\frac{d^8}{dX^8}\bigl[X^8(X-1)^8\bigr],                \tag{1}
\]
with \(M\) a nonzero affine polynomial, possibly constant. The two scalar endpoint profiles themselves are independent, so \(P\ne0\). Off the literal endpoints the pure combination has entries \(-P(c_i)\). Thus its weighted fit supplies a polynomial \(S\) of degree at most four such that
\[
              S(c_i)u_i=P(c_i)\quad\text{at every head site},\qquad
              P(c_i)=0\quad\text{at every nonendpoint clean site}.             \tag{2}
\]
Here \(S\ne0\) because \(P\), of degree at most eight, cannot vanish at all the head clocks. The fixed interior roots below are the seven simple roots of \(L'\); if \(M\) is not constant let \(\theta\) be its additional real root. It may coincide with a fixed interior root or an endpoint.

Let \(G\) be the monic greatest common divisor of \(P,S\), and set
\[
       g\coloneqq\deg G,\quad d\coloneqq\deg P,\quad s\coloneqq\deg S,\qquad
       P_0\coloneqq P/G,\quad S_0\coloneqq S/G.                                 \tag{3}
\]
At head clocks outside the roots of \(G\), the ratio \(u=P_0/S_0\) is exact and \(S_0\ne0\) there. Roots of \(G\) need separate physical treatment.

## 2. Exceptional clocks cost actual sites

The pooled head rows \(\mathbf h,\mathbf h\odot\mathbf u,\mathbf h\odot\mathbf u^{\odot2}\) have zero scalar moments through degrees \(11,7,3\), respectively. The last two identities are paid by the actual pure products \(\mathbf u^{\odot2}\in F_8,\ \mathbf u^{\odot3}\in F_{12}\) with output \(\mathbf b\). Therefore at each root \(\xi\) of \(G\) the two sums over actual head sites of that clock satisfy
\[
  \sum_{c_i=\xi} h_i(S_0(\xi)u_i-P_0(\xi))=0,\qquad
  \sum_{c_i=\xi} h_i u_i(S_0(\xi)u_i-P_0(\xi))=0.                               \tag{4}
\]
Indeed the expressions vanish off the roots of \(G\); interpolate the restrictions to those at most \(g\) numeric labels. Multipliers up to degree \(g-1\) stay in the just-stated budgets, including in the second equation since \(s\le4\) and \(d\le8\).

If that head fibre has at most two physical sites, either it obeys the rational ratio individually or its three head moments and ordinary \(b\)-pool all vanish. For one site, the first equation gives the ratio and forbids \(S_0=0\) since \(P_0,S_0\) are coprime. For two sites with different \(u_i\), the two rows in (4) give a nonsingular two-by-two system in the two discrepancies, so both discrepancies vanish. If their \(u_i\) are equal, either that value obeys the ratio or the two \(h_i\)'s cancel; then the two \(b_i=h_i/u_i\) cancel too. At \(S_0=0\), \(P_0\ne0\), so (4) gives vanishing \(h\) and \(hu\) pools and implies exactly the latter cancellation if there are two sites. Only head fibres with **at least three actual sites** need to be removed from this rational moment argument.

Let \(K\) be the monic product of the distinct \(G\)-roots that have at least three physical head sites; put \(k=\deg K\), so \(k\le g\). Multiplying the three moment families by \(K\) kills these sites. On all remaining nonzero pooled head labels it is legitimate to substitute \(u=P_0/S_0\) in the three moment families, even for the two-site cancellations just proved. The signed masses \(K(\xi)(\sum_{c_i=\xi}h_i)/S_0(\xi)^2\) then annihilate the polynomial space
\[
       S_0^2\mathbb R[X]_{\le11-k}
            + S_0P_0\mathbb R[X]_{\le7-k}
            + P_0^2\mathbb R[X]_{\le3-k}.                                    \tag{5}
\]
Terms with a negative upper degree denote zero. The numerical masses are not all zero: at most \(k\le4\) of the at least thirteen nonzero pooled head labels were masked, and benign fibres with \(S_0=0\) have zero \(h\)-pool.

Let \(\ell\coloneqq\max(d,s+4)\), which is seven or eight. The space (5) is the full space of polynomials through degree \(2\ell+3-2g-k\). To see this, factor out \(S_0\) from the first two summands. By coprimality their intersection after this factor has dimension \(12-\ell+g-k\), computed by the degree of a multiple of \(S_0P_0\). Their span after the factor thus has dimension \(8+\ell-g-k\), filling all polynomials through degree \(\ell+7-g-k\). On restoring the factor, its intersection with the third summand consists of \(P_0^2\) times multiples of \(S_0\) of degree at most \(\min(3-k,s+\ell+7-2d-k)\). This dimension is \(g-k+1\) when \(\ell=7\), and \(g-k\) when \(\ell=8\). The resulting dimension is \(2\ell+4-2g-k\), the full claimed space. Thus there are at least
\[
                                    2\ell+5-2g-k                              \tag{6}
\]
distinct unmasked head labels with nonzero masses, by scalar interpolation.

## 3. The physical count determines the few surviving factor patterns

Let \(e\) count the fixed interior roots of \(L'\) at which \(G=0,\ P_0\ne0\). Every such root needs either a clean live site there or one of the masked head fibres there. To see this, consider the moment measure of \(P_0(X)\,dX\) through test degree \(g+1\). On the actual head sites subtract the \(\mathbf h\)-moments of \(S_0\) times the test polynomial. Outside the \(K\)-fibres the difference vanishes pooled by (2) and (4). The seed contribution cancels; the remaining numerical functional is supported at clean sites and the masked head labels, hence only at the two endpoints and the roots of \(G\) (a clean root of \(P\) not in \(G\) contributes zero). A cardinal polynomial on these at most \(g+2\) possible labels isolates any chosen fixed root with \(P_0\ne0\). Using the positive ordinary Lobatto rule from the [visible-fit proof](../erk16-width25-eighth-nine-three-quadratic-labels-visible-triple/README.md), its integral against \(P_0\) is nonzero: at that grid node the ordinary Lobatto weight and \(P_0\) are both nonzero; all other Lobatto contributions are zero by the cardinal or \(P_0\). All moment tests are within the paid budgets.

Let \(k_F\le k\) count the masked roots among these \(e\) fixed interior roots. Counting the six seed sites, two endpoints, (6) **unmasked** head labels, at least three sites at each masked head label, and the \(e-k_F\) additional clean sites gives
\[
                              25\ \ge\ 13+2\ell-2g+2k+e-k_F.                 \tag{7}
\]
When \(d=7\), \(e=g\). When \(d=8\), \(e=g\) if \(G\) does not contain the factor \(X-\theta\); otherwise \(e=g-1\). This latter count holds also if \(\theta\) coincides with a fixed root: cancelling one of two coincident factors does not remove that numerical root from \(P_0\), while cancelling both removes just one numerical root. For a moving endpoint or a non-grid moving root, cancelling it contributes no fixed interior label.

For \(\ell=7\), (7) leaves only \((g,k)=(2,0),(3,0),(3,1)\). For \(d=7,\ell=8\), only \((g,k)=(4,0)\) remains. For \(d=8\), the only cases are:
* \((g,k)=(3,0)\) with \(e=2\);
* \((4,0)\) with \(e=3\) or \(4\);
* \((4,1)\) with \(e=3,k_F=1\).

In each case the displayed lower count is at least 24. Hence there is at most one spare physical position. A benign exceptional head group not obeying the rational ratio individually would have two cancelling sites and **no** nonzero counted head pool; it would occupy two spare positions. This is impossible. Thus at every unmasked actual head site \(S_0(c_i)u_i=P_0(c_i)\) holds individually.

In the viable cases with a moving root \(\theta\) not on the fixed Lobatto grid, either \(P_0(\theta)=0\) or \(\theta\) has been cancelled by \(G\). In the latter case \(\theta\) cannot be a masked label: (7) would miss one required fixed clean site, because \(k_F<k\), and exceed 25 in the only allowed \(k=1\) case. The same cardinal-moment argument at \(\theta\) now gives zero ordinary \(P_0\)-weighted clean pool there (it has zero contribution from the fixed Lobatto rule). As this nonrequired clean label has at most one spare physical position and \(P_0(\theta)\ne0\), there is no actual clean live site there. All clean labels capable of a nonzero \(P_0 K\)-read are therefore fixed grid labels.

In the first group \(\ell=7\), the polynomial \(R\coloneqq P_0K\) is a quartic or quintic consisting of distinct fixed interior roots. In the \(d=7,\ell=8\) group it is a cubic of fixed interior roots. In the \(d=8\) group it is a quartic or quintic of fixed interior roots if \(e=g-1\); the cancellation just discussed really removes the moving factor, also in the coincident-root case. The extra factor \(K\) for \(k=1\) is a fully cancelled fixed root with \(P_0\ne0\), hence distinct from all roots of \(P_0\). The single different pattern \(d=8,g=4,k=0,e=4\) gives a quartic consisting of three distinct fixed interior factors and the one remaining linear factor \(X-\theta\), allowing coincidence.

## 4. The last actual clean read contradicts all surviving patterns

In all the counted cases there is a clean site at a required fixed interior root not masked by \(K\) (indeed at least two). Choose the last physical clean site with \((1-c_i)b_iR(c_i)\ne0\), of clock \(a\). It lies on the fixed grid, is different from \(1\), and \(R(a)\ne0\). The actual row \(\mathbf b\odot Y R(\mathbf c)-Y K(C)S_0(C)\mathbf h\), after subtracting its seed part in \(U\), is supported only on clean sites. On unmasked heads this is the earned rational fit, and on masked heads it follows from \(K=0\). The input is zero at all physical sites after the selected one.

The subtracted seed row transposes into \(L_4\). The head term's mark polynomial has degree \(1+k+s-g\le2\) in these cases, so it transposes into \(L_6\) or earlier. The [actual reverse primitive](../erk-native-paid-primitive-and-physical-reverse-port/RKPaidReversePrimitiveFlag.lean) for the input \(Y R(1-Y)\) has degree at most six and its residual belongs to \(L_6\). All these rows vanish at the clean receiver. Strictness of the transpose therefore gives
\[
                            \int_a^1(1-X)R(X)\,dX=0.                           \tag{8}
\]
For the moving-linear-factor quartic, repeat with an additional factor \(Y\) on the entire input. Its signalled clean support is only smaller, and the degree-six primitive and head marks are still paid. This gives \(\int_a^1(1-X)^2R(X)\,dX=0\).

After reflecting \(X\mapsto1-X\), the fixed cubic/quartic/quintic cases of (8) are the integral of \(X\) times a factor on three, four or five distinct interior grid roots, to a complementary grid node (possibly endpoint \(1\)). The moving-factor case gives two moments for \(X(X-\vartheta)Q_3(X)\) and \(X^2(X-\vartheta)Q_3(X)\), with \(Q_3\) the three-root factor and \(\vartheta=1-\theta\). Write \(m_j=\int_0^{1-a} X^{1+j}Q_3(X)\,dX\), \(j=0,1,2\). The two equations imply \(m_0m_2-m_1^2=0\), regardless of \(\vartheta\), including coincident roots.

The bundled exact replay verifies 175 cubic, 140 quartic, 63 quintic fixed-factor stops and 175 nonzero moving-factor determinants. The monic rational fixed grid reduces at \(103\) to seven distinct roots in the degree-four splitting field, away from both endpoints; the same simple-root transfer used by the [fixed-grid proof](../erk16-width25-fixed-grid-left-masks-one-right/README.md) applies at a place of the characteristic-zero splitting field above \(103\). Only the fixed roots and primitive denominators are reduced. The unknown linear root is eliminated before the checks, not reduced as a tableau entry. Thus (8) and the two-moment alternative are impossible, proving the theorem.

Run `python -B replay.py` with the included python-flint requirement. This is a written scoped theorem and exact coefficient check, not a new unrestricted stage floor or an end-to-end Lean claim.
