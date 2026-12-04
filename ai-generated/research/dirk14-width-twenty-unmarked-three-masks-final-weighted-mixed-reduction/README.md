# The final regular rank-three cell requires a proper weighted mixed direction

**Scope.** Consider the remaining original real ordinary width-20 order-14, cleared non-\(C(2)\) three-mask \(f_4=4\), nonzero moving coupling family with ranks \((e_6,e_7,e_8,e_{11})=(13,14,15,20)\), invariant adjoint rank three, no irregular poles and a repeated exterior terminal. At \(e_9=16\), some actual proper-clock eliminated weight under the full causal local projection must move nontrivially in the \(\beta=Ybw\) direction under \(N\). If the three invariant dimensions are spent on the terminal pair, the first proper pair, and a repeated mask, the cubic defect must be nonzero on that mask pair; its earliest reflected row must lie strictly between second and third actual weighted proper events, with the first proper class still undisturbed. At \(e_9=17\), the quadratic moving coefficient on \(NU_r\) is nonzero with kernel exactly \(M_4\cap U_r\). These are necessary restrictions, not a full closure of this residual.

## 1. Exact scalar degree-four slope and the late-origin check

Use the [true uniform moving bands](../dirk14-width-twenty-unmarked-three-masks-live-pole-uniform-ranks/README.md). In this cell \(M_5=U_r+\alpha\mathcal P_1(Y)\) and \(M_6=U_r+\alpha\mathcal P_2(Y)\), because the actual nonzero \(T\) is constant at \(k=3\). Assume \(e_9=16\) so \(M_4=U_r+\mathbb R\alpha\), where \(\alpha=bw\). Then \(NU_r\subset M_5\). Write the polynomial move of \(N u\) for \(u\in U_r\) as
\[
                   Nu\equiv\lambda(u)\alpha+\mu(u)\beta\pmod{U_r}.
\]
These are unique true linear functionals on \(U_r\). Project all \(U_r\) by genuine clock-local physical echelon reduction, as in the previous packets. Write \(B=\pi NE,\ Q=I-E\pi,\ X\) the retained diagonal, \(v=\pi b,\ h=\pi\alpha\). At each original numerical clock \(r\) let \(q_r=Q(b\mathbf1_{Y=r})\in U_r\) be the **actual** removed weight component. Because \(Q\) commutes with the clock, for all polynomials \(P\)
\[
                  Q(bP(Y))=\sum_r P(r)q_r .
\]
The scalar exact moments survive since every \(q_r\) and every vector of \(U_r\) kills summation.

Write \(D_4\equiv\gamma\alpha\) and \(D_5\equiv\delta\alpha+\epsilon\beta\pmod{U_r}\). For \(\deg P\le4\) the exact projected primitive formula is consequently
\[
 B(vP(X))-v(JP)(X)
 =h\left(\gamma P_3+\delta P_4-\sum_r\lambda(q_r)P(r)
       +X\left[\epsilon P_4-\sum_r\mu(q_r)P(r)\right]\right).
 \tag{1}
\]
This follows from the true original \(D_1=D_2=0\), the local \(D_3\), and exact correction \(-\pi NQ\); no numerical replacement of a local fibre is presumed.

Suppose \(\mu(q_r)=0\) at all nonzero numerical clocks \(r\). For anchored scalar \(P(0)=0,\deg P\le3\), (1) has constant error. The projected commutator is in \(h\mathcal P_1\): its genuine original value is in \(M_5\), \(NQ(bP)\in M_4\) by the asserted proper slope vanishing, so \(N^2 Q(bP),YNQ(bP)\in M_5\). The other exact commutator corrections use \(N U_r\subset M_5\), irrespective of their origin coordinates. This pays the same first-two head tests and explicit third proper projected diagonal as in the [old constant-error proof](../dirk14-width-twenty-unmarked-three-masks-repeated-terminal-rank-two-exclusion/README.md#2-the-third-proper-projected-pivot-is-explicit-independently-of-the-terminal-placement). Let \(z_1,z_2,z_3\) be the first distinct proper weighted projected witnesses; exact real moments guarantee their existence. Their first two heads are nonzero by those anchored tests.

If a genuinely weighted projected origin is before the third, its head is nonzero since \(\alpha=w_s b\) on origin and projection commutes with the clock. Use \(P=X(X-z_1)(X-z_2)\). Its scalar input is zero through the preceding prefix and the third has zero diagonal, so the actual output through third is zero. The constant multiplier must vanish by its origin entry \(JP(0)=0\) and \(h\ne0\). Thus \(JP\) would vanish at \(z_1,z_2,z_3\) and doubly at zero: five roots in degree at most four, impossible.

If there is no weighted origin preceding the third, do **not** assume the nonanchored term is zero: by (1) its exact slope is \(\epsilon P_4-\mu(q_0)P_0\). On degree-at-most-four polynomials impose this one linear relation together with \(P(z_1)=P(z_2)=0\). Their input space has dimension at least two, the numerical output is literally zero through the explicit third, and their three primitive values have rank at most one by (1). A nonzero kernel primitive has degree at most five, root at zero, double roots at \(z_1,z_2\), and a root at \(z_3\), impossible. This covers the late-origin placement even when \(\mu(q_0)\ne0\). Therefore some proper \(q_r\) must have nonzero \(\mu(q_r)\).

## 2. If the extra dimension is on a repeated zero-weight mask

Suppose \(U_r\) consists of the terminal pair difference, the first proper pair difference \(\eta_u\), and a repeated mask difference \(\eta_m\). Every original mask weight is zero, so only the proper pair contributes any nonzero \(q_r\) away from the origin: it is a nonzero multiple of \(\eta_u\), the removed weight at the first weighted proper row. Section 1 forces \(\mu(\eta_u)\ne0\). The actual \(D_3\) has zero terminal component (it vanishes at true \(s\) and the terminal line is a literal pair), and nonzero first proper component. Since \(ND_3\in M_4\), \(\mu(D_3)=0\). Hence \(D_3\)'s mask component and \(\mu(\eta_m)\) are both nonzero.

The earliest reflected row of this mask pair is after the actual second proper event \(v\): before then, on an unweighted mask coordinate \(D_2=0\) forces the sole older proper tap zero, so \(D_3\) there is zero. The two-coordinate mask component could not be nonzero with such an earlier zero. At the actual second proper pivot \(N\eta_m\) is zero by its earlier physical order in reflection, and there is no local exterior direction at that different clock; the moving affine polynomial \(\lambda(\eta_m)+\mu(\eta_m)Y\) therefore has the root \(v\). If the first mask coordinate followed the third proper event, that would give another root at the genuine third weighted proper pivot. If before the mask the first proper pair had returned, summing its two then-zero entries of \(N\eta_m\) would give a root \(u\), using its nonzero ordinary/head pool at the proper clock. A weighted alternate singleton similarly gives a root \(u\) individually. Since the affine slope is nonzero, neither can happen. This is the asserted narrow mask geometry, derived from actual chronology rather than assumed support disjointness; mask clocks may share numerical labels with exterior clocks.

## 3. The extra degree-nine local direction when \(e_9=17\)

Here \(M_4\cap U_r\) has dimension two, while \(M_5\cap U_r=U_r\) has dimension three. Define \(q(u)\) on \(U_r\) to be the coefficient of \(Y^2\alpha\) in the true outgoing \(Nu\) modulo \(U_r\). Its kernel is exactly \(M_4\cap U_r\). One inclusion is the genuine grade advance. Conversely if \(q(u)=0\), then \(Nu\in M_5=\operatorname{Ann}E_8\), so \(u\) kills every unary extension of a stage vector through grade eight. Every actual rooted product of total grade nine with two positive-grade factors uses factors of grade at most eight. All values through grade eight agree on each local same-head class, since all of its differences are in \(U_r\subset M_5\). Therefore every such product is also annihilated by \(u\). Using the exact rooted recursion, \(u\) annihilates \(E_9\), i.e. \(u\in M_4\cap U_r\). In particular the quadratic mode is genuinely present; it cannot be erased merely by changing the choice of a basis for local directions.

## Replay

Both modes verify the exact linear slope, the distinct-root count for early and late origins, and the rank/clock kernels. All other rooted-pairing, moving-space and chronological claims are direct pinned mathematical inputs.
