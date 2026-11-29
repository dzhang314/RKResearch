# An off-mesh tenth forward pilot cannot produce order twelve in 20 rows with the truthful five-row reverse bank

This extends the [seven-Lobatto on-mesh pilot result with endpoint transmissions](../erk12-twenty-seven-lobatto-transmitted-origin/README.md) to any real pilot clock **not on the scalar mesh**. It excludes the corresponding signed-splice width 20, not arbitrary real explicit tableaux. The exact real upper remains [21 stages](../erk12-twenty-one-real/README.md).

## Fixed chart, moved pilot

Take the same nine-row forward bank and quartic decoder \(D_0\), but append the actual integral row \(I_dD_0\) at any real \(d\) outside the seven-site Lobatto mesh. Take
\[
             D=D_0+J(E_d-\operatorname{ev}_dD_0),
\quad
 J\in U_6^0=\langle X(X-1)(2X-1),X(X-1)(2X-1)^3\rangle,
 \quad J(d)=1 .
\]
Here \(E_d\) is the tenth physical coordinate. All lower profiles through size five are exact. Use the same five actual reverse donors as the earlier chart, with a truthful stage at the mixed reverse clock \(r\) from the five interior reflected Lobatto sites, the degree-two decoder \(D_R\) from its points \(0,1,r\), and the conventional five signed fusions and attachment \((I-TE)D\). Allow arbitrary real causal scalar innovations, including all endpoint receivers and transmitters. Every one of the seven scalar masses is live. The only way the stated geometry can have 20 literal rows after the signed fusions is via at least two additional scalar-to-forward fusions; the positive-donor survival argument is supplied below.

The old size-six and nonunary size-seven span \(U^0\) is \(X(X-1)(X-\tfrac12)\mathbb R[X]_{\le3}\) from the exact forward replay. Every source in this span is truthful at the appended stage itself; each of its children has size at most five. So the released forward discrepancy is \(h\mapsto h-Jh(d)\). Its new image \(U\) is exactly the degree-at-most-six space vanishing at \(0,1,\tfrac12,d\), and the released size-six image is a line. The size-eight bush also reads truly at all four of those clocks: its actual forward derivative values are simply the pure seventh powers of the row clocks. Its discrepancy is monic of degree seven, hence together with \(U\) spans
\[
       X(X-1)(X-\tfrac12)(X-d)\mathbb R[X]_{\le3}.
\]
This uses a single genuine size-eight tree rather than any higher stage assumption.

## A compulsory midpoint sensor and a forced release direction

Let \(y_i=1-x_i\), \(q_3(Y)=Y(Y-1)(Y-r)\), and
\(\Delta_i=-I_{y_i}q_3+\sum_{j<i}\Gamma_{ij}q_3(y_j)\).
The necessary length-three rooted source tests on the just stated four-dimensional span force zero \(\Delta_i\) at all four nonmidpoint interior Lobatto sites. Indeed a source from size six, nonunary size seven or the size-eight bush has no internal high child, later sources receive strictly shorter and honest reverse words, and the seven-site degree-eleven moments cancel the nominal terms by Fubini. Evaluation of the span on these four sites is invertible since \(d\) is off the mesh and all weights are live. Call these sites *active* in this packet.

At the first active reverse clock \(a\), an endpoint cannot be a nonzero probe for \(q_3\). All 20 exact possible integrals \(I_aq_3\) are nonzero, so the midpoint scalar stage must precede this first active row and transmit a nonzero coefficient to it. In particular \(r\ne1/2\). In the weighted transpose the midpoint scalar stage cannot fold into any forward row: it has a genuine precursor at the first active clock, which is not a forward clock and cannot cancel in the attached forward block. The same clock distinction excludes any direct forward fold of the four active rows. Thus the only possible two forward fusions at width 20 are the scalar endpoints \(0,1\). Neither may transmit into the midpoint or any active scalar row, since those predecessors are physically distinct and the transpose would obstruct its claimed fusion. Transmission between old merged rows, if present, is irrelevant to the active tests.

The five positive old reverse donors are distinct at this point by the [physical signed-fusion argument](../erk12-twenty-seven-lobatto-transmitted-origin/README.md): the first interior scalar stage is now the unmerged midpoint, and the old fifth-donor decoder coefficient \(Y(Y-1)/(r(r-1))\) has nonzero primitive there and vanishes at both endpoint probes. Strictness and the nonzero physical seed taps distinguish every subsequent positive row, including repeated clocks \(1,r\). The ten forward rows themselves are distinct. If the new off-mesh clock repeats one of the old rough \(1/3,2/3\) clocks, the corresponding old row fails the incoming degree-two or degree-three test whereas \(I_dD_0\) is truthful through size six; the checker replays these exact comparisons. Other repeated old clocks are on-mesh and so are excluded for \(d\). Hence no uncounted literal row can buy the missing endpoint fusion.

The midpoint reverse discrepancy is precisely
\(\Delta_m=-I_{1/2}q_3\ne0\), another exact finite sign/zero test. Take a linear combination of genuine size-six forward shapes with **old** discrepancy \(J\); it exists by the actual old two-dimensional span. Its released discrepancy is identically zero. In the true length-four primitive context \(LY^3\), the only possibly unpaid source is therefore its unary parent at the inner word \(Y^3\). This parent's discrepancy equals \(I_{1/2}J\) at the midpoint: the original physical midpoint read is literally \(I_{1/2}D_0\), and the release vanishes at that clock. The parent discrepancy vanishes at zero and one; the old endpoint row is \(I_1D_0\) and \(I_1J=0\) by odd symmetry. The four active points already have \(\Delta=0\). The necessary remaining total is exactly \(\lambda_m\Delta_m I_{1/2}J=0\); hence
\[
                         I_{1/2}J=0 .
\]
Consequently the old physical midpoint row is \(I_{1/2}D\) as a raw row, even though the distinct, transmitting scalar midpoint does not fold into it. For every forward source, its unary parent discrepancy has the actual values \(I_x h\) at the midpoint and both endpoints.

## A rank-one chronological contradiction

As in the [exceptional exterior leakage calculation](../erk12-twenty-truthful-five-exceptional/README.md), the actual length-four reverse value loss is \(k\Delta\). On its old discrepancy \(f\), the factor is
\[
 \kappa(f)=4\frac{f(r)-r^2(3-2r)f(1)}{r^2(1-r)^2}.
\]
The actual length-four discrepancy space plus the earlier \(q_3\) is \(Y\mathbb R[Y]_{\le3}\); this is obtained from the old pure fourth power, the nominal-zero \(Lv\) primitive, and the second independent quadratic \(L(Y^3)-Y^4/4\), exactly as in that packet. For a length-four context on a source in \(U\), the extra term from the scalar word value loss \(k\Delta\) and its unary parent source cancel pointwise at the midpoint and endpoints because \(h'(x)=I_xh\) there. They vanish at the four active sites by \(\Delta=0\). No double source can occur through total size twelve, and later ancestors receive already honest shorter words. The repaired primitive profile
\[
 \widetilde S_i(f)=-I_{y_i}f+\sum_j\Gamma_{ij}
                         \bigl(f(y_j)+\kappa(f)\Delta_j\bigr)
\]
is therefore annihilated by \(U\) on the four active sites. It also pays this necessary condition for \(q_3\), whose active profile is zero. Since \(U\) has rank three on those sites, the repaired map restricted to them has rank at most one.

Take the first two active clocks \(a,b\). There is only the midpoint sensor before the first, and at most the midpoint and clock \(a\) before the second; endpoint sensors into active sites are unavailable at width 20. The midpoint sensor is
\[
 O_m(f)=f(1/2)-\bigl(I_{1/2}q_3\bigr)\kappa(f),
\]
and the observation at \(a\) is ordinary \(E_a\), since \(\Delta_a=0\). Thus the first two repaired rows are linear combinations \(-I_a+\gamma O_m\) and \(-I_b+\gamma' O_m+\gamma''E_a\). Their dependence would force the four rows \(I_a,I_b,O_m,E_a\) to be dependent on \(Y\mathbb R[Y]_{\le3}\), even if either repaired row itself vanished. The exact checker tests all \(4\cdot4\cdot3=48\) permitted \((r,a,b)\), and every four-by-four rank is four. This contradicts the necessary rank at every real off-mesh \(d\), without solving for any of its taps.

Run **python3 -B check.py** next to the published 22-stage exact radical arithmetic. The check is exact and uses no approximation to \(d\). The conclusion combines with the on-mesh packet for all normalized \(J(d)=1\) possibilities in this stated forward/reverse class.
