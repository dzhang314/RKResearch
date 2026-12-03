# Complete protected real width-nineteen two-head full-spread exclusion

**Theorem (written, with exact scalar checks).** There is no real strict nineteen-stage ordinary rooted order-twelve explicit Runge–Kutta tableau with original flags
\[
 \begin{gathered}
 c=A\mathbf1,\quad C=\operatorname{diag}(c),\quad Y=I-C,\qquad
 bA=bY,\quad (bA)_{18}\ne0,\\
 (f_5,f_6)=(5,7),\quad F_6=F_5+CF_5,\quad
 (\dim L_4,\dim L_5)=(4,5),\qquad r=\dim(F_6/U)=2 .
 \end{gathered}
\]
Here grade is rooted size minus one, \(F_g\) is the original pure space (zero scalar model) of grade at most \(g\), \(f_g=\dim F_g\), and \(L_g\) is the original paid adjoint space. Let \(U\) and \(K\) be the maximal \(C\)-invariant parts of \(F_6\) and \(W=L_5=\operatorname{Ann}(E_6)\), respectively, and set \(q=\dim(W/K)\). There is no additional condition on original weight signs or zeros, fixed repeated clocks, or \(q\). This is a chart exclusion. It does not change the unrestricted real interval **19–20** or give an end-to-end native Lean proof.

## 1. All original adjoint lengths are covered

At the displayed \(\dim L_4=4\), the [actual reverse rank ledger](../erk12-nineteen-aligned-five-seven-terminal-alias-ranks/README.md#2-actual-reverse-rank-consequences-at-grade-seven) rules out invariant \(W\) by the lagged outgoing gain. Thus \(1\le q\le5\).

| Original adjoint length | Exact exclusion |
|---|---|
| \(q=1\) | [Single-adjoint constant tail](../erk12-nineteen-single-adjoint-constant-tail/README.md), without requiring original neutrality. |
| \(q=2\) | [Neutral affine tail](../erk12-nineteen-neutral-two-adjoint-affine-tail/README.md) for \(BF_6\subset K\) and the [original nonneutral Cauchy exclusion](../erk12-nineteen-nonneutral-two-adjoint-cauchy-close/README.md) otherwise, with \(B=\operatorname{diag}(b)\). |
| \(q=3\) | [Complete protected two/three dispatch](../erk12-nineteen-protected-two-three-complete/README.md), including genuinely nonzero origin, fixed active poles, zero marker and the narrower origin-marker rank branches. |
| \(q=4\) | The complete original marker dispatch in §2 below. |
| \(q=5\) | [Complete protected two/five dispatch](../erk12-nineteen-protected-two-five-complete/README.md), including the corrected raw fourth-clock zero cases and literal shared-root timing. |

## 2. Every protected two/four marker, including mixed retained weights

The same actual terminal ledger supplies the genuine marker
\[
 F(c)=e_{19}+u_0+wQ(c),\qquad
 F(X)=X(132X^5-330X^4+300X^3-120X^2+20X-1),\quad
 u_0\in U,\quad \deg Q\le1 .
\]
This is the original equation; it is not an ansatz for a reduced tableau. The [two-layer/three-layer lower-core theorem](../erk12-nineteen-full-spread-r2-lower-core/README.md) then exhausts \(r=2\). The optional six-effective-label premise when two-layer low formulas need it is supplied in the appropriate leaf: \(N=6\) under [original neutrality](../erk12-nineteen-full-spread-neutral-head-census/README.md); the [original Cauchy counts](../erk12-nineteen-nonneutral-cauchy-fixed-roots/README.md) supply \(N\ge6\) in the nonneutral marker cases, since \(\dim K^\perp=18\), \(\dim U=5\), and the independent-constant count is at most seven. The zero marker separately gives exactly six from the seven actual fixed pools. The [one-dimensional strict rank-one fold](../erk12-nineteen-four-adjoint-earliest-fibre-fold/README.md) in these leaves gives a strict comparison and only the stated grade transfers, not a new full ordinary order.

| Actual lower core and marker | Exclusion |
|---|---|
| Three layers, \(Q\ne0\) | [All original nonzero markers](../erk12-nineteen-protected-two-four-three-layer-nonzero/README.md). |
| Three layers, \(Q=0\) | [Corrected fixed-failure and three signed moments](../erk12-nineteen-protected-two-four-zero-marker-three-layer/README.md); only three positive clean heads are required when the fold mixes groups. |
| Two layers, \(Q\ne0\) constant, or affine without an occupied effective root | [Inactive/nonoccupied reduction](../erk12-nineteen-protected-two-four-two-layer-inactive/README.md), including an inactive fixed origin or interior root. |
| Two layers, \(Q\ne0\) affine with an occupied effective root \(\xi\) and \(F(\xi)\ne0\) | [Active nonfixed exit](../erk12-nineteen-protected-two-four-active-nonfixed/README.md), including numerical unit when admitted. |
| Two layers, \(Q\ne0\) affine with an occupied effective root \(\xi\) and \(F(\xi)=0\) | [Active fixed exit](../erk12-nineteen-protected-two-four-active-shared/README.md), including the shared origin and all supported patterns of \(K\). |
| Two layers, \(Q=0\); the actual folded ordinary row is zero at every retained dirty coordinate | [Complete unpolluted dispatch](../erk12-nineteen-protected-two-four-zero-marker-two-layer-unpolluted/README.md), including both silent and active \(AU\). The [active five-positive branch](../erk12-nineteen-protected-two-four-zero-marker-two-layer-five-clean-active/README.md) uses the exact 60-orientation extra-clock determinant when needed. |
| Two layers, \(Q=0\); a retained dirty coordinate has nonzero ordinary weight | [Original full-order normalization and silent exit](../erk12-nineteen-protected-two-four-zero-marker-two-layer-mixed-silent/README.md), followed in the active case by [the exact two-contrast support transfer](../erk12-nineteen-protected-two-four-zero-marker-two-layer-mixed-active/README.md). Both physical orders in the shared block are retained. |

A root is called effective here precisely when the actual local \(w^\xi\notin U^\xi\), not merely when a chosen stage at \(\xi\) has nonzero \(w\). An empty fibre has zero reads, so the first two-layer nonzero row of the table accounts for it as well. In the zero marker, the ordinary split is made on the actual \(\bar b=b\iota\) from the advertised fold; zero grouped dirty mass is not substituted for individual zeros. The mixed active proof compares supports of two polynomial row families at every actual prefix without advancing fictitious rows or assuming their coefficients are ordinary scores.

This is a dependency join. Each cited leaf gives the needed exact arithmetic and its own chronology and grade budget, and the join adds no compiler, scalar elimination, or general stage-count claim. Other primal lengths, failure of full sixth spread, different original adjoint ranks or nonalignment are outside this theorem.
