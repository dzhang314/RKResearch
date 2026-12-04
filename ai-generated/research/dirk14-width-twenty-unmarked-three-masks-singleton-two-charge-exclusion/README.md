# The two charged leading clocks and singleton terminal are impossible

**Exclusion.** There is no actual real ordinary order-14 lower-triangular tableau of width 20 with \((e_6,e_7,e_{11})=(13,14,20)\), three cleared non-\(C(2)\) masks at \(f_4=4\), nonzero moving ordinary coupling, and a singleton exterior terminal, in either of the two following cases:

1. The original reverse invariant rank is two.
2. The original reverse invariant rank is three and there is exactly one irregular pole (an actual exterior pole fibre with at least three distinct head values).

All actual clock placements and ordinary weight signs, zero ordinary weights, zero diagonal entries, and simple or multiple poles in these cases are allowed. This is a contradiction in the original tableau with no stage deletion, and does not require localized or nonlocalized \(D_3\). It does not include a repeated terminal or invariant rank three with no irregular pole.

## 1. Two actual leading directions and calibration at the third proper event

From the [uniform exact fifth-defect chronology](../dirk14-width-twenty-unmarked-three-masks-d5-third-clock-gate/README.md), the two-dimensional square-local space \(K\) has just two charged directions, \(\kappa_0,\kappa_1\), at the first two distinct weighted proper reflected clocks \(u,v\). At rank two these are the two literal equal-head pair differences. At rank three the [complete irregular geometry](../dirk14-width-twenty-unmarked-three-masks-rank-three-irregular-clock/README.md) gives all possibilities: an uncharged irregular pole with three distinct heads, a charged irregular pole with three distinct heads and one literal pair, or a charged irregular pole with four distinct heads. In the first two cases both directions in \(K\) are literal pairs. In the last case the irregular direction is the actual four-coordinate null of \(1,w,w^2\), with every coefficient nonzero; the other direction is literal. Thus in each case the fifth-defect chronology applies to the actual first two weighted pivots and their physical rows.

Let \(x\) and \(y\) denote the next two distinct weighted proper reflected clocks, which exist: a polynomial \(P\ne0\) of degree at most three vanishing at every such clock would give zero ordinary reflected moment of \(Y P(Y)^2\), against the exact strictly positive integral. The four clocks are all nonzero and pairwise distinct. In particular chronology never means sorting the numerical clock values. Let \(b_x,w_x\) denote the actual weight and head at the first weighted row of the third clock \(x\). The pinned chronology proves \(w_x\ne0\).

In original row notation let
\[
  \kappa_j A=B_{j0}\kappa_0+B_{j1}\kappa_1+\lambda_j\beta,\qquad
  \beta_i=y_i b_iw_i,\qquad a_j={b_{q_j}\over(\kappa_j)_{q_j}}\lambda_j,
\]
where \(q_j\) is the actual earliest reflected weighted row at its leading clock. For a literal pair the orientation is later-minus-earlier in original physical order. The original residuals satisfy \(D_2=0,\ D_3,D_4\in K\), and \(D_5=D_5^K+\gamma\beta\) with \(D_5^K\in K\). Until a return of a leading group changes a needed tap, its true weighted tap to a different clock is its corresponding row of \(\kappa_j A\) times \(b_{q_j}/(\kappa_j)_{q_j}\). Precisely, count as a return a noncanceling literal mate (even if that mate has zero weight), any weighted alternate-head singleton at the group, or any additional physical row of a charged four-head group. A canceling literal pair can always be read through its true row difference, wherever its mate occurs. Unweighted alternate singletons do not contribute. In the other cases all coordinates of the source direction except \(q_j\) are still physically too early to tap the target column. This identity uses actual lower triangularity, not removal of any row.

The earlier chronology excludes returns in this sense before the third actual pivot. Its two true earlier proper taps are therefore \(a_0 x b_xw_x,a_1 x b_xw_x\). Apply the degree-three probes \(X(X-v)(X-x)\) and \(X(X-u)(X-x)\), respectively. For the exact degree-four probe \(X(X-u)(X-v)(X-x)\) all input taps vanish, and its primitive at \(x\) is \(-x^3[3x^2-5(u+v)x+10uv]/60\). Writing \(D=3x^2-5(u+v)x+10uv\) gives the three calibrations
\begin{align}
 12 a_0 u(u-v)(u-x)w_x &=x^2(2v-x),\\
 12 a_1 v(v-u)(v-x)w_x &=x^2(2u-x),\\
 60\gamma w_x &=x^2D. \tag{1}
\end{align}
These identities pay the moving coefficients and fifth residual jointly. No division by \(a_j\), \(2u-x\), \(2v-x\), or \(\gamma\) is made.

## 2. No return between the third and fourth proper pivots

Suppose there is a first return of either leading group before the fourth distinct weighted proper pivot. It is after the third by the pinned chronology. Write \(r\in\{u,v\}\) for the returning clock, \(z\) for the other leading clock, \(i\) for the returning row, and \(q\) for its own genuine first weighted pivot at \(r\). Subtract from the actual reflected moment row at \(i\) the row at \(q\) times the ratio \(\ell=\kappa_r(i)/\kappa_r(q)\) of its own local direction. Write \(d=b_i-\ell b_q,\ h=b_iw_i-\ell b_qw_q\). The only local parts of \(D_3,D_4,D_5\) at \(r\) are proportional to \(\kappa_r\), so the subtraction cancels them. The opposite group at \(z\) has not returned. Its tap in the subtracted row is therefore exactly \(a_z r h\), since the local cross term from \(\kappa_z A\) also cancels. The remaining proper labels weighted in this subtracted row are contained in \(x,r\) in addition to \(z\); this includes same-clock taps and the true diagonal.

Use \(P(X)=X(X-x)(X-r)\) to isolate the \(z\) tap, and use \(XP-zP\) to cancel even that tap. The degree-three read is exact in the subtracted row; the degree-four extra residual is \(\gamma r h\). The resulting homogeneous identities are
\[
 12 a_z z(z-x)(z-r)h=d r^2(2x-r),\qquad
 120\gamma h=d r^2 E,\qquad
 E=6r^2-10(z+x)r+20zx .
\]
Multiplying through by the nonzero actual \(w_x\) and using (1) gives
\[
 x^2(2r-x)h=d r^2w_x(2x-r),\qquad
 2x^2D h=d r^2w_x E .
\]
Eliminating \(h\) uses the exact identity
\begin{equation}
 2D(2x-r)-(2r-x)E=12(x-r)^3. \tag{2}
\end{equation}
Since \(r\ne x\), \(r\ne0\), and \(w_x\ne0\), it follows that \(d=0\). The two homogeneous equations then give \(h=0\): if \(2r-x=0\) the actual expression \(D\) equals \(2r^2\ne0\). This proves both conclusions even in vanishing-coefficient or zero-weight cases.

For a noncanceling literal mate, \(d=0\) instead says that its pair cancels. For a weighted alternate singleton, \(d=0\) would make it unweighted. For a four-head return, its local coefficient is nonzero, so \(d=0\) gives nonzero weight and \(h=0\) makes its head equal to that of its own first pivot, contradicting distinctness. This exhausts the literal and irregular return modes. No leading-group return can therefore occur before the fourth actual pivot.

## 3. Contradiction on the original fourth proper pivot

At the first weighted fourth pivot \(i\) of reflected clock \(y\), the just-proved nonreturn gives true taps \(a_0 y b_iw_i\) and \(a_1 y b_iw_i\) from \(u\) and \(v\). The only other possible proper input clocks are \(x\) and \(y\). The original \(D_2,D_3,D_4\) vanish at this row, and \(D_5=\gamma y b_iw_i\) there. For the two probes \(X(X-v)(X-x)(X-y)\) and \(X(X-u)(X-x)(X-y)\), all weighted taps except the corresponding \(u\) or \(v\) tap vanish. In the exact primitive equations insert (1), allowing \(w_i\) to be zero. With
\[
\begin{aligned}
 f_v &= 5(2v-x)(u-y)-D, & P_v &= 3y^2-5(v+x)y+10vx,\\
 f_u &= 5(2u-x)(v-y)-D, & P_u &= 3y^2-5(u+x)y+10ux ,
\end{aligned}
\]
these two original equations become
\[
                    x^2 f_v w_i=-y^2 P_v w_x,\qquad
                    x^2 f_u w_i=-y^2 P_u w_x .
\]
Here the only divisions used were by the nonzero physical \(b_i,y\) and integer constants. They imply \(f_v P_u-f_u P_v=0\), because \(y^2w_x\ne0\). But direct polynomial expansion gives
\begin{equation}
                   f_v P_u-f_u P_v=-30(u-v)(x-y)^3\ne0. \tag{3}
\end{equation}
Thus the original fourth pivot cannot exist. Its existence was forced by the actual scalar moments, completing both asserted cell exclusions.

## Replay

The two modes verify the homogeneous return factor (2), the independent fourth-pivot elimination factor (3), the primitive integrals, and the degenerate moving-parameter branch. The actual rank and chronological prerequisites are separately indexed. No whole-width claim, Lean implementation, or physical stage fold is used.
