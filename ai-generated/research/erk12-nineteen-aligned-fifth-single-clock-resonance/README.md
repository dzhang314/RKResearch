# A single-clock second adjoint forces an independent fifth-grade feature at a doubled clock

**Theorem.** Let a strict real tableau of ordinary order twelve be aligned (\(bA=bY,\ Y=I-C\)) and have \((\dim L_2,\dim L_3,\dim L_4)=(1,2,3)\). Suppose \(h=2bYA-bY^2\) is nonzero and supported on one numerical reflected clock \(\alpha\). Let \(g=hA\); its scale will not matter. For a row space \(V\), write \(V|_\xi\) for its row evaluations on **all physical indices** of reflected clock \(\xi\). At least one of the following occurs:

* On a nonzero clock \(\xi\ne\alpha\), \(g|_\xi\ne0\) and \(\dim L_5|_\xi\ge2\). A genuinely new fifth-grade row vanishes at an earlier nonzero-\(g\) peer but not at a later repeated peer in reverse chronological order. A nonzero ordinary score at \(\xi/2\) precedes the first score at \(\xi\) in that order.
* On \(\xi=\alpha\), \(\dim L_5|_\alpha\ge3\). A genuinely new fifth-grade row is zero on two previously observed independent local \((h,g)\)-features and nonzero on a subsequent repeat. The first off-clock nonzero score in reverse order is at \(\alpha/2\).

The scalar equalities are of **reflected clock values**, not forward \(c\)-values. No fifth-rank-four assumption or polynomial degree cap on its extra feature is imposed. In particular, the global numerical rank need not be minimal, and the extra fifth feature need not be supported at one clock. The result concerns actual original sites, with no passing to a sorted set of nodes.

**Application.** In the [remaining aligned nineteen-stage full-spread \((5,7)\) chart](../erk12-nineteen-aligned-five-seven-full-spread-late-surplus/README.md), put \(W=L_5\) and suppose \(\dim(W+WY)=6\). Then \(q=4\) is impossible when \(h\) is supported on one clock: the only \(q=4\) alternative now has at least six active \(h\)-labels and a genuine nonunit localized obstruction. At \(q=3\), always with one-clock \(h\), a second local invariant direction is forced at the actual exceptional clock identified below. Other heads, the two-escape chart, and the unrestricted nineteen-stage problem are not excluded.

## What the one extra grade must accomplish

In reverse *physical* order take \(N\) to be the strict lower transpose of the reversed \(A\), and \(v\) the reversed \(b^\top\). Then \(Nv=Yv\). At the first site with \(Y_i v_i\ne0\) the second primitive defect is \(-Y_i^2v_i/2\ne0\). Thus \(\alpha\ne0\), and this site is at \(\alpha\). Divide \(N,Y\) by \(\alpha\) throughout the following calculation; the single clock is now 1. Write
\[
 d\coloneqq NYv-Y^2v/2,\qquad g\coloneqq Nd .
\]
These are nonzero scalar multiples of the reversals of \(h,hA\). The noninvariance of \(L_3,L_4\) follows from their actual ranks: the [two-detector outgoing argument](../erk12-nineteen-aligned-minimum-small-labels/README.md#1-two-labels-three-labels-and-the-intervening-invariance-obstructions) rules out invariant \(L_3\) with \(\dim L_4-\dim L_3=1\); the [lagged inequality at \(n=4\)](../erk12-eighteen-invariant-backward-lagged-exit/README.md#1-lagged-invariant-rank-inequality) rules out invariant \(L_4\) with \(\dim L_4-\dim L_3=1\), regardless of \(\dim L_5\). In the three cases below \(g\) and \(d\) are independent by two actual reads, so \(L_3=\langle d,g\rangle,\ L_4=\langle d,g,Yg\rangle\).

The referenced [first](../../lower-bounds/proof-dependencies/pass2345_q7analytic.md#independent-q6-observation-localized-backward-l2-first-ordering-subcase-only), [second](../../lower-bounds/proof-dependencies/pass0045_q6_odd.md#rigorous-continuation-and-exceptional-repeats) and [third](../../lower-bounds/proof-dependencies/pass0045_q6_odd.md#completion-second-off-node-precedes-completion-of-a-or-a-never-completes) reverse calculations contain a useful sharper fact. Through grade **four** they already force a quadrature supported on at most four clocks, *unless an induction fails at one particular type of repeated row*. The previous minimal-\(L_5\) proof repaired that induction by representing a fifth-grade vector as \(c d+g P_2(Y)\). Instead retain it as an arbitrary genuine grade-five vector and record the **extra original local feature** a failure needs. We do not assume that old representation in this proof.

Call a nonzero scored clock distinct from 1 and 0 an off-clock. Call the first row \(r\) at 1 with \(v_r+2d_r\ne0\) the new local feature, when it exists. Before that row \(d=-v/2\) at 1. Quadrature exactness guarantees at least two distinct scored off-clocks; otherwise the square of the hull of \(0,1\) and the sole off-clock has zero quadrature and positive integral. This argument is applied on original clock coordinates before normalization, or equivalently rescales the hull polynomial. In each row below the two earlier independent evaluations for \(L_3\) are the first nonzero \(d\) (where \(g=0\)) and the first nonzero \(g\) specified in the appropriate case.

| Reverse chronology | Only repeated row at which induction can fail | Genuine fifth-grade row \(R\) |
|---|---|---|
| I. \(r\) before first off-clock \(y\) | \(x=y=2\) | \(N(Y-I)g\) |
| II. first \(y\), then \(r\), then second off-clock | \(x=1,\ y=1/2\) | \(N(Y-yI)g\) |
| III. distinct \(y,z\) before \(r\), including no \(r\) | \(x=z,\ z=2y\) | \(N(Y-yI)g\) |

For clarity, the replay verifies the actual linear equation systems, not just the three scalar ratios. With \(x\) the current clock, eliminate the incoming sum of the clock-1 scores in I/II or the incoming \(y\)-sum in III. Each system has three equations for two unknowns (the current \(g\) and one remaining incoming sum). Its augmented determinant prevents any new nonzero score outside the measured clocks, and two coefficient minors give uniqueness of the known continuing solution unless they vanish together. These minors, up to individually nonzero multipliers, are
\[
\begin{array}{c|l|l}
 &M_1&M_2\\\hline
 {\rm I}&3xy-3x-4y^2+5y&3x-2y^2+y\\
 {\rm II}&3xy-3x-5y+4&3xy+y-2\\
 {\rm III}&3xy-3xz-5yz+4z^2&3xy+yz-2z^2 .
\end{array}
\]
The normalized exceptional factors from eliminating \(x\) are \(y(y-2)(2y-3)\) in I and \((2y-1)(3y-2)\) in II, or the latter at \(y/z\) in III. In I \(y\ne0,1,3/2\); the forbidden \(3/2\) gives \(g_y=0\) but a nonzero \(Ng_y\). In II \(y\ne0,1,2/3\); at \(2/3\) the new-feature row would have \(g_r=0\) but \(Ng_r\ne0\). In III \(y,z\ne0,1,\ y\ne z,\ 3y\ne2z\); at the forbidden last equality \(g_z=0\) but \(Ng_z\ne0\). These are the original grade-four parameter guards, not roots removed from a merely numerical fit. The three reference arguments give the continuing solution at all nonspecial rows, including \(v=0\) at an arbitrary numerical clock.

## Why failure gives a new local row

If \(R\) vanished at every exceptional repeat, the following explicit repairs would propagate the grade-four induction throughout the original tableau. Only the listed three or four numerical ordinary score labels would remain; the square of their hull has degree at most eight and positive integral, contradicting exactness. Thus some exceptional repeat must have \(R_i\ne0\), and we may use the first break of that induction.

* **I.** Before \(r\) all \(g=0\); \(g_r=-(d_r+v_r/2)/2\ne0\). At the first \(y\),
  \(g_y=y^2(2y-3)v_y/4\ne0\), and \(R_y=0\) because the prior nonzero \(g\)'s are at 1. In the exceptional \(x=y=2\) induction one has \(g=v\) on the \(y\)-rows and \(R_x\) equals the incoming weighted sum from those rows. If zero, that sum is zero and the second grade-four equation restores \(g_x=v_x\). Thus a break has \(R_x\ne0\), whereas the earlier nonzero \(g_y\) had \(R_y=0\). This gives two independent \(L_5\)-reads on \(y\), and the first clock-1 score preceded the \(y\)-score.
* **II.** At first off \(y\), \(g_y=-y^2v_y/4\ne0\). At the subsequent \(r\), \(g_r=\zeta(v_r+2d_r)\), \(\zeta=(2-3y)/(4y)\); for \(y=1/2\), this is nonzero. At the first nonzero \(d\) the values are \(g=R=0\). At \(r\), \(R_r=0\) as every earlier nonzero \(g\) is on \(y\). These two clock-1 pairs \((d,g)\) are independent. On a later exceptional 1, with \(S_1\) the incoming weighted sum of previous clock-1 scores, \(R_x=(1-y)\zeta(S_1+2g_x)\). If this is zero, \(S_1=-2g_x\), and the first two moment equations restore \(g_x=\zeta(v_x+2d_x)\). A break therefore gives \(R_x\ne0\) at 1, independent of both earlier features. The prior off-clock score was at \(1/2\).
* **III.** At first \(z\), \(g_z=\gamma_zv_z\), \(\gamma_z=z^2(2z-3y)/(4y)\ne0\); \(R_z=0\) because all earlier nonzero \(g\) is on \(y\). On an exceptional later \(x=z=2y\), \(R_x=(z-y)\gamma_z S_z\) for the incoming sum \(S_z\) of earlier \(z\)-scores. If zero, \(S_z=0\), and the two primitive equations restore \(g_x=\gamma_zv_x\). A break gives a second independent \(L_5\)-read at \(z\) as in I. The earlier nonzero \(y\)-score proves the halved-clock condition.

This proves the theorem upon restoring the original nonzero scale \(\alpha\). It makes no assumption on the signs or ordering of the numerical reflected clocks; “earlier” always refers to the reversed physical order.

## Actual single-escape consequences

When the genuine \(W+WY\) has dimension six, its [actual flag](../erk12-nineteen-aligned-five-seven-full-spread-late-surplus/README.md#excluding-the-two-single-escape-lengths) is \(W=K+s\mathcal P_{q-1}(Y)\). At a numerical label its restriction has dimension at most \(1+\dim K^\xi\). If \(q=4\) and \(h\) is on one clock, that flag gives \(K=\mathbb Rh\). Thus off \(\alpha\) its rank is at most one, ruling out I and III; on \(\alpha\) the rank is at most two, ruling out II. This excludes the entire single-clock \(q=4\) case even if the quotient multiplier representing \(g\) vanishes somewhere. No division by that multiplier is used.

For \(q=3\), \(h\) is known to be on one clock and \(\dim K=2\). If I or III occurs, \(\dim K^\xi\ge1\) at the doubled \(\xi\ne\alpha\), so \(K=\mathbb Rh\oplus K^\xi\) and \(\dim W|_\xi=2\). In II it must instead have both invariant directions at \(\alpha\), and \(\dim W|_\alpha=3\). Thus the mandatory extra direction is identified, not a freely chosen second invariant fibre.

For \(q=1\) with single-clock \(h\), \(L_3\subset K\) and \(L_4=\langle h,g,gY\rangle\) is noninvariant. Hence \(h,g,gY,gY^2\) are independent and span the invariant four-dimensional \(K\); in particular \(g\) has exactly three active numerical labels. Indeed all its localizations belong to \(K\), independent of one another and of \(h\): at the first nonzero \(h\), \(g=0\) and \(h\ne0\). The new \(R\) above is not in \(K\) because \(K|_\xi\subset\langle h,g\rangle|_\xi\). This is a restriction only, not the full \(q=1\) exclusion.

Written mathematical/characteristic-zero symbolic proof. No unrestricted stage endpoint or new native Lean certificate is asserted.

    sha256sum -c SHA256SUMS
    sha256sum -c JOIN_INPUTS.sha256
    set -o pipefail
    python -B check.py | diff -u check.expected.txt -
