# Sharp same-support order-two coefficient repair

Status: independently audited written proofs and exact arithmetic replay (PASS); not native Lean. The least joint real coefficient adjustment and exact repair within a *fixed binary format* are different problems. No ODE solves or new application count.

## 1. Exact joint relative repair over the reals

Let \(A^0,b^0\) be a reference explicit tableau. Preserve its zero support. At relative radius \(0\le\varepsilon<1\), each nonzero entry can change independently by at most \(\varepsilon\) times its magnitude, so signs are fixed. Put \(c_i^0=\sum_j a^0_{ij}\), \(L_i=\sum_j|a^0_{ij}|\), and let \(B\) be the nonzero output support. We seek the least radius restoring the two order conditions \(\sum b_i=1,\ \sum b_ic_i=1/2\). For an originally exact tableau after high-precision rounding, restoring the original is feasible with radius less than one.

Define the output polytope
\[
 {\cal B}_\varepsilon=
 \{b:\ b_i^0-\varepsilon|b_i^0|\le b_i\le b_i^0+\varepsilon|b_i^0|,
                  \ i\in B,\ \sum b_i=1\}.
\]
It is nonempty iff the target one lies between the sums of its lower and upper endpoints. The consistency-only minimum is \(|1-\sum b_i^0|/\sum|b_i^0|\) when \(b^0\ne0\).
Independently each row sum ranges over \([c_i^0-\varepsilon L_i,c_i^0+\varepsilon L_i]\), attained by \(a_{ij}=a_{ij}^0+\delta_i|a_{ij}^0|\) with \(|\delta_i|\le\varepsilon\). If \(L_i=0\), the sum is fixed at zero.

With \(s_i=\operatorname{sign} b_i^0\), the attainable second moment is exactly the interval with endpoints
\[
 m_-=\min_{b\in{\cal B}_\varepsilon}\sum_i b_i(c_i^0-\varepsilon s_iL_i),
 \qquad
 m_+=\max_{b\in{\cal B}_\varepsilon}\sum_i b_i(c_i^0+\varepsilon s_iL_i).
 \tag{1}
\]
Indeed the optimal row-sum endpoints for each fixed \(b\) have these signs, and the joint domain is compact and connected; the continuous scalar moment has an interval as its image. Thus joint feasibility is precisely \({\cal B}_\varepsilon\ne\varnothing\) and \(m_-\le1/2\le m_+\). Fixing \(A\) sets \(L_i=0\); fixing \(b\) makes its polytope a singleton.

To compute (1), put each output at its lower endpoint, then allocate the remaining mass \(1-\sum_i(b_i^0-\varepsilon|b_i^0|)\) in increasing (minimum) or decreasing (maximum) slope order, respecting capacities \(2\varepsilon|b_i^0|\). Moving available mass from a worse slope to a better one proves optimality. Only a sort and a single pass are needed. For rational reference coefficients the slope-order and fill-pattern breakpoints are rational: the slopes are affine in \(\varepsilon\), as are mass and prefix capacities. Between breakpoints, each chosen output is affine in \(\varepsilon\); hence the extrema are piecewise quadratic over \(\mathbb Q\). Nested boxes and closed feasibility imply that if the minimum is below one, it is rational or quadratic algebraic, found by root isolation on these pieces (or by exact rational bisection for certified brackets).

At any rational feasible radius there is even a rational exact repair. Choose rational endpoint optimizers \((b_-,c_-),(b_+,c_+)\). Move linearly from \(b_-\) to \(b_+\) holding \(c_-\) fixed, then from \(c_-\) to \(c_+\) holding \(b_+\) fixed. The moment is affine on each segment and covers the target between the global extrema. A rational interpolation parameter gives the rational target exactly. Realize its row sums by the explicit formula above. Consequently the infimum over rational repairs equals the real minimum: if that radius is rational the rational optimizer exists, and if it is irrational one approaches it from rational feasible radii above it. This is real/rational repairability, not a same-mantissa claim.

### Closed form for two stages

Suppose the reference is exactly consistent, with \(\lambda=2a_{21}^0b_2^0>0\), and put \(k=\min(1,|b_1^0/b_2^0|)\), zero if the first weight is zero. Consistency bounds the relative variation of \(b_2\) by \(k\varepsilon\). The product multipliers range between \((1-\varepsilon)(1-k\varepsilon)\) and \((1+\varepsilon)(1+k\varepsilon)\). Thus if the optimum is below one,
\[
 \mu=
 \begin{cases}
 |\sqrt{(1-k)^2+4k/\lambda}-(1+k)|/(2k),&k>0,\\
 |1/\lambda-1|,&k=0 .
 \end{cases}                                                     \tag{2}
\]
This includes signed weights, by the absolute ratio in \(k\).

For Ralston2, \(a_{21}=2/3,\ b=(1/4,3/4)\), rounding leaves \(b\) exact and scales \(a_{21}\) by \(\lambda=1+(-1)^q u/2,\ u=2^{-q}\). Thus \(k=1/3,\ \mu=|\sqrt{1+3/\lambda}-2|=3u/8+O(u^2)\). The stage-only and output-only optima are \(|1/\lambda-1|\) and \(3|1/\lambda-1|\), asymptotic to \(u/2\) and \(3u/2\). Joint correction is strictly cheaper, but the result need not fit the original format.

## 2. Exact binary order two without stage growth: support-level classification and sufficient rates

Fix a real ERK of order at least two and its exact nonzero support. Let \(B\) be its nonzero output support and
\[
 I=\{i\in B:\text{row }i\text{ contains a nonzero strict entry}\}.
\]
Only these clocks contribute to the second moment, and each can be adjusted by moving one existing nonzero tap. Thus \(I\ne\varnothing\).

**Density classification.** If \(I=\{i\}\), same-support dyadic exact-order-two approximations converge to the tableau iff \(b_i,c_i\) are signed integer powers of two. If \(|I|\ge2\), they always exist.

Necessity for a single row follows from \(b_i c_i=1/2\) in \(\mathbb D=\mathbb Z[1/2]\): both factors must be units, its units are signed powers of two, discrete away from zero. Conversely keep those two values exact, approximate the other outputs subject to their prescribed dyadic sum \(1-b_i\) (adjust one if present), and approximate the active row subject to its prescribed sum \(c_i\) by adjusting one tap. All other entries can be approximated independently. Close approximations preserve every nonzero sign. This covers the single-output case \(b_i=1,c_i=1/2\). Moreover all this is possible on a common sufficiently coarse grid of denominator exponent \(q-O(1)\), giving \(O(2^{-q})\) changes in the same \(q\)-bit format. If the pair is not units the distance to admissible unit pairs is bounded below by a positive constant near the fixed nonzero nominal pair.

For multiple rows, the following constructive *same-format* rates prove density and more. Throughout, a fixed bounded neighborhood of the coefficients has a constant reserve \(C\): a dyadic grid value of denominator exponent at most \(q-C\) in that neighborhood has at most \(q\) significant bits, by the bound on its integer numerator. We use no exponent clipping; all changes preserve signs for sufficiently high precision. Relative and absolute distances near the fixed nonzero support are equivalent.

If \(I=B\), choose outputs on grid \(2^{-r}\), adjusting one to make their sum exactly one; approximate strict entries on that grid. The second-moment deficit \(E=1/2-\sum b_i c_i\) is \(O(2^{-r})\) and is on grid \(2^{-2r}\). Add \(E\) to the sum of every weighted row, moving one already nonzero tap in each. Since their weights sum to one, this repairs the moment exactly, with maximal denominator exponent \(2r\). Taking \(2r\le q-C\) gives same-format approximation \(O(\sqrt u)\), \(u=2^{-q}\).

If \(I\subsetneq B\) and contains at least two indices \(i,j\), first choose \(b_i=m/2^r\) close to its nominal value with \(m\) odd. Choose \(b_j=n/2^N\), \(N=2r+C_1\), with \(n\equiv1\bmod 2|m|\). The congruence grid spacing is \(O(2^{-r})\), so both outputs approximate their targets. Use the common denominator \(2^N\) for other outputs and adjust one index of \(B\setminus I\) to make the sum one. The active integers \(B_i=2^N b_i=m2^{N-r}\), \(B_j=2^N b_j=n\) are coprime, and each is of magnitude between fixed positive multiples of \(2^N\) for large \(r\).

With these outputs, first move one existing stage tap by \(O(2^{-r})\) in real arithmetic to enforce the second moment (its output is bounded away from zero). Round the resulting stage entries to grid \(2^{-M}\), \(M=N+r+C_2\). The remaining moment deficit multiplied by \(2^{N+M}\) is an integer \(F=O(2^N)\). Solve \(B_i U+B_j V=F\), choosing \(U\) as a reduced congruence representative modulo \(|B_j|\), so \(|U|\le |B_j|\), and \(|V|=|F-B_i U|/|B_j|=O(2^N)\). Move one tap in each row by \(U2^{-M},V2^{-M}\). The exact moment is repaired, all changes are \(O(2^{-r})\), and the maximal denominator exponent is \(M=3r+O(1)\). Reserving \(M\le q-C\) gives same-format approximation \(O(u^{1/3})\). This sufficient partial-active rate is **not claimed sharp**.

For **rational** nominal outputs in the partially weighted case the bound improves to \(O(\sqrt u)\). Write two active weights in their primitive integer ratio \(p':q'\), with \(\gcd(p',q')=1\). Initial integer approximants \(P,Q\) on the common grid \(2^{-r}\) have bounded \(q'P-p'Q\): the nominal combination is zero and each rounding error is bounded in integer units. Fixed Bezout offsets change this combination to exactly one with \(O(1)\) integer changes. The resulting numerators are coprime, and both outputs still approximate within \(O(2^{-r})\). Adjust one index of \(B\setminus I\) for consistency as before. Now the same stage Diophantine correction can use \(N=r,\ M=2r+O(1)\) in place of \(N=2r\), giving \(O(\sqrt u)\) same-format repair. Thus every rational tableau with at least two weighted nonzero rows admits this rate. The example in §3 shows it is sharp in the worst case. The \(u^{1/3}\) rate above remains a sufficient statement for general real, not necessarily rational targets.

These constructions prove the density assertion with every original nonzero sign and no new stages. A dyadic repaired tableau satisfying order two has exact order two because of the previously established binary order-three obstruction.

## 3. Sharp same-format dichotomy for two weighted outputs

Suppose an exact rational tableau has precisely two nonzero output weights, both in \(I\), written \(b,1-b\) and their clocks \(c,d\). The active rows may have multiple taps; other rows are unrestricted within their support. Then:

* If either \(b\in\mathbb D\) or \(c-d\in\mathbb D\), same-format repair within \(O(u)\) is possible.
* If neither is dyadic, the minimum same-format distance to exact order two is \(\Theta(\sqrt u)\).

The rates apply relative to the independently rounded reference as well as the exact nominal tableau, since their distance is \(O(u)\).

For the lower bound write \(B,C,D\) for the repaired first weight and the two clocks; consistency fixes the other weight. Their deviations satisfy the exact expansion
\[
 \underbrace{b\Delta c+(1-b)\Delta d+(c-d)\Delta b}_{L}
                  +\Delta b(\Delta c-\Delta d)=0.                \tag{3}
\]
If \(b,c-d\) are nondyadic, neither quadratic factor can vanish (the repaired weight and clock difference are dyadic), so \(L\ne0\). In a fixed small neighborhood of each nonzero coefficient every \(q\)-bit value lies on a common grid \(h u\mathbb Z\), for a fixed power-of-two \(h>0\) chosen from the finest nearby binade spacing. Sums of stage entries lie on it too. The affine function \(L\) of \(B,C,D\) has fixed rational coefficients and constant. Clearing their denominators shows \(L\in h u/D_0\mathbb Z\) for a fixed positive integer \(D_0\) and all sufficiently large \(q\) (an integer constant belongs to the shrinking dyadic grid). Hence \(|L|\ge h u/D_0\). Its negative quadratic term has magnitude at most a fixed constant times the square of the coefficient distance, since row lengths are fixed. Thus close repairs cost \(\Omega(\sqrt u)\); far ones satisfy the bound trivially. The all-weighted construction in §2 gives the matching upper bound.

For the \(O(u)\) cases:
1. If \(b\) is dyadic, keep both outputs exact for high \(q\). Approximate stage entries on a common coarse \(q\)-bit-compatible grid. Write the fixed weights as \(P,Q\) divided by \(2^a\); \(P+Q=2^a\) and their gcd is a power of two. The remaining integer moment equation is divisible by it and has bounded right side independent of \(q\), since the grid error is \(O(u)\). Fixed Bezout coefficients give bounded grid corrections to one existing tap per row.
2. If \(D_*=c-d\) is dyadic, choose nearby dyadic \(B\) on a grid of exponent \(q-O(1)\), reserving its fixed denominator bits and coefficient magnitude bits. Set \(D=1/2-BD_*,\ C=D+D_*\). These are exact dyadic clocks within \(O(u)\); their fixed denominator overhead fits a common \(q\)-bit-compatible grid for the row entries. Approximate all but one tap on that grid and adjust the last to the required clock. This enforces the moment and consistency with \(O(u)\) changes.

This proves the dichotomy without a probabilistic or generic-density assertion.

### Positive bounded-clock witness

Take three stages with only strict entries \(a_{21}=1/5,\ a_{31}=13/20\) and \(b=(0,1/3,2/3)^T\). It is exact order two (the longer strict chain is absent), all active values positive, clocks in \([0,1]\). The weight \(1/3\) and clock difference \(-9/20\) are nondyadic. Thus no bounded number of ulps suffices for exact same-format repair.

In this example the repaired \(B,C,D\) belong to grid \(u/4\) in their original binades and
\[
                          60L=20C+40D-27B-21 .
\]
It is nonzero in \(u/4\mathbb Z\); hence \(|L|\ge u/240\). If the maximum absolute coefficient change is \(\delta\), the quadratic term in (3) is at most \(2\delta^2\), so \(\delta\ge\sqrt{u/480}\) near the nominal point. Outside a fixed neighborhood the distance dominates this asymptotic. For the upper, choose \(B,C,D\) near their nominal values on grid \(2^{-N}\), \(N=\lfloor q/2\rfloor\), set the other weight to \(1-B\), and add the common moment deficit to both clocks. All values remain in \((0,1)\) for high \(q\) with denominators dividing \(2^{2N}\); thus all fit \(q\) bits, with \(O(\sqrt u)\) error.

The same nominal method can be recovered over the reals by \(O(u)\) changes (at worst undo rounding), yet exact same-binary-format repair requires \(\Theta(\sqrt u)\). This is a sharp separation between ordinary backward error and format-constrained exact repair, even at order two.


### Exact finite-format minima of the positive witness

The example also admits a small exact integer enumeration of its *nominal absolute* minimum. Put \(N=2^q\). An initial upper bound below \(1/25\) (from the constructed repair) ensures that every better candidate stays in the original binades. Consistency then requires \(B=k/N\) because the complementary weight has grid \(1/N\). The clock grids are \(C=l/(4N),\ D=m/N\), and the moment equation becomes
\[
                       k l+4(N-k)m=2N^2.
\]
For each integer \(k\) in the initial radius window, solve this linear Diophantine equation in \(l,m\). Its solutions are one affine integer progression. The maximum of the two absolute clock deviations along that progression is convex piecewise affine, so the closest integer to each zero or equal-magnitude breakpoint suffices to find its minimum. Include the fixed weight deviation in the maximum. This exhausts every candidate that could beat the initial radius, without floating arithmetic. At the tested precisions \(q=12,14,16,18,20,24,28\), the exact minimum absolute distances multiplied by \(2^{q/2}\) are \(1/3,1/3,1/3,533/2560,1/3,1/3,1/3\), respectively. These finite values are not asserted as a universal leading constant; the square-root exponent is proved above.

## 4. Existing rational archive: how much joint real correction do the first two orders need?

As a small independent diagnostic, use the same 40 rational tableaux (declared orders 4–8) as the preceding rounded-A output-repair packet, at \(q=11,24,53,113\), with exact binary coefficient conversion and original zero supports fixed. Compute only the least joint **real** relative radius restoring the first two orders, not full nominal order. The exact greedy test (1) gives brackets of width \(u/2^{20}\) by integer bisection; the upper endpoint has a constructed exact rational witness. Compare against the separate output-only minimum and the definite upper bound of undoing all coefficient rounding.

The upper-middle joint radius (21st of 40), in units of \(u\), is approximately 0.254, 0.226, 0.244, 0.250 at the four respective precisions. The following counts use strict inequalities certified by the disjoint exact brackets:

| Precision | Joint minimum less than half undo-rounding bound | Joint minimum strictly below output-only | Stage-only cannot repair consistency |
|---|---:|---:|---:|
| 11 | 31/40 | 38/40 | 34/40 |
| 24 | 31/40 | 38/40 | 34/40 |
| 53 | 32/40 | 38/40 | 34/40 |
| 113 | 33/40 | 38/40 | 37/40 |

All output-only order-two problems are feasible below relative radius one on this panel. At each precision the only already exact first-two-order rounded tableau is the 3/8 rule. These are low-grade algebraic backward-error comparisons, not claims of improved overall numerical accuracy or of a same-format realization of the real minimum.

## Exact replay and dependency

Materialize this addendum as `same-support-order2/` under the rounded-A output-repair packet. Run `python -B verify.py`; the wrapper pins the parent verifier and reuses its exact arithmetic, without running its previous tests. The archive SHA-256 is also pinned. `expected.json` contains the per-method grid brackets in integer units of (u/2^{20}), with radius zero exact and positive integer (k) denoting the certified interval (((k-1)u/2^{20},ku/2^{20}]). It keeps the full low-grade census and exact constructed witnesses. Replay checks 216 greedy-vs-vertex comparisons, 72 rational joint witnesses, 63 Ralston quadratic isolations, 12 all-weighted/12 real partial/12 improved rational partial/6 singleton/12 fast two-weight constructions, 117 square-root-format witnesses, seven exact Diophantine minima and all 160 archive table/precision comparisons. These finite checks supplement the mathematical proofs. No ODE solve or new application count.
