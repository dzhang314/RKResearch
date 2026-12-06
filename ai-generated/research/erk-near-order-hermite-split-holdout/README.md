# Compare integer Hermite splits and the zero-output singleton variant on fixed application references

The [weighted-mean split theorem](../erk-near-order-hermite-weighted-mean-splits) produces a family of lifted order-\(p\) derivative methods with \(q\) origin jet coordinates, one rational weighted-mean sample, and \(s=p-q-1\) final jet coordinates, for \(q\ge s\ge0\). It gives a principled choice of the integer split: the balanced split minimizes the exact conventional principal \(L^1\) ratio within this family, and the exact finite comparison at orders 2–20 also minimizes \(L^2\). The signed local coefficient has a simple inverse-variational factorization. The [half-singleton result](../erk-near-order-hermite-half-singleton) supplies another even-order rational profile with a zero-output singleton and a particularly small flexible principal error.

Here all these choices are tested without parameter fitting on the previously frozen 37-model application panel. This is a comparison of derivative-access maps, not ordinary explicit-stage RK methods or a claim about equal wall-time cost.

## 1. Reuse the same reference trajectories

Read the 37 application mechanisms, 74 initial states and high-precision reference increments directly from the [principal holdout](../erk-near-order-hermite-principal-holdout). Do not repeat or republish them. The three autonomous affine controls are retained, but excluded from preference scores. The other 34 formulations provide 68 paired starts.

At orders 6, 8, 12 and 16, test every split \(q=\lfloor p/2\rfloor,\ldots,p-1\) and the half-singleton variant. Compare them to the old and centered Hermite profiles and ordinary time-Taylor using the exact same states and steps from the preceding packet. Use \(h=H/2\) at precisions 53, 113 and 576, and \(h=H/512\) at precision 576. Here \(H\) is the frozen step scale of each model. The high-precision runs approximate the intended derivative maps, not exact arithmetic or a hardware format.

The actual mechanism is the same analytic DAG evaluation, including logarithm and the existing smooth-domain guards. There are 7,400 new local increments. All complete without a guard and are resolved above the inherited numerical reference diagnostics. The 48 high-precision affine-control groups tie exactly in the reported error magnitudes over **all** methods in this comparison, as their common scalar stability polynomial predicts.

No new ODE mechanism is counted. This is a re-test of theoretically selected methods on the frozen panel, not another independent sample or a parameter-optimized fit to its numerical outcomes.

## 2. Signed predictions from a single Jacobian jet

For each state and order, compute the exact solution Taylor coefficients, evaluate the Jacobian jet along the exact solution, and compute the inverse variational jet once. For every possible integer split, its leading local error is simply

\[
 \mathbf Z_{p+1}
 =-\frac{s+1}{p+1}\frac{(-1)^{s+1}}{\binom p s}
       \Psi_{s+1}\mathbf y_{q+1},
\]

where the subscripts denote ordinary Taylor coefficients. The same matrix jet supplies all splits. For the separate half-singleton variant, use the five-terminal directional recurrence. Compare the signed prediction \(h^{p+1}\mathbf Z_{p+1}\) with the actual high-precision error vector, using the diagnostic conventions of the earlier holdout. All predictions also resolve under the 448/576-bit comparison.

Among the new methods' 1,700 noncontrol calculations at each precision/step cell, the median relative signed-vector discrepancy at 576 bits is .03558 for \(H/2\), and .000129 for \(H/512\) (maximum .01691 at the fine grid). At the coarse grid these are leading-term approximations, and higher-order cancellations are important.

Combine the new and previously measured methods, excluding affine controls and exact displayed error ties. There are 10,876 strict method-pair comparisons at each high-precision step. Their ranking predictors give:

| Predictor | Correct at \(H/2\) | Correct at \(H/512\) |
|---|---:|---:|
| Signed principal prediction | 10639 | 10875 |
| Conventional \(L^2\) | 9670 | 9814 |
| Conventional \(L^1\) | 9602 | 9754 |
| Factorial-relative \(L^2\) | 9032 | 9178 |
| Factorial-relative \(L^1\) | 9230 | 9376 |

The nearest-step signed coefficient is therefore a highly accurate asymptotic predictor on this finite matched panel. The absolute norms still contain useful information but discard genuine cancellations. Since the signed prediction uses the ODE, it is not a method-only scalar measure. At 53 bits only 5,813 of 10,471 strict comparisons are predicted correctly by the signed term (four prediction ties); the leading truncation error is often much smaller than arithmetic effects.

## 3. Does the balanced integer split win?

The exact norm-minimizing balanced split attains the lowest observed error among the integer-split methods in the following numbers of the 68 paired starts for each order. Ties count for all methods involved.

| Precision / step | \(p=6\) | \(p=8\) | \(p=12\) | \(p=16\) |
|---|---:|---:|---:|---:|
| 576 / \(H/512\) | 50 | 45 | 50 | 51 |
| 576 / \(H/2\) | 50 | 46 | 46 | 14 |
| 113 / \(H/2\) | 50 | 46 | 46 | 3 |
| 53 / \(H/2\) | 47 | 33 | 11 | 4 |

The median error penalty of choosing the balanced split instead of the retrospectively best split is zero at every fine high-precision order. But at \(p=16\) it is 1.37 bits already on the coarse high-precision grid, and 2.87 bits at 53 bits. Thus the static norm minimum is not the same as a universal best numerical method, even before considering cost.

At the fine 576-bit grid, median \(\log_2(E_{\rm Taylor}/E_{\rm new})\) and strict wins are:

| Order | Balanced split vs Taylor | Half-singleton vs Taylor |
|---:|---:|---:|
| 6 | +4.382 (66/68) | +4.909 (66/68) |
| 8 | +6.424 (67/68) | +7.883 (67/68) |
| 12 | +11.507 (68/68) | +12.978 (68/68) |
| 16 | +17.155 (68/68) | +17.737 (68/68) |

The order-16 balanced method improves over the old Hermite profile by a median 6.77 bits and wins all 68 pairs. The half-singleton profile improves over the previous centered profile by 7.74 bits and wins 67/68; it improves over the balanced split by .93 bits and wins 56/68. At order 6 the previously centered profile is often better than either new choice. No single parameter choice wins everywhere.

At 53 bits, the balanced order-16 method has *larger* median error than Taylor by 1.669 bits, and wins only 7/68; the half-singleton loses by a median 1.226 bits and wins 11/68. This explicitly warns against selecting a practical finite-precision integrator solely by minimizing exact principal error coefficients.

## 4. Separate scalar and analytic operation counts

Use the symbolic counts of the actual streaming evaluator's loops: each scalar addition, subtraction, multiplication, division and negation is counted, including the sums and stage matrix products. Exp, sqrt, log and joint sin/cos calls are counted separately. Exclude dynamic guard checks, diagnostic/reference work, memory traffic, casts, and final state addition (these are increment comparisons). No arbitrary scalar-equivalent transcendental weight is introduced.

For the one-singleton family with nonempty final block, the jet recurrence itself has work proportional to \(q^2+s^2\), minimized at the balanced split for fixed \(p\). The no-final-block choice lengthens the origin jet but saves one primitive evaluation. Sparse matrix operations can change the exact scalar count. Median total scalar-work ratios to the same-order Taylor increment are:

| Order | Balanced split | No-final-block | Half-singleton |
|---:|---:|---:|---:|
| 6 | .780 | .954 | .708 |
| 8 | .759 | .959 | .698 |
| 12 | .739 | .969 | .694 |
| 16 | .728 | .975 | .691 |

For RHS expressions with real analytic primitive calls, the ratios to Taylor's primitive count are exactly three, two and four respectively. The per-model primitive counts are retained. The balanced split has minimum scalar count within the integer family in 37,37,32,23 of the 37 formulations at orders 6,8,12,16 respectively.

Minimize observed error, scalar count and primitive calls simultaneously without weights, within each fixed order/state/precision/step group. The finite-grid nondominance counts in the summary show both balanced and no-final-block methods often survive, as does the half-singleton. For instance at order 16 and fine 576-bit steps they are on the front in 33,34,67 of 68 starts respectively; Taylor also survives in 36 groups because of the primitive-call tradeoff. This is not a statement of optimized frontiers or hardware running time. The transformed coordinate coefficient scales can also differ by orders of magnitude, and must be interpreted with their chosen basis and the actual state jet scales.

## 5. Reproduction and scope

The new compact aggregate contains only the 7,400 new rows, method work counts and model identities. Use the pinned reference packet for the previous methods' errors, exact reference states and endpoints. The analysis adds no fitted coefficients, reweighting or empirical parameter optimization. The comparison uses local increments, not global error on long trajectories; the separate inverse-variational boundary theorem explains why those rankings need not agree.

Run the scripts with Python, SymPy and gmpy2 and the pinned sibling mathematical packets. A fresh selected replay reproduces all 400 rows for the porous-flow and matrix-square-root cases exactly, including the prediction and work diagnostics. The aggregate analysis also reproduces byte-for-byte. No new ordinary stage-count, Lean, universal accuracy or real-time computational superiority result is claimed.
