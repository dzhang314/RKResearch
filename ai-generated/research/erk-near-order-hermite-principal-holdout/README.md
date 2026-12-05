# Signed principal-error prediction and centered Hermite methods on an independent application holdout

The [confluent principal-profile analysis](../erk-near-order-hermite-principal-profile) gives exact two- or five-terminal descriptions of all leading B-series residuals, and rational centered variants whose absolute principal coefficients do not exceed Taylor's at orders 5–20. The [signed contraction recurrence](../erk-near-order-hermite-principal-contraction) evaluates the leading error vector on a specified smooth ODE without enumerating trees.

This packet tests both ideas on previously inventoried application equations disjoint from the original analytic Hermite study. No terminal value, parameter, predictor weight or problem mixture was fitted to these observations. The integrators are **derivative-access maps**, not ordinary explicit RK methods using a fixed number of black-box RHS calls.

## 1. Independent mechanisms and reference flows

Use all 16 formulations from the [Earth packet](../erk-accuracy-measures-earth-applications) and all 21 from the [gap holdout](../erk-accuracy-measures-gap-holdout). These are not 37 new mechanisms in the cumulative census. Three deliberately retained autonomous affine reservoir/cascade/compartment controls have identical exact one-step maps for all compared integrators; the other 34 formulations comprise the informative comparison panel. Some of the latter are nonautonomous linear-in-state systems, so we do not assume all are nonlinear in state.

The source equations span 14 domain labels, including matrix and constrained computational flows, geometric evolution, terrestrial hydrology, climate/ice, ecosystem processes, circuits, friction/internal-state mechanics, transport, nonlinear material/fluid models and celestial mechanics. Frozen provenance, duplicate groups and step scales \(H\) remain in the upstream manifests. Our mathematical-expression interpreter adds positive-branch logarithm and literal exact integer powers to the preceding analytic grammar. Source-specified smooth-branch guards are checked on reference and actual constant stage states. No event-crossing or singular-flow claims are made.

For each formulation round its catalog initial state to 16 binary significand bits, and also use the state obtained by similarly rounding the high-precision reference at time \(2H\). These are two exactly representable starting states per equation, not separate mechanisms or parameter samples. The second state is a nearby start, not asserted to be the exact continuation of the first.

At each of 74 starts compare the order-\(p\) Taylor integrator, original Hermite limit (odd interior \(a=1/4\), even interiors \(-1,2\)), and centered Hermite limit (odd \(a=1/2\), even \(a=(r+1)/(2r+3),d=(r+2)/(2r+3)\)), for \(p=6,7,8,9,12,16\). All three have the same degree-\(p\) scalar stability polynomial. Take one step at \(H/2,H/32,H/512\) using 576 bits, and additionally at \(H/2\) using 53 and 113 bits. These are local increment comparisons before final state addition (unlike the preceding global trajectories). High precision approximates the intended exact map, not a hardware format.

Reference flows use time-Taylor degrees 64 and 88 at 640 and 832 bits, successively comparing one/two, two/four, etc., substeps until normalized endpoint discrepancy is below \(2^{-420}\). All 222 reference endpoints resolve: 181 on the first pair, 21 on two/four, 16 on four/eight, two each on eight/16 and 16/32. Worst final normalized discrepancy is below \(2^{-421}\). A separate naive Taylor evaluator from the atlas, with a logarithm extension, independently checks each formulation's first/coarse reference at 384 bits and degree 32 using substeps; its worst discrepancy is below \(2^{-172}\).

These are convergence-checked references, not rigorous interval enclosures. A diagnostic uncertainty floor combines 64 times the last reference discrepancy with a scale times \(2^{-700}\). High-precision method comparisons additionally use a precision-scale diagnostic term, not a universal rounding theorem. Every high-precision error lies more than \(2^{259}\) above these floors. All 6,660 increments and 444 sets of predictions pass all arithmetic and domain guards.

## 2. Compute the signed leading error without enumerating trees

For a smooth autonomous system the grade-\((p+1)\) method-minus-exact coefficient is

\[
 \mathbf Z_{p+1}=\sum_{|t|=p+1}\frac{R_t F_t(\mathbf y)}{t!\sigma(t)},
\]

where \(R_t\) is the factorial-relative residual, \(F_t\) the elementary differential, and \(\sigma(t)\) the symmetry coefficient.

The published recurrence groups root children by the unique large child, and the exceptional pair of large children in the even case. Compute the ordinary exact solution Taylor coefficients, truncate that state jet to degree \(r\), and evaluate the Taylor coefficients of the RHS and its first-order directional derivative along that polynomial jet. Given the residual terminal values, the causal recurrence uses only these coefficient actions (and a single Hessian action for even orders). It is linear in the terminal values and never enumerates the order-\((p+1)\) grade.

For nonautonomous problems use the usual autonomous time augmentation: the first time coefficient is one and subsequent coefficients are zero, so all distinguished large-child derivative directions have zero time component. The dual-jet actions need only derivatives with respect to the physical state, with time still varying along the base jet. The Hessian divided by two is the second Taylor coefficient along the relevant state direction.

The independently written streaming DAG evaluator supports addition, subtraction, multiplication, division, exp, sin/cos, positive sqrt and positive log. Its directional derivative recurrence uses the chain rule in power-series arithmetic. An exact rational test on a generic two-component quartic **nonautonomous** polynomial field with explicit time augmentation compares its Taylor coefficients and both actual Hermite profiles against independently enumerated elementary differentials. Every contraction agrees exactly for \(p=5,\ldots,9\). The recurrence has a separate all-order proof and independent polynomial replay.

For the application holdout calculate every principal coefficient vector at precisions 448 and 576 independently. Their observed difference supplies a prediction-resolution diagnostic, with the worst margin over 431 bits. The full vectors are stored as exact rational representations of the high-precision calculation.

At step \(h\), compare the prediction \(h^{p+1}\mathbf Z_{p+1}\) with the actual method-minus-reference increment \(\mathbf e\). Retain both the absolute and the true-increment-normalized error, the predicted norm, and the signed vector discrepancy

\[
 \frac{\|\mathbf e-h^{p+1}\mathbf Z_{p+1}\|_2}{\|\mathbf e\|_2}.
\]

Also retain the vector cosine. These are problem-specific diagnostics, not universal method-only accuracy metrics.

## 3. Does the signed prediction work?

The three autonomous affine controls are tied: all 108 high-precision method-comparison groups have identical reported principal and actual error magnitudes. Retain these equality checks but omit them from the preference counts.

There are 1,224 noncontrol individual method-vector observations at each high-precision step (68 starts, six orders, three methods).

| Step | Median relative signed discrepancy | Within 1% | Strict pair rankings correctly predicted |
|---:|---:|---:|---:|
| \(H/2\) | .031706 | 257/1224 | 1196/1224 |
| \(H/32\) | .001990 | 1043/1224 | 1215/1224 |
| \(H/512\) | .000124 | 1204/1224 | 1224/1224 |

The median discrepancy decreases by approximately 16 in each refinement, as expected for the leading term of an order expansion. The finest-grid median cosine exceeds .9999999997. These are design counts, not independent random trials.

Larger steps have informative exceptions. For the noncommuting matrix-square-root flow, centered order nine at \(H/32\) has discrepancy about 66.4 because the actual error is far smaller than the predicted leading term; higher-order errors can cancel it. At the finest grid the largest discrepancy is about .150 (centered order nine, second projected-rank-one state), although its error direction still has cosine about .9924. This is an asymptotic prediction, not an exact finite-step formula.

For comparison, the static scalar measures make these rank predictions over the same 1,224 strict method pairs at the finest grid. They use absolute norms of the factorial-relative residuals or conventionally normalized B-series coefficients.

| Predictor | Correct | Wrong | Tied |
|---|---:|---:|---:|
| Signed principal contraction | 1224 | 0 | 0 |
| Conventional \(L^2\) | 1105 | 119 | 0 |
| Conventional \(L^1\) | 1075 | 149 | 0 |
| Conventional \(L^\infty\) | 999 | 89 | 136 |
| Factorial-relative \(L^1\) | 1021 | 203 | 0 |
| Factorial-relative \(L^2\) | 959 | 265 | 0 |
| Factorial-relative \(L^\infty\) | 180 | 364 | 680 |
| Chain residual or stability polynomial | 0 | 0 | 1224 |

No arbitrary tie score is assigned. Conventional \(L^2\) is a useful simple static summary here, while factorial-relative maximum cannot distinguish centered Hermite and Taylor at all. This is a sensitive comparison of three specifically constructed derivative methods, not a general ranking theorem for arbitrary RK tableaux. The signed prediction uses actual ODE derivatives, so its higher predictive ability does not make it a method-only scalar measure.

## 4. Do the centered clocks improve errors?

Within each pair use the same initial state, order, step, precision and reference. Positive median \(\log_2(E_{\rm old}/E_{\rm new})\) favors the method to the right.

| Precision / step | Taylor → original | Taylor → centered | Original → centered |
|---|---:|---:|---:|
| 576 / \(H/2\) | +5.978 (396/408 wins) | +7.048 (403/408) | +.344 (252/408) |
| 576 / \(H/32\) | +5.997 (396/408) | +7.243 (403/408) | +.352 (275/408) |
| 576 / \(H/512\) | +6.000 (396/408) | +7.267 (403/408) | +.343 (276/408) |
| 113 / \(H/2\) | +5.534 (395/408) | +6.913 (397/408) | +.347 (254/408) |
| 53 / \(H/2\) | +.805 (267/408) | +1.423 (294/408) | +.416 (260/408) |

At the finest high-precision grid, centered-over-original median gains are +2.966, +.216, +2.748, +.248, +.912, **−.558** bits at orders 6,7,8,9,12,16 respectively. At order 16 only 19/68 pairs favor centered. Conversely every gap-holdout state/order combination and 151/156 Earth noncontrol pairs favor centered over Taylor. This supports the new profile but explicitly falsifies blanket centered-over-original superiority.

At 53 bits the signed principal formula predicts 853 of 1,189 strict observed pair rankings (35 actual ties). Median vector discrepancy is near one, reflecting arithmetic overwhelming the leading truncation term on many high-order cases. The centered variant has lower pooled median errors at 53 bits, but at order 16 its median error is higher than both the old variant and Taylor. A separate finite-precision/conditioning measure remains necessary.

Exact transformed coefficient magnitudes also warn about the even centered construction: in the fixed monomial/point basis, \(\max(1,\max|A_{ij}|,\max|b_i|)\) is about 9,482 at order 12 and 1.16 million at order 16, compared with about 52.8 and 878 for the old variant. The centered odd examples have smaller coefficient maxima. These are representation-dependent diagnostics, not physical-stage caps or universal roundoff condition numbers. The principal-objective improvement alone does not resolve this tradeoff. No scalar-work or timing comparison is asserted for the new profiles.

## 5. Reproduction and limitations

Run the scripts with Python, gmpy2 and SymPy using the pinned upstream mathematical packets. The aggregate contains each catalog identity, source suite and alias, initial states, reference endpoints and uncertainty receipts, principal vectors, and paired actual-predicted diagnostics. No duplicate per-case caches are included. The compact summary retains order/step/precision strata and per-suite/per-model comparisons.

This is an independent application test relative to the earlier 22-model analytic Hermite panel, not a new probability sample or increase in distinct mechanism count. All 576-bit runs approximate intended exact derivative maps; finite-precision observations include arithmetic perturbations in addition to local truncation. We establish neither universal profile norms, optimized parameters, general practical solver superiority, ordinary RK stage-bound changes nor a Lean-native certificate.

Fresh selected replays reproduce the entire prediction vectors, reference endpoint data and all 540 calculation rows exactly for the seasonal ice, Fisher–Rao logarithmic and moving-polygon curvature models.
