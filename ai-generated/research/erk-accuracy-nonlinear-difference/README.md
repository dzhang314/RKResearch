# Exact nonlinear signed-difference propagation for explicit RK arithmetic

Status: independently audited mathematical/source proof; full 18-model existing-structure panel passed all 1,632 trajectories and 19,584 steps. No new application-census count, no Lean.

## 1. Derivation and target

Use the exact stored explicit RK tableau (rounded A,b, exact row sums \(c=A\mathbf1\)). At a fixed mathematical step time \(t\), step \(h\), the actual native program records input \(x\), output \(x^+\), all stage states \(U_i\), and the actual computed stage times \(\widehat t_i\), including row-sum and clock execution rounding. Let the separately advanced exact stored-map input be \(\bar y=x-e\); its stages \(Y_i\) use mathematical clocks \(\tau_i=t+h\sum_j a_{ij}\). This targets accumulated **execution error relative to the exact stored map**, not the true ODE/truncation, tableau coefficient leakage, or input quantization. Both paths start from the identical native-rounded initial state.

Define exact mathematical base slopes \(k_i=f(\widehat t_i,U_i)\), not the rounded slopes originally calculated in native arithmetic. Define residuals
\[
r_i=U_i-x-h\sum_{j<i}a_{ij}k_j,\qquad
r_o=x^+-x-h\sum_i b_i k_i,
\quad \theta_i=\widehat t_i-\tau_i.
\]
These residuals include stage/output and RHS execution effects, including rounding of model constants in the declared polynomial program. Because the step is explicit, the actual discrepancy \(d_i=U_i-Y_i\) satisfies the **causal exact recurrence**
\[
\begin{aligned}
d_i&=e+r_i+h\sum_{j<i}a_{ij}\Delta k_j,\\
\Delta k_i&=f(\widehat t_i,U_i)-f(\widehat t_i-\theta_i,U_i-d_i),\\
e^+&=e+r_o+h\sum_i b_i\Delta k_i.
\end{aligned}\tag{1}
\]
This follows by subtracting the exact stored stage and output formulas. No tangent approximation, Newton stage solve, or true-flow oracle is needed for (1). For general analytic fields one can evaluate the second line literally, but subtraction of nearly equal polynomial expressions is undesirable in finite arithmetic.

## 2. Finite-difference algebra

Evaluate each polynomial intermediate as a pair \((P,dP)\), where \(P\) is its value at the native stage/time and \(dP=P-P_*\) is its signed difference from the corrected stage/time. Constants have difference zero, variables their actual discrepancies (state \(d_i\), time \(\theta_i\)); addition componentwise. The exact product rule is
\[
(P,dP)(Q,dQ)=(PQ,\ P\,dQ+Q\,dP-dP\,dQ). \tag{2}
\]
It follows by expanding \(P_*=P-dP,Q_*=Q-dQ\). It is not the dual-number product: retaining the cross term makes the difference finite and exact at every order. Omitting the cross term instead recovers the directional derivative at the native arguments (the linearized approximation). By induction over the polynomial expression DAG, (2) gives the full nonlinear slope difference in (1), without subtracting two nearly equal slopes. This separation also avoids prematurely forming the rounded corrected state \(U_i-d_i\). Actual rounded pair arithmetic is still an approximation, with accuracy to be tested. Exact arithmetic equivalence does not establish lower cost or universally superior floating accuracy.

Representing every base/residual/difference by a directed interval makes (1)–(2) a valid enclosure under arbitrary interval prior error. The stage recurrence is acyclic; no root tube needed. Independent interval reference advances the stored method directly from its own prior state box using the same exact polynomial and exact stored row clocks, and compares cumulative component enclosures at each step. A small direct rational oracle on selected low-dimensional RK4 cases independently verifies finite-difference recurrences exactly.

The supplied predictor modes are:
- Paired at native precision q or q+16 for both residual recomputation and nonlinear propagation.
- Naive finite difference at q or q+16 with the same residual calculation; evaluate both polynomial values and subtract.
- Linearized pair propagation at q+16 (drop every product's quadratic cross term), same residuals.
- Exact mathematical rational local residuals rounded once to q, then q-bit nonlinear paired propagation (oracle control isolating accuracy of propagation given accurate residuals; not an efficient practical claim).
- Direct independently advanced q+16 stored trajectory and subtraction from actual output, with exact stored row clocks rounded once rather than recomputed native row sum. This is a higher-precision rerun baseline, not a predictor oracle.

All practical paths use only native traces and stored coefficients. Exact residual oracle and direct higher-bit rerun explicitly labeled. The separate 448-bit Arb interval path is an independent exact-reference comparator; the directed paired certificate does not use it.

## 3. Design and scope

Reuse the existing 52-method frozen rounding table artifact and select 12 independent labels spanning order 4–12 (RK4 classical/3/8, Butcher, Cash-Karp, TsitPap, Curtis, Sharp, Feagin, Ono). Exact classical/QD4 alias not included. Existing memory/electrodiffusion polynomial catalogue (5 mechanisms), eleven polynomial fields from the application atlas, and two high-dimensional nonautonomous semidiscretizations (48 and 96 states) form 18 existing controls, not a new census. Atlas polynomial expressions are expanded symbolically over rationals into monomial lists (restricted arithmetic grammar), so the mathematical model is unchanged but the declared native evaluation DAG can differ from earlier direct DSL execution. All native methods here use a common monomial-prefix cached program, not a claim to reproduce arbitrary implementation rounding. Source labels, dimensions and method selection explicit. High-dimensional subset uses six methods to control cost. Every model uses its previously recorded local H and common horizon 8H on two grids of 8/16 steps. All four MPFR native precisions 11,24,53,113. Guarded stored/native/corrected stages retain physical domain guards where present. A disclosed bounded-panel magnitude guard \(2^{20}\) stops runaway trajectories instead of clipping; report failures, don't average beyond. Atlas fields with no inherited affine guard are used as algebraic polynomial test equations; no physical continuation inferred beyond tested range.

Directed intervals are 448-bit Arb (exact rational coefficients/clock enclosures). Norm comparisons use exact squared Euclidean bounds derived from dyadic endpoints, with strictly positive lower denominator for relative errors. Relative midpoint ratios are descriptive; 1%/10% flags use squared exact inequalities. Method ranks are within order/model/mesh/precision, not across orders. Any unresolved overlaps/failures retained. No population-level or intrinsic-score superiority claim.

## 4. Full results

All 1,632 planned trajectories, 19,584 steps, 191,232 independent component enclosures and 9 exact rational nonlinear stage/output replays passed; no physical/magnitude guard, predictor, reference, or unresolved denominator failures. The 16 memory/atlas formulations use twelve methods; two high-dimensional formulations use six. All 18 are previously counted mechanisms, not evidence of 18 new applications. The same-order comparison support is 544 matched pairs.

| Error estimator | Correct ranks (of 544) | Certified ≤1% (of 1,632) | Median relative discrepancy | Maximum descriptive discrepancy |
|---|---:|---:|---:|---:|
| Paired, q+16 | 544 | 1632 | \(1.3630\cdot10^{-6}\) | \(8.8247\cdot10^{-5}\) |
| Naive subtract, q+16 | 544 | 1632 | \(1.5549\cdot10^{-6}\) | \(9.4728\cdot10^{-5}\) |
| Linearized, q+16 | 543 | 1626 | \(2.3041\cdot10^{-6}\) | .0914492 |
| Direct rerun, q+16 | 544 | 1632 | \(1.47785\cdot10^{-5}\) | .000259829 |
| Exact residuals, paired propagation q | 541 | 1631 | \(3.4356\cdot10^{-9}\) | .0154535 |
| Paired, q | 468 | 43 | .0987569 | 9.36081 |
| Naive subtract, q | 473 | 30 | .110497 | 7.55522 |

Rank and threshold counts use exact interval norm-squared comparisons. Printed relative medians, maxima and radius ratios are descriptive floating approximations of the underlying interval ratios, not additionally upward-rounded decimal certificates. All q+16 and exact-residual modes satisfy the 10% threshold on all paths. Directed paired certificate norm boxes resolve all 544 ranks; maximum displayed relative radius bound \(1.346\cdot10^{-66}\), thanks partly to the 448-bit Arb enclosure working precision. This certificate is not a low-cost native-precision estimator.

The nonlinear paired correction has a modest aggregate improvement over literal subtraction at q+16, not a universal strict win. Both have every rank and one-percent threshold. Its more meaningful benefit over linearization occurs at very low native precision: for q=11 the linearized median is \(9.3214\cdot10^{-5}\), maximum .0914492, whereas the full finite-difference pair median is \(1.2982\cdot10^{-6}\), maximum \(3.4640\cdot10^{-5}\). All six failed linearized one-percent thresholds occur at q=11. The Rosenbrock gradient and moving-mesh problems exhibit the largest linearization failures. At q=53 and113 the nonlinear terms are usually beneath the q+16 residual computation noise, and the linearized/paired medians coincide to displayed precision.

The residual evaluation itself is the main same-precision bottleneck. Paired propagation at q with exact mathematical local residuals rounded once to q is accurate even when native-q residual reevaluation is not. Its q=11/24/53/113 descriptive medians are .000759904, \(8.3447\cdot10^{-8}\), \(1.5781\cdot10^{-16}\), \(1.4713\cdot10^{-34}\), respectively. This oracle control does not establish that exact residuals are cheap to obtain. The paired and naive same-precision predictors rank fewer methods correctly; neither is satisfactory merely because it is mathematically exact in real arithmetic.

The direct q+16 independently advanced finite-precision path is a strong practical control: all ranks and thresholds, slightly larger median discrepancy. No runtime/equal-work comparison was made. The results support a signed error decomposition that retains nonlinear propagation and treats accurate residual evaluation separately, not a new intrinsic tableau-accuracy score.

Tiny replay: 8 paths/64 steps, 288 directed component overlaps, 1 exact rational check, all four strict pairs, no failures. Detail SHA d1b427867d401b3ce6d50b6a062fb6b9071ecd7479000d69bcb136c4b45ade0f.

## 5. Reproduction

Exact external source/fixture hashes in INPUTS.sha256. Python 3.12.16, gmpy2 2.3.2 / MPFR 4.2.2, SymPy 1.14.0, python-flint 0.9.0. Run "sha256sum -c SOURCE.sha256" and "sha256sum -c INPUTS.sha256" from this folder. "PYTHONDONTWRITEBYTECODE=1 python -B signed_difference.py tiny" or "full" (optional single existing model ID after full). Full emits one exact compact JSON line per model and the combined receipt. The latter is summary.json with trailing LF. block-digests.json records raw and complete block receipt hashes for independent replay without duplicating traces. Source SHA 9d1c96448e8aef7d442bbd50c4340eb15eb5e57956a11a294a7f95073ed26d2d. All proof/code audits independently passed. No Lean.
