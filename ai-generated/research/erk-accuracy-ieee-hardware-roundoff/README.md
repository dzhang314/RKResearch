# Native IEEE arithmetic, fused multiply-add, and RK accuracy

**Result.** In a frozen, ordinary-method panel the error in forming the RK increment usually decreases modestly when multiply-adds are fused. The error in the final stored state often does not change. FMA is not a monotone accuracy improvement: exact counterexamples exist, and ordinary tableaux also sometimes become less accurate. A finite-step operation-sensitivity energy predicts ensemble increment RMS much better than a small-step, weight-only score for p5/p6 here, but it depends on the RHS, state, step and implementation. It does not justify adding another problem-independent accuracy column.

This is a native floating-point validation, not a new stage bound, numerical-order theorem, Lean verification or application census addition.

## 1. Frozen experiment

The complete design and exact input data are in `design.json`, `models.json` and `methods.json`; their hashes were frozen before native runs. There are 18 previously sourced ordinary published p5–8 formulas (10/4/2/2 by order), classical and three-eighths RK4, Heun and explicit midpoint. Every exact rational tableau satisfies its stated order and fails at least one next-order rooted-tree condition. The p7 and p8 comparisons each have only two independent formula families. Embedded relatives and the two Higham–Hall variants are not independent families.

The ten previously studied formulations are a deterministic thermostat, reduced electromechanical circuit, Rosenbrock gradient flow, population competition, three-wave envelopes, affine oscillator moments, coupled nonlinear elastic modes, periodic Allen–Cahn, a noncommuting time-dependent linear ODE and nonlinear Cattaneo thermal flux. These are **reused equations**, not ten new census entries. Their source URLs and catalogue hashes are in the manifest. The final two are separate prior-source blocks, deliberately held out of the main atlas block. Neither is a new random sample of an application population. Polynomial RHS arithmetic with dyadic constants avoids conflating fused RK accumulation with library transcendentals.

For each model, fix 32 mantissa-rich exact rational starting states in a small box about its prior starting point. Round each independently to binary32 and binary64 (24 and 53 significand bits). The two disjoint 16-state halves estimate reproducibility of observed RMS rankings. The four step choices are the previous dyadic base step, 4/5 of it, the base step divided by 128, and its 4/5 multiple. Nominal steps are rounded directly from exact rationals; binary32 is **not** obtained via an intermediate binary64 approximation.

Let the exact intended coefficients be A and b, with c=A1; store A, b, and c individually rounded to the specified format. In both formats 19 of the 22 tables have at least one nonzero exact difference between a stored c_i and the sum of the stored A row (89 and 86 stages respectively). For the one nonautonomous formulation, the code explicitly uses the stored c, not a recomputed row sum. This storage convention matters. All comparison maps share the same stored initial state, starting time, step and RHS constants.

The direct Butcher code forms row sums in original index order, skipping zero coefficients. All stages are evaluated, even unused terminal stages. Four implementation policies form a 2 x 2 design:

| Policy | Row and output accumulation | Stage, final-state and stage-time update |
|---|---|---|
| 0 | separate multiplication and addition | separate |
| 1 | explicit FMA | separate |
| 2 | separate | explicit FMA |
| 3 | explicit FMA | explicit FMA |

The polynomial RHS itself is **strict separate arithmetic under every policy**, with a fixed expression DAG. The recorded increment is always the separately rounded product of h and the final weighted sum; under policies 2/3 this is a diagnostic, not a value actually used by the fused final-state update. At a nonautonomous stage the same policy controls t+h c_i. For trajectories, the prescribed external grid t_n=RN(t_0+n h) is shared by all policies; the code forms this with one explicit FMA independent of policy. It is not a cumulatively advanced clock.

In total there are **225,280 native single-step records** (22 methods, ten models, 32 states, four step choices, two formats, four policies). A separate trajectory selection has six methods, four models, two frozen initial states, N=16/64/256 steps, both formats and all four policies at target elapsed time 1/4: **1,152 native endpoint records**. The latter are not extra independent method families.

## 2. Actual machine arithmetic and independent replay

The actual executable is C++20, GCC 14.2.0, AMD EPYC 9V74 x86-64, compiled with

```text
-O3 -fno-fast-math -ffp-contract=off -frounding-math -fno-tree-vectorize -mavx -mfma
```

Inputs and outputs are binary hexadecimal bit patterns. The executable asserts IEEE binary radix, the expected format width and no extended floating evaluation. It sets FE_TONEAREST, verifies FLT_EVAL_METHOD=0, and clears FTZ and DAZ (MXCSR=0x1f80). The normal main study has no nonfinite results and no invalid, divide-by-zero, overflow or underflow exception flags. `hardware.json` contains compiler, CPU, raw-output hashes and disassembly receipts. In the exact wrappers, separate arithmetic uses vmulss/vaddss or vmulsd/vaddsd, while fused arithmetic uses vfmadd132ss or vfmadd132sd. Thus the comparisons are actually implemented as stated, not inferred from source syntax.

MPFR 4.2.2, gmpy2 2.3.2, in **IEEE-range contexts** with subnormal rounding, reproduces all **1,945,472** native final increment/state coordinates bit-for-bit, including zero signs. An independent integer quotient/remainder round-to-nearest-even kernel reproduces 9,568 format conversions (including ties, subnormals and overflow) and 14,080 selected full RK step replays, with no disagreements. The same selected states give 7,040 outward-directed 192-bit interval checks of the mathematical intended/stored RK maps, with maximum coordinate interval width 9.88e-57. The 192- versus 320-bit centers agree to relative 3.35e-57 in the local maps and 1.40e-56 in complete trajectory endpoint maps. The selected interval checks and all-map precision replays have different evidential scope; this is not an interval proof of every exact ODE trajectory.

MPFR with its usual broad exponent range by itself is not hardware validation. The IEEE contexts used here have the actual exponent range and gradual underflow. The direct operation tape must also coincide.

## 3. Error channels and testable scores

Let Δ be the mathematical increment with the original exact coefficients, and let Δ_r be the mathematical increment with the stored coefficients (evaluated here at high precision). For the native increment Δ_f, separate the signed contributions

\[
\boldsymbol\Delta_f-\boldsymbol\Delta =
(\boldsymbol\Delta_f-\boldsymbol\Delta_r)+
(\boldsymbol\Delta_r-\boldsymbol\Delta).
\tag{1}
\]

The first is arithmetic after storage; the second is coefficient storage only. Normalize their magnitudes by u times the norm of the *same* mathematical stored increment, where u=2^{-q}. Do the analogous comparison for the actual stored final state (different denominator). Neither is the exact-flow truncation error. The analytic control in Section 6 additionally measures truncation against the true solution. Very small unresolved numerical values (<2^-130 in the normalized coordinate) are recorded separately; no inference relies on their being positive.

The previous small-step score has a clean reference interpretation. Use the actual rounded coefficients, and let (b_{j_1},...,b_{j_m}) be the nonzero weights. Under separate accumulation, use

\[
 C_{\rm out}^2\coloneqq
 \sum_{b_i\notin\{0,\pm 2^a:a\in\mathbb Z\}}b_i^2+
 \sum_{k=2}^{m}(\sum_{v=1}^{k}b_{j_v})^2.
\tag{2}
\]

For fused accumulation retain only the first product term (if not an exact power-of-two multiplication) in the first sum. The later products are part of the fused operation. Let C_stage² be the sum of b_i² over stages with a nonempty A row, and C_store² be the sum of b_i². The conditional static predictor is sqrt((C_out²+C_stage²+C_store²)/6), adding (sum b)²/6 for a non-power-of-two h. This is the earlier small-step, scalar-reference, once-rounded-slope model with the appropriate FMA mask. It is not a bound on a general RHS or RNE.

A more precise diagnostic uses the derivative of the entire computation with respect to additive primitive-operation errors. At stage i, with the exact stored-tableau slope k_i, Jacobian J_i of the RHS and derivative with respect to time f_{t,i}, calculate backwards

\[
 G_i\coloneqq h b_i I+\sum_{j>i}h a_{ji}H_j,
 \qquad H_i\coloneqq G_iJ_i .
\tag{3}
\]

G_i transfers an additive slope error into the final increment and H_i transfers an additive stage-state error. A stage-time error is transferred by G_i f_{t,i}. The code similarly differentiates the exact RHS expression DAG (a shared subexpression is one node). Row sum errors are propagated through h H_i, stage-update errors through H_i, output accumulation through h I, and the final stored-state operation is included when predicting that output. At a fused multiply-add there is just one additive error at the result, with no separate product perturbation.

For an ideal primitive operation result r and its output sensitivity vector D, the assumed independent centered rounding contribution to squared error, divided by u², is ||D||² times either r²/6 (relative phase model), or

\[
 V(r)\coloneqq 2^{2\lfloor\log_2|r|\rfloor}/3
\tag{4}
\]

for nonzero normal r (uniform absolute position within the corresponding binade; zero contribution for r=0). The latter is exactly spacing²/(12u²); it does not claim that actual RNE phases are uniform. Exact sign changes, power-of-two constant multiplications/divisions and zero copies are masked. An optional variant additionally masks safely interior Sterbenz subtraction cases at the ideal operands. Add the contributions in quadrature and divide their square root by the corresponding output norm. This is a first-order, independent-operation expectation model, not a deterministic bound; repeated-stage correlations, exact phases and systematic biases can invalidate it. In particular the derivative depends on the actual ODE, state, step and implementation. No coefficients are fitted to observed errors.

The statistical comparisons use logarithms of positive same-order, same-problem/format/step/policy method-pair RMS ratios. Skill = 1 minus the weighted squared log-ratio prediction error divided by the weighted squared observed log ratio (equal-error prediction is the baseline). Ranking concordance is a separate statistic. Weight the broad domains equally and divide within a domain among the distinct formulations; weight distinct method-family pairs equally and divide within the pair among entries. Weight precision and step strata equally. The 32 nearby states are an RMS ensemble, not 32 independent ODEs. The score comparison excludes same-family pairs. These are descriptive finite-panel diagnostics, not PCA variance, population variance explained or confidence intervals for unseen solvers.

## 4. Results on ordinary methods

No-fit log-ratio skill for arithmetic increment RMS, **separate policy**:

| Order | Static small-step | Full tape, relative | Full tape, binade | Independent source holdout: static / relative / binade |
|---:|---:|---:|---:|---:|
| 2 | .232 | .845 | .842 | .243 / .806 / .796 |
| 4 | .064 | .023 | .020 | -.086 / -.231 / -.239 |
| 5 | .787 | .914 | .915 | .794 / .925 / .923 |
| 6 | .812 | .911 | .914 | .781 / .888 / .893 |
| 7 | .358 | .351 | .351 | .410 / .436 / .411 |
| 8 | .704 | .710 | .715 | .717 / .738 / .735 |

The p5 full-tape binade model stays at .910–.919 when any one whole domain is omitted, and achieves .835 rank concordance. On the two independent source-block cases, the p5 and p6 actual/predicted RMS median is 1.023/1.026 and 10th/90th percentile interval .916–1.157 / .904–1.147. Adding the Sterbenz mask moves the main p5 skill from .9147 to .9156 and p6 from .9139 to .9138; this is not evidence for a distinct accuracy direction. Under fused sums the p5/p6 full binade log skills are .916/.904, versus .717/.782 for the static score.

A crude model cannot reliably distinguish the two ordinary p4 methods. The split-half ranks/skills are also weak there, and p7/p8 method-family counts are too small for strong transfer claims. The final stored-state RMS comparisons are much weaker than increment comparisons: p5/p6 rank .545/.562 and log skill .340/.145 for the full binade model. The final-state absolute RMS magnitude can be well calibrated (p5 binade actual/predicted median 1.001), without reliably separating methods with nearly equal errors.

Effect of **fusing sums only**, over format/model/step cells:

| Order | Median increment RMS FMA/separate | 10th–90th percentiles | Fraction of cells worse | Median stored-state RMS ratio |
|---:|---:|---:|---:|---:|
| 4 | .946 | .851–1.024 | .216 | 1 |
| 5 | .941 | .841–1.032 | .214 | 1 |
| 6 | .939 | .838–1.050 | .244 | 1 |
| 7 | .969 | .866–1.056 | .335 | 1 |
| 8 | .963 | .879–1.052 | .341 | 1 |

The dyadic-Heun/midpoint row coefficients are powers of two, so their sum-policy comparison is bit-identical. In the small-step p5 cells, 93.3% of stored-state RMS comparisons are ties. Many changed increments are too small to alter the rounded state update. About 4.2% of p5 cells have *opposite* signs for the FMA improvement in arithmetic versus the arithmetic-plus-coefficient error, because those signed errors can cancel. Even the no-fit prediction of FMA/separate RMS ratios itself has only .390/.298 skill for p5/p6 under the binade model.

For binary64 versus binary32, after dividing the relative arithmetic increment RMS ratio by the unit-roundoff ratio 2^-29, the medians are .992 (p5), .976 (p6), .981 (p7), .967 (p8); for p5 the 10th–90th percentile interval is .853–1.137. This supports expected **ensemble** roundoff scaling, not a prediction for one state. The median coefficient-only RMS as a fraction of arithmetic increment RMS under fused sums is .148/.079 for p5/p6. This sample has well-scaled ordinary methods and does not establish that coefficient rounding is always smaller than arithmetic. At a known format, keep the coefficient phase descriptor separate.

There is also an exact useful control: if h is a power of two and its products are exactly representable (normal finite range), replacing the stage or final expression RN(RN(h s)+y) with RN(h s+y) makes no difference. The same applies to the time update. Induction on stages proves equality of policies 0/2 and 1/3. The code checks **56,896** such native output-pair equalities across local steps and trajectories; all pass. For non-power-of-two h the equality need not hold. On the p5 non-power-of-two-step subpanel, updating with FMA alone leaves median increment RMS unchanged and gives 10th–90th ratios .988–1.022; it does not justify a new method ranking.

## 5. Exact corner cases and actual exponent-range effects

These controls are independently predicted by rational/bit arithmetic and observed on both native formats. They are calibrations, not new ODE sample counts.

Set u=2^-q, ε=2u, x=1+ε. For q≥3 the correctly rounded product 3x is 3+4ε (a tie, rounded to even). Take constant slope x and identical empty tableau rows.

- With weights (3,-3,1), the exact map has increment x for h=1. Separate multiplication gives exact cancellation of the first two rounded products; fused accumulation instead retains ε from the second operation. Its final result is x+ε, one extra ulp. Separate is exact.
- With weights (-2,3), the first product is exact. Fusing the second multiply-add gives x exactly, while separate products give x+ε. Fusing is better.

Both are consistent explicit order-one tableaux in exact arithmetic. Thus rounding each multiply-add correctly once, rather than twice, does not impose a global ordering on arithmetic errors when cancellation correlates them.

Let m be the minimum positive subnormal and M the largest finite number in the format.

- RN(m/2)+m is m, while fused RN(m/2+m) is 2m (nearest-even).
- M*2-M becomes positive infinity under separate operations; fused gives M exactly. This is an intermediate-overflow effect, not a property of the exact RK map.
- The forward Euler step for y'=-y at y=4m, h=1/2 gives 2m with gradual underflow. Deliberately enabling x86 FTZ+DAZ (MXCSR=0x9fc0, non-IEEE mode) instead returns zero. The half-minimum-normal product also vanishes in that mode.
- For y'=1 at y=1 with h=u/2, 1024 successive standard state updates all stagnate at 1, both separate and fused. The exact endpoint is 1+512u. Carrying one compensated summation correction gives that exact endpoint in this control. The compensation is a different implementation, not automatically a property of the tableau.

See `probes.json` and `probe-audit.json` for exact bit representations. These examples rule out a universal deterministic comparison by the number of rounding operations alone.

## 6. Whole trajectories and one exact-flow reference

The standard separate arithmetic endpoint error (relative to the exact stored-tableau trajectory on the same grid, normalized by u times endpoint norm) grows by a median factor 3.065 / 5.495 when N increases from 16 to 256 (binary32/binary64). The respective 10th–90th percentile intervals are 1.734–17.752 / 1.502–8.932; the sequence at N=16,64,256 is nonmonotone for 60.4% / 29.2% of the weighted endpoint cases. This limited four-model panel does not support a universal sqrt(N) rule for deterministic RNE. With 256 steps, the median fused-sum/separate endpoint-error ratio is 1 in both formats. The fused and separate policies can of course yield different individual trajectories.

For the existing noncommuting linear time-dependent equation x'=-x+(1+3t)y, y'=2y, there is an independent exact solution at arbitrary starting state and time:

\[
 (x(t_0+\tau),y(t_0+\tau))=
 ((x_0-t_0y_0)e^{-\tau}+(t_0+\tau)y_0e^{2\tau},\ y_0e^{2\tau}).
\tag{5}
\]

`analytic.py` uses this solution and the exact-tableau maps to isolate signed truncation, coefficient storage, arithmetic and total true-flow errors. At global endpoints it also separates external time-grid rounding from mathematical truncation by using an ideal exact grid in the latter reference. For the two selected initial clocks the actual uniform dyadic grid is exactly representable; the external-clock term is zero here, not a claim for arbitrary grids. Independent 192/320-bit true-solution centers agree within 2.33e-58 relative.

Example: binary64 Dormand–Prince 5, single small dyadic step h=1/2048, 32 states. In units of u times true-flow increment norm, RMS truncation is .002178, coefficient storage .12866, arithmetic 1.53367 (separate) versus 1.30837 (fused sums). Total RMS is 1.50968 versus 1.30317. For the **actual stored state** the total normalized RMS is exactly the same .467917 for both policies. At h=1/16 the increment truncation is instead 6.31e7 in those units; reducing arithmetic of order one makes essentially no difference to total error. The binary32 RK4 small-step increment shows the reverse: fused accumulation increases total RMS from 1.191 to 1.318, while the stored state remains unchanged.

At elapsed time 1/4 for binary64 Dormand–Prince 5, N=16 gives truncation RMS 22,780 in units of u times endpoint norm, whereas N=256 gives .02289. At N=256 actual arithmetic RMS is 6.545 and total true-flow RMS 6.522. This displays the finite-precision crossover directly, not by attributing all deviation from exact flow to roundoff.

## 7. Scope and reproducibility

**Scorecard recommendation:** keep the previously suggested simple relative principal truncation norm, linear-order descriptor, exact precision-specific coefficient leakage and an explicitly convention-bound arithmetic diagnostic separate. The finite-step independent-operation energy is a useful contextual reference; choose the simpler relative or binade version for that purpose and do not add both as supposedly independent intrinsic quantities. It cannot predict deterministic RNE correlations or replace actual solver tests. This experiment covers strict IEEE binary32/64 and one direct Butcher RHS/operation tape, not binary16, GPU modes, libm, automatically contracted/reassociated RHS expressions, low-storage or vectorized reductions, adaptive embedded pairs, compensated general RK, or mixed precision. These require controlled follow-up if important.

Public primary source links for reused models accompany the exact frozen expressions in `models.json`. All method coefficients are archived in `methods.json`; the published p5–8 inventory comes from the earlier high-order trajectory/tableau work. `prepare.py` checks exact rooted-tree order and constructs the frozen inputs from those catalogue fixtures (requires their paths). It is not needed to replay this packet.

- `solver.cpp`, `common.py`, `native.py`: actual C++ binary and typed RHS generator, input and output bit patterns, hardware audit.
- `enclose.py`, `probe_audit.py`, `replay.py`, `chunks.py`: independent rational RN-even and directed-interval audits, all-result MPFR IEEE replay and high-precision arithmetic decomposition; checkpoints by complete model.
- `energy.py`, `analyze.py`: scores and fixed, family/domain-balanced, no-fit comparison. `compact.py` keeps precisely the local per-cell quantities consumed by analysis. It omits raw bit arrays and redundant ancillary statistics; the full cells and raw outputs are regenerable and hashed.
- `analytic.py`: independent exact-flow control.
- `hardware.json`, `probes.json`, `probe-audit.json`, `*-replay.json`: observed machine conditions, hashes and exact checks.
- `compact32-cells.json.gz`, `compact64-cells.json.gz`, `global32-cells.json.gz`, `global64-cells.json.gz`, `analytic-cells.json.gz`, `summary.json.gz`: compact quantitative evidence. Running `python analyze.py --compact` on these observations reproduces the summary byte-for-byte; the analytic control was also replayed byte-for-byte from the native data.
- `EXPECTED.json` records raw bit-output and regenerated artifact hashes. `reproduce.sh` performs a fresh end-to-end replay in a new directory without overwriting the archived evidence. Requires x86-64 with AVX FMA, GCC C++20, objdump, Python3, gmpy2 (tested 2.3.2/MPFR 4.2.2), NumPy; specify PYTHONPATH if needed. Different platforms/versions can differ in diagnostics; exact equality claimed here only for the observed tape and machine run.

No duplicated raw bit streams, native binaries, build caches or model checkpoint data are committed in this packet.
