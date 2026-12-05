# Global trajectories for the confluent Hermite and Taylor integrators

The exact coalescent Hermite integrator from the [analytic jet study](../erk-near-order-hermite-analytic-jet) is a derivative-access method, not an ordinary \(p\)-stage ERK scheme. Here it is tested on complete trajectories against the same-order time-Taylor integrator with **the same analytic derivative access**, separately counting scalar arithmetic and transcendental primitive calls. The two methods have the identical scalar stability polynomial \(P_p(z)=\sum_{j=0}^p z^j/j!\).

On this frozen panel, the Hermite maps typically have much smaller global discretization error in sufficiently high precision at the same step size. The advantage persists across several horizons, but is not universal: some endpoint rankings reverse, ordinary machine precision often erases it, and scalar-operation savings do not automatically compensate for additional analytic primitive calls.

## 1. Frozen design and flow references

Reuse all 22 nonpolynomial analytic equations and both initial states per equation from the preceding local study. This is a trajectory extension, **not 22 new distinct ODE mechanisms or an independent new model sample**. The 44 model/initial-state cases span 15 application domains; dimensions 2–20 include autonomous and nonautonomous, linear-in-state and nonlinear, conservative and dissipative dynamics, rational singularity margins, square roots, transcendental expressions, spatial semidiscretization and network coupling. The exact atlas equations, initial conditions and provenance are pinned by the preceding packet's input manifest.

For each model let \(H\) be its frozen atlas step scale (1/16, except the sine-Gordon lattice's 1/32). All 44 cases are integrated to \(8H\) and \(32H\) with constant step \(H\) or \(H/2\), orders 8, 9, 12, 16, and binary significand precisions 24, 53, 113, 320. Add step \(H/4\) for orders 8 and 12 at precisions 113 and 320. Extend the first initial state in eight preselected models to \(128H\): Mathieu, point vortices, Shockley-RLC, continuous Newton, Rosenzweig–MacArthur, optical Bloch, coupled phases, sine-Gordon. Long runs use orders 8, 12, 16, steps \(H,H/2\), precisions 53, 113, 320. The 320-bit runs serve as high-precision same-grid controls, not a claim of exact arithmetic or a hardware format.

Reference trajectories use time-Taylor degrees 56 and 76 at 448 and 640 bits, respectively, on separate grids initially subdividing each \(H\) interval by 2 and 4. Refine both grids by factors two until all common checkpoints satisfy

\[
\frac{\|y_{\rm coarse}-y_{\rm fine}\|_2}{1+\|y_{\rm fine}\|_2}\le2^{-210}.
\]

Checkpoints occur every \(H\), so all step sizes have identical reporting times. Store the fine trajectory in exact MPFR-rational representation. The heuristic uncertainty diagnostic is 64 times the coarse/fine discrepancy plus \(2^{-400}(1+\|y_{\rm fine}\|_2)\). These are **convergence-checked references, not rigorous interval enclosures**. The prior packet independently checked each model's local reference with a separate Taylor evaluator.

Forty-two reference paths pass on the initial grid pair. The point-vortex problem requires 8/16 and 16/32 subdivisions per \(H\) for its second and first initial states, respectively. At the intermediate 8/16 grids the first-state reference passed only through checkpoint 98 of 128, despite neither integration reaching a guard. The extra refinement resolves all checkpoints; this is not evidence of a singularity or method failure. All attempts are retained in the compact reference file.

All 2,176 requested reference checkpoints resolve, and all 6,624 method-by-horizon rows complete without arithmetic/domain guards. There are 3,312 paired comparisons. The largest normalized heuristic reference floor is below \(2^{-216}\). Every endpoint and peak error is more than \(2^{137}\) times its corresponding endpoint or maximal checkpoint diagnostic floor.

## 2. State error and work

Each integrator starts from the same dyadic state. Evaluate increments by the streamed Hermite algebra or ordinary time-Taylor recurrence, respectively, and add the increment in the chosen working precision. Use round-to-nearest and broad MPFR exponents, with no fused operations. The time grid is evaluated from the exact dyadic initial time and step index; tableau constants are stored once at the working precision. We compare state trajectories, not isolated increments.

With reference state \(y_*(t)\) and computed state \(y(t)\), the state error at any common checkpoint is

\[
 E(t)\coloneqq\frac{\|y(t)-y_*(t)\|_2}{\|y_*(t)\|_2}.
\]

The endpoint score evaluates \(E\) at the horizon; the peak score is its maximum over the common checkpoints. Norms and logs are evaluated at the same high diagnostic precision for all working precisions. For two positive errors report \(log_2(E_{\rm Taylor}/E_{\rm Hermite})\); a positive value favors Hermite. The packet retains absolute endpoint error too. These are application-dependent diagnostics, not universal method measures. In particular differences of actual and 320-bit error magnitudes do not measure the signed roundoff error vector.

Count scalar additions/subtractions, products, division and negation, including final state updates. Count exp, sqrt and sin/cos (joint call) separately, with no arbitrary scalar-equivalent weight. The counters omit memory traffic, constant loads, compilation, adaptive step control and hardware timing. Twelve models use no nonrational primitive. For the other ten, the Hermite method's shorter endpoint jets require additional primitive base evaluations at the singleton/block clocks.

## 3. Observed global error

The following balanced comparisons use only the two common steps \(H,H/2\); the finer step grid is analyzed separately. Each short/medium-horizon cell contains 352 paired method errors (44 states, four orders, two steps); each long-horizon cell contains 48 (eight preselected states, three orders, two steps). Positive values are median bits of improvement; parentheses give strict endpoint wins.

| Horizon | Precision 24 | Precision 53 | Precision 113 | Precision 320 |
|---|---:|---:|---:|---:|
| \(8H\) | 0.000 (88/352) | 0.006 (177/352) | 5.833 (336/352) | 6.460 (348/352) |
| \(32H\) | 0.000 (110/352) | 0.012 (177/352) | 5.049 (336/352) | 5.224 (343/352) |
| \(128H\) | not tested | 0.000 (19/48) | 3.721 (38/48) | 4.238 (39/48) |

At 320 bits the peak-error wins are 348/352, 348/352 and 47/48, with median improvements 6.478, 6.391 and 5.486 bits. These are pooled matched design counts with equal model sampling at the two shorter horizons, not independent statistical trials or a representative population distribution.

The order-specific median endpoint improvements (320 bits) are:

| Order | \(8H\) | \(32H\) | \(128H\) |
|---:|---:|---:|---:|
| 8 | 2.584 | 2.338 | 0.713 |
| 9 | 6.335 | 5.008 | not tested |
| 12 | 6.546 | 6.227 | 4.238 |
| 16 | 9.649 | 9.176 | 6.956 |

At 53 bits the clear median preference at the short/medium horizons is restricted to orders 8 and 9, and the higher orders often produce identical rounded states. For example at \(8H\), order 12 Hermite's median total error at 53 bits is 22.5 bits above its own 320-bit error; no extra exact-order improvement can fix that arithmetic regime. This is not a decomposition into truncation and arithmetic errors, because both errors are magnitudes of vector differences.

The long horizon shows meaningful reversals. On Rosenzweig–MacArthur all six 320-bit endpoint comparisons favor Taylor (median Hermite loss about 2.18 bits), while all six peak comparisons favor Hermite. Point vortices have mixed endpoint rankings already at \(32H\), and their longer trajectories require the finer reference. These are reasons not to turn the aggregate advantage into a universal dominance claim.

The step refinements recover the expected orders: at the two broad horizons, the median log2 error reduction for halving the step differs from the formal order by at most 0.161 in each tested order/method, at 320 bits. The additional \(H/2\to H/4\) tests for orders 8 and 12 confirm the same rates. The long-horizon medians also stay close to the formal orders. Lower-precision rates can be lost when arithmetic dominates; all distributions are retained in the summary.

## 4. Work and error together

At the same order, step and horizon the median scalar-work ratios Hermite/Taylor over the broad cases are 0.803, 0.872, 0.815 and 0.817 for orders 8,9,12,16. The shorter local jets reduce convolution work. On models with analytic primitives, however, the number of calls is 4,3,4,4 times Taylor's, respectively. The extra primitive evaluations may matter far more than a few scalar operations; we do not assert an equal-cost or timing advantage.

For a separate finite-grid comparison, minimize endpoint error, scalar work, and primitive calls simultaneously, allowing all tested orders and steps for each fixed initial state/horizon/precision. No weights are introduced. At 320 bits, Hermite has at least one nondominated configuration on all 44 short- and medium-horizon workloads; Taylor remains on the front in 22 and 24 respectively, mainly because of the primitive-call tradeoff and finite-grid range. Of 440 configurations per method at each broad horizon, 267 and 262 Taylor configurations are dominated by some tested Hermite configuration; 58 and 65 are dominated in reverse. At 24 and 53 bits the comparisons are considerably more mixed. These are discrete finite-grid Pareto checks, not optimized frontiers, and they do not compare hardware speed.

## 5. Reproduction and limitations

Run `reproduce.sh` with Python, SymPy and gmpy2, after restoring the pinned analytic packet and its dependencies. Per-case checkpoints enable restart; publish only the aggregate trajectory and reference files, not the per-case duplicates. A full fresh replay from the initial pilot recovered the same 43 reference trajectories byte-for-byte and resolved the extra vortex horizon with additional refinement. The common 6,588 rows retained all scalar/primitive counts, with maximum absolute change below \(9\times10^{-8}\) in reported log2 errors after improving metric-evaluation precision. All final 6,624 rows and the stratified summary are contained here.

The results do not add ordinary RK stage bounds. They do not establish a new method-independent accuracy metric or claim general numerical superiority on arbitrary ODEs. The test suite is a frozen subset of prior application mechanisms, fixed step scales and two initial states, not a distribution of practical workloads. Error control, stiff stability, memory costs, arithmetic vector attribution, and independent wider application validation are separate research tasks.

The selected fresh replay also reproduces all reference data and all 324 trajectory rows for Mathieu's first state and the circadian model's second state exactly.
