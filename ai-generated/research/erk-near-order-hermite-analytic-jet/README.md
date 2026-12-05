# Streaming confluent Hermite integration on analytic nonpolynomial ODEs

**Findings.** The exact coalescent Hermite method can evaluate analytic right-hand sides directly by streaming their Taylor coefficients, including trigonometric, exponential, square-root and rational operations. This avoids unstable subtraction of nearly equal ordinary samples. On the frozen analytic panel, the streamed implementation takes only about 1.2–1.44 times the scalar arithmetic of the raw finite-parameter tableau, and its transcendental primitive calls occur only once per block rather than once per physical stage. Compared with a same-order Taylor integrator using the same derivative-access assumptions, its ideal nonlinear errors are markedly smaller in this panel, although there are more transcendental base evaluations.

This is a derivative/jet method, not an ordinary RK tableau with a free black-box RHS. It adds no ordinary stage-count result and no new distinct application equations to the census.

## 1. Analytic interpretation of the exact confluent method

The [polynomial Newton-algebra implementation](../erk-near-order-hermite-newton-implementation) proved the exact coordinate transport for polynomial right-hand sides. In the zero-parameter limit of the balanced Hermite families, each endpoint block is a local algebra \(\mathbb R[X]/(X^r)\) (or the corresponding block at the other endpoint), together with scalar interior factors. Real-analytic functions extend to this algebra by their finite Taylor expansions around the real constant coordinates. Division requires nonzero constant denominator, square-root uses the positive analytic branch, and all real constant stage states/times must lie in the domain of the analytic RHS.

The strict lower transformed matrix permits sequential coefficient evaluation. In the nonzero-parameter tableau, once the Newton coefficients of local physical stage values through index \(k\) are known, form the local polynomial \(Y_\varepsilon(z)\) from that prefix. It reproduces the stage values at the first \(k+1\) local clocks. The corresponding Newton RHS coefficient is the divided difference of
\[
                 g_\varepsilon(z)=f(t_n+h z,Y_\varepsilon(z))
\]
at those observed clocks. When they converge to a common local clock \(z_*\), the divided difference converges to \(g_0^{(k)}(z_*)/k!\). This follows from the integral formula for divided differences: the order-\(k\) divided difference is the integral of the \(k\)-th derivative over the barycentric simplex of its nodes, with simplex volume \(1/k!\). For a fixed compact set of base states inside the analytic domain and sufficiently small steps, induction in global stage order applies: earlier transformed coefficients converge, the current local polynomial then converges coefficientwise, analytic composition gives convergence of its derivatives on a neighborhood of the local nodes, and the integral formula gives convergence of the next coefficient. Singleton factors just evaluate the real function. Thus the finite ordinary maps converge to precisely the lifted analytic jet method.

At the limit the algebraic stage equation is
\[
      \widehat{\mathbf Y}=\mathbf1 y+h\widehat A\,\widehat{\mathbf K},
      \qquad\widehat{\mathbf K}=f_{\mathcal E}(\widehat{\mathbf Y}),
      \qquad \Delta y=h\widehat{\mathbf b}^T\widehat{\mathbf K}.
\]
For nonautonomous problems the time jet is \(t_n\mathbf1+h\widehat A\mathbf1\), equivalently augment by \(t'=1\). Taylor expansion in \(h\) at the constant initial state commutes with the finite local-algebra Taylor extension. The usual rooted-tree recursion follows, using multiplication in the commutative stage algebra. Since the exact Hermite limit has every formal order condition through \(p\), this derivative-based one-step map has local order \(p\) for analytic right-hand sides. Its scalar linear stability polynomial is necessarily
\[
                       P_p(z)=\sum_{j=0}^p z^j/j!,
\]
since the transformed matrix is nilpotent of size \(p\), and its first \(p\) chain weights have the exact targets. A standard order-\(p\) Taylor method has the identical polynomial. It is therefore an interesting nonlinear same-stability-polynomial comparator with the same derivative-access requirement.

This argument does not claim the lifted jet map is defined at a branch singularity, or stable for arbitrary large steps.

## 2. Streaming local coefficients rather than recalculating every prefix

A frozen arithmetic expression is a directed acyclic graph. At each local stage coordinate, append just the newly known coefficient of every input. Process operations in dependency order, computing only their coefficient of the current degree. Previously computed coefficients are kept.

For example if \(z=ab\), \(z=1/b\), and \(z=\exp(a)\), the coefficient recurrences (ordinary Taylor coefficients, not derivative values) are
\[
\begin{aligned}
 (ab)_k&=\sum_{j=0}^k a_jb_{k-j},\\
 (1/b)_0&=1/b_0,\qquad
 (1/b)_k=-\frac1{b_0}\sum_{j=1}^k b_j(1/b)_{k-j},\\
 (\exp a)_0&=\exp(a_0),\qquad
 (\exp a)_k=\frac1k\sum_{j=1}^k j a_j(\exp a)_{k-j}.
\end{aligned}
\]
General division uses the analogous quotient recurrence. Sine and cosine use their coupled derivative recurrences, and positive square-root uses the coefficients of its defining square. Hyperbolic functions are expanded using exponentials and division. Only degree zero of a transcendental operation requires the real primitive (sine/cosine counted jointly in this implementation). All higher coefficients use scalar arithmetic. The compiler accepts only the frozen mathematical expressions and a whitelist of these operations.

This yields precisely causal finite-algebra evaluation, avoiding repetition of previously evaluated coefficients. Scalar convolution work through a local block of length \(r\) is \(O(r^2)\) rather than the \(O(r^3)\) of independently recalculating each entire prefix. On compact domains where the analytic denominators and square-root base values stay away from zero, every operation is continuous with bounded local derivative in its real intermediate coordinates. By finite-sequence induction the absolute increment perturbation is \(O(u)\) for unit roundoff \(u\), at fixed order and bounded domain. This is not a uniform relative guarantee at equilibria or a bound independent of order.

### Polynomial streaming control

To isolate the reuse improvement, the exact same previously tested polynomial DAGs (not a different compiler) were run in this streaming implementation at the confluent limit. Seven literal rational executions match the previous algebra implementation exactly. All 240 high-precision workload/order comparisons agree to better than \(2^{-509}\) relative to their true increment norms. Median streaming scalar operation counts relative to the old recomputed-prefix method are 0.742,0.765,0.672,0.637,0.543 for p=7,8,9,12,16. Relative to the raw ordinary tableau they are 1.25,1.19,1.32,1.32,1.39. The streaming code includes two extra (unused in this already-augmented polynomial panel) time-coordinate operations per stage, retained in these counts.

## 3. Frozen analytic holdout and references

Use all 22 previously inventoried nonpolynomial analytic formulations in the [application atlas](../erk-accuracy-measures-application-atlas), covering structural mechanics, fluid dynamics, materials, chemical/thermal process modeling, circuits, computational optimization, stellar structure, ecology, abstract compartment mathematics, optics, economics, network dynamics, sine-Gordon spatial semidiscretization, physiology and biological clocks. The exact IDs and equations retain their upstream provenance. No new ODE mechanism is counted. The largest physical dimension here is 20.

For each model use its published dyadic initial state and a second dyadic state obtained by rounding a high-precision solution at time \(2H\) to eight binary significand bits, where \(H\) is that model's frozen atlas step scale. The second state is a nearby starting point, not asserted to be an exact continuation. At each state take steps \(H/2\) and \(H/16\), giving 88 cases. All initial conditions, times and steps are exactly representable at the tested precisions.

Reference flows for the nonpolynomial problems are **convergence checked, not rigorously certified interval enclosures**. Use streaming time-Taylor degrees 64,88,104 at 448,640,768 bits across successively one,two,four equal substeps (all cases pass without additional subdivisions). Worst absolute endpoint discrepancy for the coarse/fine pair is below \(2^{-254}\); the fine/finer pair below \(2^{-434}\). For each model's first/coarse workload an independent prior naive Taylor-jet implementation at degree 30 with substeps agrees to better than \(2^{-183}\). It uses a different expression evaluator and coefficient implementation. The reference uncertainty diagnostic is 64 times the larger successive refinement difference, plus a scale term of \(2^{-400}\); it is a heuristic uncertainty floor, not a theorem about the exact flow. All reported ideal and completed actual total-error scores lie above sixteen times their respective normalized floors.

Test target orders p=7,8,9,12,16 and MPFR binary precisions 11,24,53,113 with broad exponent bounds, separate round-to-nearest operations and no FMA. For finite ordinary/raw and sample-based Newton maps use parameters \(\varepsilon=2^{-8},2^{-24},2^{-48}\). For nonautonomous ordinary/sample maps the physical clock array is stored separately at the chosen precision; the intended exact clocks agree with \(A\mathbf1\). For the lifted limit the clock coordinates are the exact transformed row sums, simple dyadic coordinates. In addition to initial nonzero-denominator/positive-square-root analytic branch guards, every monitored scalar result is guarded above magnitude \(2^{1024}\) or if nonfinite. This is a broad-exponent precision experiment, not a hardware binary16/32/64/128 overflow study.

There are 1,760 direct limit steps, 10,560 ordinary/sample finite-parameter steps, and a further 1,760 same-order Taylor-control steps. All 2,640 high-precision intended finite maps (both representations) complete. Their 1,320 paired raw/sample equivalence comparisons agree to better than \(2^{-682}\) relative to the true increments. Limit intended maps are replayed at 512 and 640 bits. Stored representation maps at q=53,113 in the finite panel are separately replayed with 128 additional reference bits: 4,918 pass, 362 repeat their guard; the largest accepted scaled discrepancy is below \(2^{-682}\). All 1,760 stored limit maps are replayed, worst scaled discrepancy below \(2^{-634}\).

All errors are Euclidean increment differences normalized by the true increment norm, before final state addition. For the limit, ideal truncation, coefficient storage (rounded transformed tableau), arithmetic and total are separately retained. For the finite raw/sample maps the stored-map separation is retained at q=53,113; time clocks and representation constants are rounded independently too. The scalar arithmetic counters count actual additions, subtractions, products, quotients and negations. Analytic primitive calls (exp, sqrt, sin_cos) are counted separately, not assigned an arbitrary scalar-equivalent cost. Constant loads, memory traffic and hardware timing are omitted.

## 4. Convergence, arithmetic and work

Every one of the 1,760 direct analytic limit evaluations completes. Across orders and workloads its median log-base-two implemented-map differences are −10.60, −23.44, −52.35, −112.34 at q=11,24,53,113.

Of the 5,280 ordinary raw calculations, 4,296 complete and 984 fail (693 magnitude/nonfinite guards, 289 square-root branch guards, 2 zero denominators). Of the 5,280 Newton sample calculations, 4,965 complete and 315 fail (223 magnitude/nonfinite, 92 square-root branch guards). All high-precision intended maps were defined; these failures arise in the finite-precision representations. Some finite outputs are also grossly inaccurate.

| Target | Ideal limit truncation (median log2) | High finite map minus limit, k=8,24,48 (median log2) | Median scalar operations, limit/raw | Primitive calls, limit/raw when used |
|---:|---:|---|---:|---:|
| 7 | −56.76 | −25.70, −57.70, −105.76 | 1.260 | 3/7 |
| 8 | −63.71 | −33.25, −49.25, −73.25 | 1.197 | 4/8 |
| 9 | −74.76 | −26.40, −58.40, −106.40 | 1.342 | 3/9 |
| 12 | −98.24 | −33.46, −49.46, −73.46 | 1.352 | 4/12 |
| 16 | −129.64 | −33.57, −49.57, −73.57 | 1.443 | 4/16 |

The observed high-precision convergence rates on these small-step workloads resemble the finite-parameter residual scales (inverse powers two at odd target, one at even target); this is descriptive and does not assert the full fixed-step map has a universally quadratic parameter dependence.

At q=53, \(\varepsilon=2^{-48}\), none of the 440 raw calculations is within 1% normalized map difference of the limit, while 208 sample calculations are; guards count against these totals. All direct limit calculations succeed and have errors near the precision floor. Lower primitive-call ratios reflect the local series recurrences (one real primitive evaluation per block), not equivalent total costs: one sin_cos call may have a different hardware cost from a multiplication, and the evaluation must access the RHS expression.

## 5. Same-order Taylor comparison

The standard order-\(p\) Taylor method uses the same streaming expression tape, now for the complete time jet through order \(p\). It computes \(y_1,\ldots,y_p\) by \(y_{n+1}=h f_n/(n+1)\), where coefficients are in the normalized time variable, and returns their sum as an increment. Both methods assume access to the same analytic expression, rather than black-box samples. The five exact affine-control comparisons agree literally over the rationals by their common stability polynomial \(P_p\).

All 1,760 Taylor steps succeed. The following paired medians compare Hermite limit error divided by Taylor error on each of the 88 matching analytic workloads. Negative log2 ratios favor Hermite.

| Target | Hermite ideal better | Median log2 ideal error ratio | Median log2 total ratio at q=113 | Scalar work Hermite/Taylor | Primitive calls Hermite/Taylor when used |
|---:|---:|---:|---:|---:|---:|
| 7 | 88/88 | −3.80 | −3.80 | .878 | 3 |
| 8 | 82/88 | −3.05 | −3.05 | .802 | 4 |
| 9 | 88/88 | −6.44 | −6.44 | .871 | 3 |
| 12 | 88/88 | −7.12 | −6.04 | .815 | 4 |
| 16 | 88/88 | −9.67 | −0.78 | .817 | 4 |

Here the Hermite method's two shorter local endpoint jets reduce scalar convolution work compared with the one longer time-Taylor jet, but add real primitive evaluations at its other blocks. This is a scalar/transcendental trade-off, not a single work ratio. At q=53 both methods are often rounding-limited on this small-step grid; the large ideal improvement need not appear in total errors. At p16, q113 still limits both methods. These results apply to this frozen panel, not every analytic problem or every step size.

### What the intrinsic principal norms say

For a standard order-\(p\) Taylor step, every grade-\((p+1)\) tree coefficient is omitted, so its relative residual \(r_t=t!\,w_t-1\) is \(-1\). The exact Hermite-limit formal B-series is compared at p=7,8,9,12 by literal rational tree recursion (all lower orders checked as well). The unique tall residual is also \(-1\) because both share \(P_p\). The norms of the full principal residual vectors give these ratios relative to Taylor, without fitted weights. Conventional normalization uses \(r_t/(t!\sigma(t))\), with the usual rooted-tree symmetry \(\sigma(t)\).

| Target | Principal trees | Relative max | Relative L2 | Conventional L2 |
|---:|---:|---:|---:|---:|
| 7 | 115 | 1 | .2722 | .0472 |
| 8 | 286 | 8 | 1.6869 | .2735 |
| 9 | 719 | 1 | .1828 | .0140 |
| 12 | 12,486 | 8.2857 | .8436 | .0292 |

The relative maximum would miss the observed improvement (or rank Hermite worse at even targets); the conventional norm is more informative on this particular same-stability-polynomial comparison. The absolute relative residual is no larger than Taylor's on all principal trees at p7 and p9, 226/286 at p8 and 11,732/12,486 at p12. No principal residual in these panels is exactly zero. This is useful evidence that normalization and derivative-field geometry matter, not a universal replacement theorem for the existing ordinary-RK scorecard. The p16 complete principal tree census is not repeated.

All of these are derivative-based methods; do not silently add them to a survey of ordinary RK tableaux.

## 6. Reproduction and limitations

Run run_analytic.py for all analytic data (completed groups resume from checkpoints), replay_stored.py, stream_poly_check.py, taylor_control.py, profiles.py, and analyze_analytic.py with Python, gmpy2 and SymPy installed. The small cached cases.json.gz contains states, convergence-checked endpoints, uncertainties and independent reference receipts. The prior polynomial implementation packet, exact Hermite construction and application atlas are pinned in INPUTS.sha256. A fresh replay in a temporary directory can remove the result arrays and case cache to regenerate them.

This packet deals with benign smooth analytic local IVPs and derivative-capable expression evaluation. It does not implement direct finite-parameter analytic functional calculus in the ordinary Newton algebra, only the exact nilpotent limit and finite ordinary/sample comparisons. It does not verify interval flow enclosures for the nonpolynomial models or prove uniform long-time/adaptive performance. Branch singularities and nonsmooth functions are deliberately outside the analytic argument. No known ordinary ERK physical-stage minimum is altered.

The full replay of the stored case panel, extra-precision checks, polynomial reuse control, Taylor control, exact principal-tree comparisons and summaries passed checksum equality for all ten primary result files. The complete proof remains separate from the empirical convergence-checked flow references.
