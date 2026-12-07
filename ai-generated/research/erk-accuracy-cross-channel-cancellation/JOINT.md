# Joint predictive power of the RK accuracy scorecard

The previous scorecard revalidation gives separate predictive evidence for truncation, coefficient conversion and arithmetic, and the older factor analysis describes variation of empirical error profiles. Neither is the joint predictive power for the **same actual total error**. This packet directly evaluates that question on matched archived measurements.

**Main result.** In held-domain plus held-constructor-family comparisons of actual total error, the fixed three-proxy root-sum-square model has log-error-ratio skill .6700 for local increments and .6447 for accumulated final states. Calibrating only component scales on independent training groups raises this to approximately .755 locally and .713 globally. The full-tree order-condition sensitivity adds a modest local correction when routed specifically to the coefficient-conversion channel (.7547 to .7685), but not a transferable overall fourth predictor. Even the actual four observed component magnitudes give .9850/.9977 oracle RSS skill, so most remaining discrepancy is prediction of the channel magnitudes and their propagation, not only the geometric aggregation problem. These are finite-archive held-group comparative **log-ratio** results, not PCA fractions, not a universal coefficient of determination for arbitrary ODEs, and not an argument to replace separate scores by a fitted aggregate.

## 1. A common target and no-fit proxy definitions

Use the matched local and global error channels in [the preceding local report](README.md) and [global report](GLOBAL.md). For each same-context pair of same-order methods from different constructor families, let t and t' be their actual total error magnitudes (same physical RMS norm, same step and format). The observed target is the log2 ratio. Let p be ordinary order, h the actual step, q the binary significand precision, k the first failed format-specific order-condition grade. Put u=2^-q. The selected measures are the unscaled principal defect maximum D, the scaled known-format leading coefficient residual Dq, and the direct-Butcher small-step arithmetic energy K0. Define the three nominal magnitude proxies

\[
 \begin{aligned}
 T_*&\coloneqq h^{p+1}D,\\
 C_*&\coloneqq uh^kD_q,\\
 A_*&\coloneqq uhK_0.
 \end{aligned}\tag{1}
\]

These are positive measures proportional to natural asymptotic powers, not rigorous predictions of the actual problem-dependent magnitudes. Including k and h means comparisons across different leading leakage grades are no longer omitted. All step lengths come from the catalog rather than treating a step index/divisor as its numerical value. For an endpoint with N steps, the diagnostic nominal proxy multiplies each expression by N, a coherent-sum reference; this common factor cancels within same-context method ratios. Local and endpoint scales are fitted separately. In particular K0 is *not* a model for accumulated stored-state arithmetic and this scaling is not asserted as its true accumulation law.

The no-fit joint comparator uses \((T_*^2+C_*^2+A_*^2)^{1/2}\). Although the proxies' relative scales are arbitrary across different ODE geometries, (1) gives one fixed transparent reference; no extra fitted weights or test adjustments are selected. The observed input-conversion magnitude is retained as a fourth channel, not treated as intrinsic to the tableau. There is no input-conversion predictor in (1). Compare the true four-channel RSS oracle, three-channel oracle omitting input, and a clearly labeled augmentation of the calibrated proxies with the **observed** input-conversion magnitude. These are different information levels.

## 2. Held-group diagnostic calibration

For each component separately, fit its observed log magnitude minus the log proxy by a scalar mean on positive **training** cells. This is the minimizer of weighted squared log-amplitude error. We test one pooled intercept per channel and order-specific intercepts (falling back to the pooled intercept only if the order has no positive training cells). Then form the RSS of the three resulting positive magnitude estimates. No weights are directly fitted against the total-error target, and no test domain scale or input is used in the primary predictor.

A separate diagnostic considers the three log-proxy contrasts themselves as regressors of the observed total log ratio, with homogeneous nonnegative least squares. Compare the version with an additional log full-tree order-condition sensitivity Cp contrast. Nonnegativity expresses the intended monotone accuracy interpretation; no intercept is appropriate because reversing the pair reverses every log ratio. The replay checks the finite active-support solutions and their numerical first-order optimality conditions. This regression is not a physically structured switch between truncation and arithmetic dominance, and its empirical performance is correspondingly weaker.

A secondary conditional sensitivity diagnostic routes Cp only to the coefficient-conversion magnitude. After centering the coefficient log residual and log Cp within each held-in order, fit one common nonnegative slope from the equal-order weighted centered moments. This preserves the prior per-order intercept at zero slope, rather than selecting an arbitrary additional total-error weight. Test the same held-out total ratios against the preceding order-calibrated RSS.

All fits exclude the *entire* held application domain (and declared structural aliases), and the *entire* held constructor family. Test pairs lie in that held domain and involve that family. Repeat for a held source (rather than domain) plus held family. The same nested domain, subtype, structural group, model, order, family-pair and source balance is used inside held folds. Cell calibrations also nest formula beneath family. Aggregate equal held application groups, then their held families. Symmetric family directions repeat each underlying pair in two eligible folds; they are not independent extra samples.

For target log ratio y and prediction x, the reported skill is

\[
 1-\frac{\sum w(y-x)^2}{\sum wy^2}.\tag{2}
\]

Pair orientations can be symmetrically reversed, so the equal-error baseline has zero log ratio. This is an empirical measure of comparative variation explained under the fixed matched weighting, not a population variance estimate. Negative skill is worse than the equal-errors baseline. Rank concordance is reported separately, omitting observed equal reported magnitudes and giving half credit to tied predictions. All primary total magnitudes are positive; the local panel has 249 observed equal-magnitude pairs and global 938. These are exact equality of recorded numerical magnitudes, not independently proven equality of mathematical errors. The replay also checks whether log conversion spuriously creates a zero observed ratio for unequal magnitudes (none here).

## 3. Main joint results

The primary local-increment archive uses 18,765 matched cells on 15 previous formulations and 51 ordinary tableau catalog entries (66,660 distinct same-order/different-family comparisons, 235 held-domain+family folds, 47 held-source+family folds). The primary accumulated 8H endpoint archive uses 2,070 cells on ten previously studied formulations (7,050 comparisons, 145 domain+family and 29 source+family folds). Different tableaus, steps and formats are not independent ODE counts. This is the subset with all four matched channels available; independently aggregated broad medians cannot be substituted for it. No new ODE solves.

Held-domain plus constructor-family results, skill / rank, on the **same actual total-error comparisons**:

| Predictor | Local increment | Global stored state |
|---|---:|---:|
| Nominal three-proxy RSS, no fit | .66997/.74166 | .64467/.70510 |
| Pooled channel calibration, RSS | .75308/.74246 | .71329/.70080 |
| Order-calibrated channel RSS | .75472/.74591 | .70738/.69476 |
| Order-calibrated plus observed input (oracle augmentation) | .74904/.74578 | .70872/.69476 |
| Order-calibrated plus coefficient-routed Cp | .76845/.74698 | .70630/.69590 |
| Direct monotone three-log-predictor fit | .49306/.72013 | .23120/.67698 |
| Direct fit plus Cp | .49306/.72013 | .23120/.67698 |
| Oracle RSS of observed T,C,A (omit input) | .97867/.90017 | .99765/.96538 |
| Oracle RSS of all four actual magnitudes | .98503/.90018 | .99767/.96538 |

The held-source plus family results corroborate the broad magnitude conclusion: order-calibrated RSS local .71960/.74426, with coefficient-routed Cp .73383/.74579; global pooled RSS .72132/.69589. Order-specific scales sometimes need a pooled fallback when an entire higher-order repertoire is removed by a source holdout; none is needed in the primary domain folds. The corresponding pooled model is not sensitive to that fallback. On the exactly matched ten-model local subset (same starting state, methods, mesh and format as endpoint), pooled calibrated RSS skill/rank .75837/.76118, compared with global .71329/.70080. The difference is not solely a changing model composition.

The direct monotone fit assigns Cp coefficient zero in every primary domain+family fold; adding it removes no additional residual SSE. The physically routed coefficient correction has a positive training slope in all primary local folds (median .23386). It removes 5.60% of the remaining local total log-ratio SSE, or raises skill by 1.37 percentage points. Source+family residual reduction is 5.07%. But this is not general: local pairs where at least one cell is not polygon dominant deteriorate under this correction, and global endpoint residual SSE increases 0.37%. It does not warrant a new universal default column; conditioning remains a useful sensitivity warning and occasionally a conditional leakage refinement.

Input conversion is exactly zero in 7,407 native local and 1,224 global cells. It is the largest measured contribution for 16.57% of weighted local cells but none of the primary global cells. In the local input-largest-either pair subset, omitting its observed magnitude reduces the full oracle skill .94935 to .89173 while rank is essentially unchanged. Adding observed input to imperfectly predicted other magnitudes does not consistently improve their combined prediction. That does not make input conversion unimportant: it indicates the inadequacy of the other proxy scales and the predominantly problem/representation-specific nature of input error. It remains a separately observed channel.

### Precision and scope matter

For local order-calibrated RSS at q11, q24, q53, skill/rank respectively .83514/.70275, .77757/.70073, .71649/.83374. For global pooled calibration the corresponding results .46703/.62015, .47976/.63734, .78185/.85154. The pooled numbers are not transferable rankings in every precision regime. In the high-dimensional 2H endpoint panel, pooled skill .87918 but q11 skill −4.30268 and rank .57431, reflecting very small actual between-method roundoff ratios; q53 skill .91179 and rank .97321. This is a repeated horizon regime, not a new ODE sample.

The separate q113 memory controls are all polygon dominant. The intrinsic RSS is effectively just the truncation proxy there, giving held-domain+family local .68829/.80260 and global .73648/.81504, while the actual magnitude oracle is essentially exact. This confirms that even in a simple dominance regime a scalar principal truncation defect is not the full signed problem-conditioned error.

Material comparisons are easier: conditioning retrospectively on actual total error contrast at least two, local order-RSS rank .87437 (Cp-routed .87573) and global nominal RSS rank .92613. These are descriptive target-conditioned subsets, not a performance guarantee. The whole sample still has substantial near-tie and cancellation ambiguity.

## 4. Sharp geometric oracle from component magnitudes

Let M be the largest of the four actual component norms and S the sum of the other three. By the [sharp polygon inequalities](THEORY.md), for any compatible Euclidean directions the true total norm lies in

\[
 [\max(0,M-S),M+S].\tag{3}
\]

If M>S, this interval is strictly positive. The unique minimax predictor under absolute natural-log loss is

\[
 \sqrt{(M-S)(M+S)}.\tag{4}
\]

Indeed the largest log loss occurs at an interval endpoint, so the optimum puts its logarithm halfway between the endpoint logarithms. Its exact worst loss is

\[
 \frac12\log\frac{M+S}{M-S}=\operatorname{atanh}(S/M).\tag{5}
\]

Both extreme totals are achievable with the given magnitudes in a plane. If M=S=0, all components and the total vanish exactly, so the log target is undefined. If 0<M<=S, totals can approach zero or attain zero with the same magnitudes; no finite worst-case absolute log error bound exists in the unrestricted Euclidean direction class. For a pair of methods with positive lower endpoints, the log ratio interval is obtained by dividing the first interval by the second; the minimax centers divide and their two worst-log halfwidths add. This is a sharp information bound without an arbitrary dominance threshold. It is not another intrinsic descriptor, nor an assertion that the actual directions independently realize every extreme.

The replay verifies the geometric log bound for actual measured cells with M>S and for pairs where both such inequalities hold, with numerical tolerance for reported magnitudes. In the primary local panel 92.28% of weighted cells satisfy M>S (53,759 of 66,660 underlying method pairs have both positive polygon lower bounds); in global 99.68% (6,974 of 7,050 pairs). Median S/M is .3500 local and .06685 global. Among cells for which the worst-log bound is finite, its median is .41857 bits local and .09521 bits global; 90th percentiles 1.80480 and .46240 bits. Use natural logarithms for (5), divide by log 2 for these displayed base-2 magnitudes.

On the common both-polygon-dominant held-domain+family subset:

| Predictor | Local skill/rank | Global skill/rank |
|---|---:|---:|
| Order-calibrated three-proxy RSS | .77117/.76162 | .70921/.69467 |
| Actual four-magnitude RSS oracle | .98876/.91238 | .99776/.96559 |
| Sharp log minimax oracle (4) | .94685/.84299 | .98411/.94417 |

Worst-case minimax under arbitrary directions does not optimize average empirical squared log error in the observed direction distribution; the ordinary RSS oracle is empirically better here. In the 12,901 local pairs where at least one polygon lower bound is zero, order-calibrated intrinsic RSS skill falls to .46492, versus actual four-magnitude RSS .95412, and the conditional Cp variant worsens to .42394. This is distinct from the simpler factor-two balanced subset. The endpoint complement contains only 76 pairs and should not support broad conclusions.

The oracle ladder makes the remaining gap concrete: the actual signed total can be poorly determined by component magnitudes alone in crossover cases, but even where geometry is nearly oracle-resolved, the intrinsic proxies do not perfectly predict the component magnitudes. Solving the latter needs more information about elementary differential geometry, finite coefficient representation, arithmetic implementation and propagation, not another arbitrary aggregate coefficient.

## 5. Replay and scope

Run `bash reproduce-joint.sh /path/to/RKResearch/ai-generated/research`. [JOINT-DESIGN.md](JOINT-DESIGN.md) freezes the primary and secondary diagnostics. The script imports the separately replayed local and global cross-channel cores, pins their exact sources/expected receipts and the actual catalogs/archives, and records all order/format, group and dominance results, training supports, zero/tie counts, and slope diagnostics in a derived receipt. Only its compact expected checksum is stored. Python 3.12/NumPy 2.3.5, one BLAS thread; no new ODE solve, hardware benchmark or application count. The held-out scalar calibration is a measured predictive experiment, not a Lean theorem or a recommended fitted accuracy metric.
