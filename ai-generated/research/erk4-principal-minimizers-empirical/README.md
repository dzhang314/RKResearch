# Do the six exact ERK4(4) residual-norm optima improve real computations?

**Conclusion.** The six exact optimizers of the conventional and relative grade-five residual norms do not give a uniformly more accurate four-stage fourth-order method. They share precisely the stability polynomial of classical RK4 and the 3/8 rule, so this is a controlled test of nonlinear truncation and arithmetic rather than linear absolute stability. On 48 previously used structural-atlas ODE formulations, all six optima improve the equal-model geometric mean of local truncation error compared with classical RK4, but the 3/8 rule is marginally better than every optimum on that aggregation. Most differences are small; the best method changes markedly with the ODE. The six static scalar/lexicographic norms predict actual within-model rank only slightly above chance in this intentionally narrow same-order/same-stage/same-polynomial panel. Signed elementary-differential contraction predicts local accuracy very well, but is problem dependent. Long trajectories and quadratic invariant drift exhibit different rankings.

No new applications or mechanisms are counted in this packet. We reuse the existing atlas and independently validated trajectory references. All coefficients for the six optimizers are derived from their exact algebraic definitions, not from printed floating-point tableaux.

## 1. Certified high-precision coefficient generation

The underlying exact optimizers are given by the earlier unscaled-relative and conventional-norm certificates. Their two clocks are listed here only for orientation.

| Method | \(c_2\) | \(c_3\) |
|--|--:|--:|
| Classical RK4 | .5 | .5 |
| 3/8 rule | .333333333333 | .666666666667 |
| Relative lexicographic optimum | .358686781802 | .634559856426 |
| Relative L1 optimum | .399522914753 | .6 |
| Relative L2 optimum | .376926555784 | .591147566462 |
| Conventional lexicographic optimum | .350095966679 | .583866822863 |
| Conventional L1 optimum | .371615106011 | .6 |
| Conventional L2 optimum | .357739385904 | .591489553794 |

The generator uses exact rational bisection for all four univariate roots (two quartics and two quintics). For both bivariate L2 optima, it computes a high-precision stationary point and then verifies at a rational center that the exact gradient norm is below \(2^{-500}\). The relative L2 proof established a Hessian lower bound \(I\) on a certified localization rectangle. The same quantitative bound is independently verified here for the conventional L2 objective on its entire previously certified rectangle: multiply the Hessian minus \(I\) by its positive fourth-power denominator and check positivity of both principal minors by exact Bernstein coefficients. Strong convexity bounds the distance from each rational center to the true stationary point by its gradient norm.

Rational interval arithmetic propagates the clock enclosures through the exact tableau reconstruction formulas. Every algebraic coefficient lies in an interval of width below \(2^{-480}\). For each of the six optima, substitute the rational clock midpoints into the reconstruction formulas rather than independently rounding entries. The resulting rational tableau satisfies all eight rooted-tree order conditions **exactly**. More importantly, direct binary nearest-even rounding of the lower and upper endpoints of every certified coefficient interval agrees with rounding that rational tableau at each of 11, 24, 53, 192, 256, 352 and 384 significand bits. Thus the binary coefficient arrays used in the experiments are exactly the arrays obtained by rounding the true algebraic optima. Both independent high-precision arithmetic replays use those certified arrays. A separate author's forced-diffusion experiment independently checked the same six 11/24/53-bit arrays; its results are elsewhere, not counted again here.

The generated tables.json contains rational clock enclosures, reconstructed exact rational tableaux, all relative and conventional grade-five residuals, and the explicit rooted-tree enumeration. It can be regenerated rather than copied into later packets.

## 2. Local exact-arithmetic comparison

The previous structural atlas contains 50 formulations, including two deliberate structural/coordinate aliases. Exclude those aliases and retain 48 distinct prior formulations. For each formulation, use the original initial state and its previously saved independently computed flow state (at twice the base step). Use the original base step and half that step. Thus there are 192 paired local cells, each with all eight methods, giving 1,536 high-precision increment errors. These include nonlinear mechanics, materials, thermal and circuit models, benign biological/ecological equations, optimization and matrix flows, economic models, dispersive waves and semidiscretized transport. No new source count is asserted.

For each cell, use the earlier independent MPFR Taylor reference procedure with changes of both Taylor degree and substeps; check the reference against DOP853. The largest refinement discrepancy is \(2.37\cdot10^{-31}\), largest DOP853 discrepancy \(1.96\cdot10^{-15}\). Direct Butcher reference arithmetic uses 352 bits and is independently replayed at 256 bits. The largest normalized difference between those two computations is \(1.72\cdot10^{-78}\). No local truncation result is at the reference floor. The reference agreement is numerical validation, not a validated analytic enclosure of the flow.

For each method and model, average the logarithmic error ratios relative to classical RK4 over the two states and two meshes. Then summarize those model-level ratios, so neither extra states nor smaller step meshes count as independent applications.

| Method | Geometric mean ratio (equal model) | Geometric mean ratio (equal domain) | Median model ratio | Best models, 47 informative |
|--|--:|--:|--:|--:|
| Classical RK4 | 1.0000 | 1.0000 | 1.0000 | 14 |
| 3/8 | **.8791** | **.8004** | .9881 | 13 |
| Relative lex | .8845 | .8209 | .9918 | 1 |
| Relative L1 | .9135 | .8767 | .9957 | 2 |
| Relative L2 | .9151 | .8893 | .9916 | 0 |
| Conventional lex | .9150 | .8927 | .9905 | **16** |
| Conventional L1 | .9094 | .8787 | .9902 | 0 |
| Conventional L2 | .9120 | .8869 | .9918 | 1 |

The remaining model is a constant-coefficient affine moment equation: its exact step is the same for all methods, as predicted by their common stability polynomial. We treat this as a tie rather than a winner for any method. Equal-domain aggregation weights the average within each prior domain equally; it is not an estimate of real-world workload frequency. The modest difference between the two leading geometric means is not a universal superiority claim or a statistical confidence statement.

Several individual ratios are much larger or smaller than their median: the 3/8 rule gives .092 times classical's local error in the point-vortex example and .226 in the Lane--Emden example, but 1.46 times in Mathieu's equation and 1.50 in the extrinsic spherical pendulum. The conventional lexicographic optimum improves the local resource-consumer example to .484 but increases the FPUT example to 1.60. These signed, model-specific differences cannot be recovered from one unsigned residual norm.

### Principal error geometry

For each prior state, independently evaluate the nine order-five elementary differentials (augment the clock for nonautonomous problems). The sum of elementary differentials weighted by \(1/(t!\sigma(t))\) agrees with the independent exact-flow Taylor coefficient; the maximum normalized discrepancy is \(9.59\cdot10^{-15}\) in double-precision derivative evaluation. Given the conventional signed residual coefficients
\[
 e_t\coloneqq
 \frac{\mathbf b^{\mathsf T}\!\boldsymbol\Phi_t(A)-1/t!}{\sigma(t)},
\]
the principal local prediction is \(h^5\|\sum_t e_t F_t\|_2/\sqrt{\dim}\). This is a signed contraction with the actual field derivatives, not another intrinsic scalar score.

For each mesh, compare all informative method pairs within the same model/state. Ignore only high-precision ties (relative error difference at most \(10^{-9}\)) and count a tied predictor as half correct. Average pair concordance equally over models; there are 2,632 informative paired comparisons per mesh.

| Predictor | Coarse | Fine |
|--|--:|--:|
| Relative lex | .5285 | .5247 |
| Relative L1 | .5361 | .5308 |
| Relative L2 | .5452 | .5331 |
| Conventional lex | .5414 | .5338 |
| Conventional L1 | .5384 | .5315 |
| Conventional L2 | .5429 | .5323 |
| Actual signed principal contraction | **.9711** | **.9863** |

The median over models of each model's median absolute base-two log prediction/actual ratio is .03094 coarse, .01660 fine for the signed principal contraction. This is consistent with the leading-term error converging to the actual local truncation error as the step shrinks. The scalar norms characterize the tableau's residual magnitudes correctly, but much of the real comparison depends on directions and cancellations, even at fixed order, stage count and stability polynomial.

## 3. Longer prior trajectory comparisons

Use the already validated prior high-order trajectory reference cache at its existing initial states, step sizes and short/long horizons. Exclude the deliberately unresolved earlier stress/coarse grids and the population-transmission/unit replicate from this calibration. The resulting 17 regimes are nested in 10 underlying benign mathematical/physical RHS models (two different orbits or spatial resolutions remain repetitions, not new applications). This is not a new benchmark count, nor should these ten be added to the 48 as a new coverage claim. There are 544 high-precision method/regime/mesh/horizon cells; all three low-precision replays finish, with no failures. Reference-cache identities are recorded separately; the original references had independent mesh/degree checks and DOP853 validation. The direct solver is also replayed independently at 352 and 256 bits.

For each underlying model, average log error ratios over its regimes and meshes before averaging models. The distinction between final and maximum error on a fixed trajectory is material.

| Method | Short endpoint ratio | Long endpoint ratio | Long peak ratio |
|--|--:|--:|--:|
| Classical RK4 | 1 | **1** | 1 |
| 3/8 | .741 | 1.073 | .941 |
| Relative lex | .703 | 1.074 | .946 |
| Relative L1 | .819 | 1.072 | .963 |
| Relative L2 | .712 | 1.041 | .926 |
| Conventional lex | .689 | 1.018 | **.893** |
| Conventional L1 | .718 | 1.048 | .929 |
| Conventional L2 | **.631** | 1.030 | .906 |

These are geometric means of ratios to classical RK4. At the short endpoint the 3/8 rule wins five of nine informative model families; the conventional L2 optimum has the best geometric mean, driven by larger improvements on a few models. At the long endpoint, classical wins four and 3/8 wins five; classical has the best overall geometric mean. In the periodically modulated growth example, classical's long endpoint error is smaller than the other methods by factors 3.33--6.02, whereas 3/8 reduces the forced Riccati and resolved HIRES endpoint errors to .355 and .627 respectively. This is not contradicted by the local ranking: integration can amplify directions or cancel them.

To check that geometric explanation, reuse the previous variational-flow principal-error operator on the 11 available polynomial/affine regimes nested in six underlying models. Independently change interpolation order, quadrature degree and tolerance in evaluating
\[
 h^4\int_0^T
 \Psi(T,t)\sum_{|r|=5}e_r F_r(y(t))\,dt.
\]
The largest operator relative replay discrepancy is \(3.79\cdot10^{-7}\). The affine cascade is tied; in the five informative models the global signed principal prediction ranks actual endpoints .721 coarse and .834 fine, compared with the near-chance static norms. The median model absolute log2 amplitude discrepancy drops from .868 to .186. Unlike the local prediction, finite-step global and stiff effects are already substantial; the convergence study does not turn the leading global coefficient into an exact finite-step error.

## 4. Accuracy of quadratic invariants is a different direction

Use the seven prior atlas equations with globally conserved quadratic first integrals, already symbolically verified in the geometric-invariants packet. Normalize each invariant shift by its nonzero initial invariant magnitude, take the RMS over invariants within a model, and compare the geometric mean ratio at the two fine-step local states. The sphere-only Rayleigh-gradient constraint is kept separate, not pooled with global first integrals.

| Method | Quadratic invariant drift ratio to classical |
|--|--:|
| Classical | 1 |
| 3/8 | .976 |
| Relative lex | .725 |
| Relative L1 | .894 |
| Relative L2 | .768 |
| Conventional lex | .828 |
| Conventional L1 | **.719** |
| Conventional L2 | .821 |

The conventional lex optimum wins four of the seven models, while the conventional L1 optimum has the smallest geometric mean. The exact leading quadratic-pair defect \(w(u)w(v)-w(u\triangleleft v)-w(v\triangleleft u)\), with the conventional symmetry normalization, has no terms below total grade five. Its grade-five Frobenius and maximum norms both give rank concordance .724 on these seven fine-step models, versus conventional tree L2 .719 and relative tree L2 .658. These are small, target-specific calibrations, not general-purpose score improvements. On the longer prior Kepler and rigid-body trajectories, classical instead gives the lowest combined endpoint invariant-drift ratio. Local and transported invariant drift must be distinguished.

## 5. Coefficient quantization and arithmetic

At each atlas cell, separately round the coefficient array to 11, 24 or 53 bits (already certified to round the true algebraic tableau identically). Compare the exact high-precision computation with that stored tableau to the high-precision original. Independently round the starting state, evaluate that same reference step, and finally replay all Butcher arithmetic and RHS at the chosen low precision. This four-part telescope separates truncation, coefficient quantization, initial-state quantization and arithmetic. Differences telescope as vectors, not necessarily as squared norms.

The initial-state and arithmetic errors here are realized paired errors at two states, not phase-ensemble expectations. The previous arithmetic energy and mantissa studies treat expected errors separately. Simple direct-Butcher output/step energy and weight norms rank realized local arithmetic errors only .496--.525 for this panel of eight similarly conditioned methods. The coefficient consistency residual \(2^q|\sum_i\widehat b_i-1|\) ranks coefficient-only increment error .839, .839, .857 at 11, 24, 53 bits. This is distinct from truncation score rankings.

The actual total increment errors give the following geometric mean ratios:

| Method | 11 bits | 24 bits | 53 bits |
|--|--:|--:|--:|
| Classical | 1 | 1 | 1 |
| 3/8 | .900 | **.949** | **.879** |
| Relative lex | .959 | .988 | .884 |
| Relative L1 | **.862** | 1.018 | .914 |
| Relative L2 | .896 | .978 | .915 |
| Conventional lex | .944 | 1.018 | .915 |
| Conventional L1 | .905 | .974 | .909 |
| Conventional L2 | .886 | 1.011 | .912 |

At 53 bits truncation dominates these local tests. At 11 and 24 bits coefficient and arithmetic choices can change the ranking. On the old long trajectories, the relative L1 and conventional L2 methods perform well at 11 bits (.587 and .619 endpoint total error ratio), but classical has the best geometric mean at 24 and 53 bits. This is a finite fixed-precision task-specific comparison, not an optimized low-precision scheme recommendation.

## 6. Interpretation and reproduction

Residual norms are elegant algebraic specifications, and their exact optimizers are mathematically useful controls. But all eight methods share the same linear stability region. None is universally more accurate, whether measured by local increment, global endpoint, peak error, invariant drift, or finite-precision error. The near-chance rank performance of norms in this deliberately similar panel should not be extrapolated to broad unrelated tableaux, where severe coefficient cancellations and residual magnitudes matter greatly. The signed principal residual vector and its pairing with actual field derivatives explain these differences; a scalar cannot preserve all directions.

Reproduction uses Python, SymPy, gmpy2, NumPy and SciPy, plus the existing prior validated scripts and data. The exact root enclosures/coefficients are generated before any numerical solver runs. Environment variables can point to published packet directories instead of the original lane paths:

- RK_RELATIVE_OPTIMA: the earlier relative optimum certificate directory containing exact_norms.py.
- RK_ATLAS: prior atlas directory containing local.py, jet.py, catalog.json, states.json.
- RK_COVERAGE: prior coverage packet containing multijet.py.
- RK_TRAJECTORY: the earlier tables.py/problems.py/trajectory.py and validated cache directory.
- RK_GLOBAL_GEOMETRY: the earlier global_jet.py packet.

    python optima.py > optima.txt
    python local_compare.py --workers 3 > local.txt
    python summarize.py > local-summary.txt
    python trajectory_compare.py --workers 3 > trajectory.txt
    python trajectory_summary.py > trajectory-summary.txt
    python geometry_scores.py > geometry-scores.txt
    python global_predict.py > global-predict.txt

Source hashes and reference-cache hashes are supplied. Larger generated tables/result JSON can be replayed; compact selected-ratios.json preserves the high-precision model-level comparisons. Every precision/score/trajectory result is a numerical experiment except the coefficient enclosure and rounding certificates; no new Lean or certified flow error proofs are asserted.
