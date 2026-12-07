# Signed discrete propagation and the remaining RK accuracy-scorecard gap

## Conclusion

The two previous broad/later holdout rounds support a stable small **intrinsic** scorecard: one generic principal rooted-tree defect magnitude (unscaled max as the default, conventional norm as an alternative), its linear specialization, an exact format-specific leading coefficient-conversion defect, and one explicitly conditional arithmetic execution energy. The three error mechanisms should remain separate. Their predictive strengths are not interchangeable.

There is a substantial improvement available in *problem-conditioned* endpoint prediction, without adding a fitted tableau score. On five existing certified true paths, transporting signed local truncation and coefficient-conversion vectors and the input conversion, and using an explicit independent-noise covariance model for arithmetic, raises held-domain-and-family comparative total log-ratio skill to **0.904**. The corresponding no-fit intrinsic comparison on the identical cells is 0.578. Replacing the predicted arithmetic magnitude by its actual observed value raises skill further to 0.995 and rank concordance from 0.725 to 0.966. This isolates arithmetic, rather than another unsigned truncation norm, as the largest remaining gap on these paths.

The arithmetic covariance improvement itself is **not a transferable new score**. A second-source study that freezes the same covariance at the initial state has held-domain-and-family arithmetic magnitude skill 0.565 on the memory/electrodiffusion data but only 0.049 on high-dimensional data, and replacing only the arithmetic component worsens joint held-source skill. For nonnegative output weights, neither covariance variant reliably ranks realized arithmetic errors. We therefore retain the separate intrinsic measures and their existing caveats, instead of changing the default scorecard.

## 1. Design, data and estimand

This is an archived analysis, not a new set of numerical ODE solves. The [frozen design](DESIGN.md) uses the [memory/electrodiffusion holdout](../erk-accuracy-memory-electrodiffusion-holdout/) fixed-step global endpoints, with five genuinely distinct previously tested formulations:

- nonlinear generalized Langevin memory drift;
- smooth-branch nonautonomous hysteretic mechanics;
- moving-mesh equidistribution;
- periodic ionic electrodiffusion;
- nonlocal aggregation gradient flow.

For the same exact initial state and horizon \(T=8H\), the earlier [signed adaptive cost study](../erk-accuracy-signed-adaptive-cost/) retained 65 certified true-flow nodes. They contain the start, end and every injection node of both original fixed-step grids (8 and 16 steps). All model-source pins, times, initial states, positive-domain guards and final-path/reference interval overlaps are checked. Reuse 51 distinct ordinary formula entries of orders 4–12 in 22 conservative constructor families; the exact QD4/classical RK4 alias is counted once. There are 2,040 complete endpoint observations (510 distinct model/method/grid combinations in four formats); 1,530 observations and 5,580 same-order between-family pairs in the primary q11/24/53 analysis, with q113 kept separate. The target is as before the physical RMS endpoint error, including all actual channels. Initial-state conversion is not silently merged into arithmetic.

The secondary [initial covariance design](INITIAL-DESIGN.md) retains these same 1,530 common-format observations and the independently sourced 540 matching 8H endpoint observations on five high-dimensional formulations and 18 published formulas. This is the identical 2,070-cell, 7,050-pair ten-formulation total-error archive used by the preceding joint scorecard comparison. The high-dimensional reference receipts do not retain all certified path centers, so we do not reconstruct a trajectory for that source. It tests the inexpensive initial-state covariance ablation, **not** an independent full signed-path replay. Its 18 formulas' order, principal norm, format leading grade/magnitude and three arithmetic energies match the common catalogue.

For each pair of different constructor families at the same order, model, mesh and format, use the comparative log-ratio skill
\[
  1-\frac{\left\langle
       [\log_2(E_a/E_b)-\log_2(P_a/P_b)]^2
      \right\rangle}
      {\left\langle[\log_2(E_a/E_b)]^2\right\rangle}.
 \tag{1}
\]
The baseline predicts equal positive error magnitudes. Pair rank concordance is reported separately, with half credit for predictor ties and actual ties excluded. There is no log floor. Nested weighting is equal by domain, subtype, structural formulation, order and unordered constructor pair, with repeated formula/grid/precision rows nested at the leaf. Exact truncation is counted just once across precision copies. The double held-domain+family and held-source+family analyses exclude the entire held application group and entire held constructor family from any calibration. The symmetric pair orientations in different folds do not constitute independent trials. No-fit predictions use neither measured endpoint errors nor fitted weights. The calibrated alternatives fit only the corresponding individual channel log-scale on training cells, never the total; order-specific missing support falls back to pooled calibration. All comparisons below in a table use the same weighting, including the no-fit baseline.

These are finite-archive comparative error-ratio statistics, **not PCA fractions**, not estimates of population explained variance and not necessarily predictive of an absolute error on an unrelated ODE.

## 2. Predictors and verification

The [mathematical argument](THEORY.md) derives the discrete signed linearized recurrence for the independently advanced intended, stored-coefficient and stored-input trajectories. It also derives the covariance transport for independent zero-mean local arithmetic and gives a deterministic rounding counterexample. We keep the exact meaning of the observed channels; this is different from an exact-flow telescope that attributes defects at **actual native trajectory states**.

For the intended one-step defect at each frozen true state, compute the tree-free formal series through the first, first two or first four unpaid grades, denoted T1, T2 and T4. For coefficient conversion compute the signed difference of the *stored and intended method series* through grade three (C3) or six (C6), not stored minus exact flow. The latter distinction preserves cancellation of the intended truncation term even after grade \(p\). There are 4,080 intended-node series and 16,320 stored-node series. The flint interval series use exact rational or certified algebraic coefficient boxes and the certified true-state enclosures. All 193,776 paid lower-grade component checks contain zero, consistent with the prior exact tableau verification. The archived initial-node principal, two-grade and signed-leakage-three magnitudes are replayed at their original steps with machine-relative agreement. The local coefficient-ball widths are negligible relative to the signed magnitudes, and every propagated vector used in the comparison is resolved at the fixed numerical transition (largest relative propagated displayed ball radius \(1.39\times10^{-47}\)).

Use the exact field's Taylor coefficient recurrence to form degree-16 numerical variational transitions over each original step. Compose them backwards to the common endpoint. Degree eight and an independent RK4 integration of the linear variational equation at the frozen true-path samples give numerical refinement checks. Across the resulting transported predictions the largest relative discrepancy between transition depths 8/16 is \(2.98\times10^{-8}\), and between degree 16 and fixed-node RK4 is \(4.24\times10^{-6}\). Degree-16 true-flow Taylor evaluations agree with the archived next-node centers at the displayed floating precision. This is independent numerical refinement, not certification of the full exact global linearized remainder. In particular the low-q storage perturbation can itself change the trajectory appreciably.

For arithmetic, the chosen **conditional** small-step covariance explicitly includes the final-state addition, as well as the existing three squared direct-Butcher operation energies and nonautonomous stage-time additions. Equation (10) of the mathematical argument specifies the model and its assumptions. Propagate the covariance by the same numerical variational transitions. The no-fit total predictor uses the root of the squared norm of the signed deterministic sum plus the trace of that covariance, all normalized by dimension. A comparator replaces the signed sum by separate squared norms. The observed-magnitude RSS is an oracle diagnostic, not a usable predictor; replacing only arithmetic by its observed magnitude is also explicitly an oracle ablation.

The intrinsic comparator uses the prior fixed three proxies:
\[
 \begin{aligned}
 &N h^{p+1}D_\infty,\\
 &N u h^{k_q}D_q,\\
 &N u h K_0(q).
 \end{aligned}\tag{2}
\]
Here the factor \(N\) is merely the prior common accumulation heuristic, not a theorem asserting linear growth of every arithmetic realization. Keeping the deterministic T/C predictions but replacing arithmetic by the calibrated intrinsic proxy provides another diagnostic ablation.

## 3. Deterministic channels

Same held-domain+family weighting on the 5-model memory panel (110 folds):

| Truncation predictor | Comparative log-ratio skill | Rank concordance |
|---|---:|---:|
| Intrinsic unscaled max | .736483 | .815044 |
| Signed principal grade, transported | .649305 | .951433 |
| Signed two grades, transported | .994773 | .999148 |
| Signed four grades, transported | **.999999433** | **1.000000** |
| Four grades, initial norm times N | .985102 | .968704 |
| Four grades, sum of transported norms | .998550 | .998043 |
| Four grades, RSS of transported norms | .997558 | .995928 |

The high accuracy of T4 is not evidence for a fifth intrinsic score. The finite-step, signed problem contractions carry information missing from any magnitude-only tableau norm. A single principal grade is insufficient even after its direction is known: some leading contractions nearly cancel. The older [independent global principal-error panel](../erk-accuracy-measures-global-principal-error/) also found significant fine-grid signed-propagation rank improvements on a different earlier p5–8 model collection; it tested only the leading ideal-arithmetic truncation channel, not native total error.

A particularly clean held example is Tsitouras9 on the nonlocal aggregation gradient flow, original eight-step grid. The sum of norms of its transported local T4 vectors is \(8.68738\times10^{-23}\). Their signed sum instead has RMS \(2.92289\times10^{-23}\), against measured global exact-arithmetic error \(2.92285\times10^{-23}\). Discarding signs would overestimate this error almost threefold. The sign correction matters across the trajectory, not just across elementary differentials at one node.

| Coefficient predictor | Comparative log-ratio skill | Rank concordance |
|---|---:|---:|
| Intrinsic format-specific grade/magnitude | .922536 | .917056 |
| C3 signed propagation | .994363 | 1.000000 |
| C6 signed propagation | **.994675** | **1.000000** |
| C6 initial norm times N | .964357 | .975447 |
| C6 sum of transported norms | .994676 | 1.000000 |

Unlike truncation, the signed and unsigned transported coefficient-conversion magnitudes nearly coincide in this sample: C6 signed/sum-of-norms ratio is at least .993448. This is consistent with leading consistency leakage on autonomous fields. The weak cancellation observed here is not a general mathematical bound.

The 408 nonzero input-conversion cells are all moving mesh; all other 1,632 cells have exactly zero input conversion. Propagating the actual known initial conversion gives weighted mean absolute log2 magnitude error .00276, median predicted/observed almost exactly one, and a largest ratio of 1.307. It reproduces every exact zero. No measured input-conversion magnitude is used as a prediction.

Dropping any whole domain leaves T4 skill at least .99999959 and C6 at least .99242 on the fixed nested estimator; dropping any constructor family leaves T4 at least .99999950 and C6 at least .98613. Excluding the declared exactly reconstructed nearby published family members retains held T4 skill .99999944 and C6 .99465. These are robustness checks within one source, not independent datasets.

### Consistency leakage has a particularly simple meaning

The autonomous consistency defect \(\delta=\sum_i\widehat b_i-1\) is a time drift in the vanishing-step limit: the stored method converges to \(\varphi_{(1+\delta)T}\), not \(\varphi_T\). Its leading signed global defect is \(\delta T\,\mathbf f(\mathbf x(T))\); see the proof in THEORY.md. Thus the first coefficient score already has direct explanatory content. No additional sensitivity scalar is needed to obtain that special case.

Over the three autonomous memory formulations and only nonzero grade-one leakage, the endpoint-only approximation \(T|\delta|\|\mathbf f(\mathbf x(T))\|_{\rm RMS}\) has predicted/observed median .962–.994 across the two grids and four formats. On the fine q53 grid the weighted mean absolute log2 error is .359, versus \(7.08\times10^{-8}\) for full signed C6 propagation. Even the simplest asymptotic drift formula does not in general remove finite-h higher-grade leakage. The endpoint field norm is absent from the intrinsic score by design.

## 4. Global arithmetic and total error

| Arithmetic predictor | Held comparative skill | Rank |
|---|---:|---:|
| Intrinsic K0 | .422660 | .565703 |
| Contextual increments only, propagated | .216514 | .570076 |
| Final-state addition only | 0 | .500000 |
| Full conditional covariance | **.519372** | .570076 |

The ordinary (unweighted cell) median predicted fraction of arithmetic variance from the final state addition is .997290 (range .001367–.999967). This explains why the method-specific expected arithmetic magnitudes can become nearly tied even when the intrinsic increment energies differ. The final-state store model is the same for all methods at the fixed context. It supplies an absolute scale but no within-context method ranking.

The primary joint comparison is:

| Total predictor | Held comparative skill | Rank |
|---|---:|---:|
| Fixed intrinsic RSS | .578118 | .650234 |
| Pooled channel-scale-calibrated intrinsic RSS | .544265 | .658396 |
| Order-channel-scale-calibrated intrinsic RSS | .549887 | .653275 |
| Signed T2 + C3 + input, full covariance | .899899 | .725017 |
| Signed T4 + C6 + input, state-addition covariance only | .900287 | .717889 |
| Signed T4 + C6 + input, calibrated intrinsic arithmetic | .793401 | .725036 |
| Signed T4 + C6 + input, full covariance, no fit | **.903935** | **.725301** |
| Same but separate deterministic norms | .903903 | .716867 |
| Full covariance, arithmetic-only training scale | .902396 | .724649 |
| Signed T4 + C6 + input, actual observed arithmetic magnitude (oracle) | .994938 | .966031 |
| All four actual observed channel magnitudes in RSS (oracle) | .995812 | .966092 |

Replacing imperfect arithmetic by observed magnitude removes almost all remaining skill/rank gap to the oracle. Merely training a common covariance scale does not help. The additional signed deterministic cross-channel combination improves ranks modestly, while the main gains come from actual field contraction and propagation of the channel magnitudes.

| Observed comparison subset | Fixed intrinsic skill/rank | Full signed contextual skill/rank |
|---|---:|---:|
| q11 | .4951 / .5977 | .7033 / .5910 |
| q24 | .5506 / .6006 | .8852 / .6523 |
| q53 | .6166 / .7498 | **.9918 / .8871** |
| Both arithmetic dominant | .3622 / .5423 | .6103 / .5738 |
| Not both arithmetic dominant | .7235 / .8245 | **.9896 / .9703** |
| Actual ratio at least two | .7116 / .8665 | .9395 / .9325 |

q113 is separately largely truncation-dominated in this panel: fixed-nested signed-context total skill .999999675 and rank one. It is not pooled to inflate the primary formats. Removing any whole domain yields fixed-nested signed-context total skill .8524–.9310; removing any whole family yields .8497–.9328. Excluding exactly-nearby published family members retains .9049/.7236 held. In the both-nonnegative-weights subset overall total skill is .9674, but arithmetic alone has skill .000056 and rank .4897: good deterministic-channel performance should not be misreported as a breakthrough in deterministic arithmetic prediction.

The same-method refinement view confirms the distinction. Halving the step, signed T4 predicts the exact truncation ratio with skill .999999923 (weighted mean abs log2 ratio error .000321). C6 similarly predicts coefficient ratios with skill .99999971–.99999975 for q24, q53 and q113. At q11, however, its refinement skill is only .438 (despite correct refinement direction in all nontied comparisons): a large finite-storage perturbation can strain linearization. The worst case is TanYam7 on the coarse generalized Langevin model, with measured coefficient error 136.095 and arithmetic error 5002.421, despite predicted magnitudes .04456 and .002306. The [exact frozen-mode diagnosis](STORAGE-STABILITY.md) proves that the stored q11 stability polynomial has magnitude greater than 2.846 at a fast field-Jacobian eigenvalue, whereas the intended polynomial has magnitude below .607 and the stored half-step is stable. The ideal stability geometry does not survive this conversion. Arithmetic fine/coarse medians are 1.362, 1.997, 1.392 and 1.223 for the four formats, compared with a modeled median 1.390. Their ranges are wide. Hence neither exact linear propagation nor the heuristic square-root-step-count law identifies every realized RNE endpoint error. The exact constant-field coherence counterexample in THEORY.md shows why no universal independent-noise result is possible.

## 5. Independent second source: what if we omit propagation from the covariance?

Use the same covariance expression but freeze at the exact initial state and use identity transport. If \(d\) is the dimension, its RMS prediction is
\[
 \frac{u}{\sqrt6}\left[
 \frac{N}{d}\left(
 \|\mathbf x_0\|_2^2+
 h^2\big((O+S)\|\mathbf f_0\|_2^2+
       D\|J_0\operatorname{diag}(\mathbf x_0)\|_F^2\big)
 \right)\right]^{1/2}.
 \tag{3}
\]
This is a deliberately cheap ablation of the same model, not a new candidate norm. The initial nonlinear field and Jacobian are evaluated exactly from the published rational monomials. No field trajectory or RK method solve is generated. For high-dimensional models this is the only new problem-side information.

| Held-domain+family arithmetic | Intrinsic K0 skill/rank | Initial covariance skill/rank |
|---|---:|---:|
| Five memory/electrodiffusion | .4227 / .5657 | .5652 / .5678 |
| Five independent high-dimensional | −1.9113 / .5888 | .0486 / .5574 |
| All ten | .3675 / .5773 | .5530 / .5626 |
| All ten, both nonnegative weights | −.0562 / .5202 | .00020 / .4788 |

The full propagated covariance had .5194/.5701 on the same memory comparison. Much of the new magnitude correction is therefore simply recognizing the dominant final-state addition and the state/field scaling, rather than variational propagation. It is not uniformly improved by the more expensive path calculation. In fact initial-covariance absolute predicted/observed arithmetic medians on the high-dimensional panel are 1.51, 1.45 and 1.33 (q11/24/53), versus 2.51, 2.49, 2.26 for the raw intrinsic proxy; but the modest magnitude-scale improvement does not translate into reliable pair rankings.

For the same total target, replace **only** the raw intrinsic arithmetic channel by (3), leaving the truncation/coefficient scores unchanged and fitting only individual channel scales on training cells. Report actual held-source/family results rather than choosing an aggregate in-sample:

| Ten-formulation 8H archive | Held domain+family score/rank | Held source+family score/rank |
|---|---:|---:|
| Fixed raw intrinsic RSS | .6447 / .7051 | .6447 / .7051 |
| Pooled calibrated intrinsic RSS | **.7133 / .6991** | **.7213 / .6959** |
| Order-wise calibrated T/C + initial covariance | .6848 / .6813 | .6579 / .6939 |
| Also calibrate the arithmetic covariance scale | .6801 / .6814 | .6591 / .6921 |
| Also add known unpropagated initial conversion | .6814 / .6814 | .6602 / .6934 |
| Four-component observed RSS oracle | .9977 / .9654 | .9977 / .9654 |

The pooled intrinsic result reproduces the earlier joint total magnitude skill on exactly the same data; rank signs here compare the displayed magnitudes directly, not rounded logarithms. There is no transferable improvement from the inexpensive covariance replacement. In train-other-source tests the memory subset improves modestly, but high-dimensional predictions worsen. Without a true path the initial conversion is also overestimated for strongly contracting flows, so its unpropagated magnitude is not a generally useful substitute.

The powerful signed-context result of Section 4 should thus be interpreted correctly: it predicts actual total error well on **one archived path source**, using more task-specific information, and does not establish a superior universal intrinsic score. The earlier independent global-principal work supports the propagation principle; the present two-source arithmetic ablation gives a direct reason not to interpret that principle as a universal native RNE predictor.

## 6. Practical scorecard decision

Keep the previous intrinsic display. No new independent factor or fitted coefficient-conditioning scalar has earned a default column. Retain the signed principal and coefficient-conversion data, exact stability polynomial/linear specialization, and the proved worst-case conditioning quantities separately from realized or expected arithmetic.

The mathematically justified extension for a particular smooth IVP is the signed finite-depth defect contraction plus the variational transport. It substantially reduces empirical uncertainty in mathematical truncation and coefficient conversion. Actual native arithmetic is still implementation- and phase-dependent, especially once output storage dominates. Meaningful future validation of arithmetic should concentrate on independent implementation conventions, expected-error ensembles with honestly specified noise models, additional actual high-order constructor pedigrees, and different global observables (invariants, events, stiffness, adaptation); not arbitrary additional scalar fit parameters or redundant local regimes.

A small, elegant scorecard is supported by the repeated empirical complementarity of the original three channels. It is not a claim that all numerical performance is determined by three intrinsic real numbers.

## Reproduction

Run `bash reproduce.sh /absolute/path/to/RKResearch/ai-generated/research`. The two analysis scripts recompute the compact canonical outputs and compare their exact raw/row/input SHA-256 receipts; a third pure-standard-library script replays the exact stored-stability diagnostic. The initial-covariance script pins the signed propagation helper source exactly. Python 3.12.16, NumPy 2.3.5, gmpy2 2.3.2 and python-flint 0.9.0 with one BLAS thread were used. No copied raw benchmark data are needed; both input panels, certified path and all previous math/catalogue files are pinned. Neither packet has a Lean-native proof or new order/stage-count result.
