# How much of the empirical error variation do the proposed scores predict?

This is a supervised prediction check, distinct from the unsupervised low-rank reconstruction of the error-profile matrix. In particular, 80–90% empirical PCA variance in earlier experiments was not 80–90% variance explained by any named scalar score.

## 1. A prediction target that does not conflate ODE units or method orders

For two different-constructor methods i and j of the same order, evaluated on exactly the same problem, precision, step condition and error channel, let their positive measured error magnitudes be E_i and E_j. The response is the log ratio

\[
Y_{ij} \coloneqq \log(E_i/E_j). \tag{1}
\]

This target is unitless; a common unknown problem scale cancels. Use the two orientations of each pair symmetrically, hence the response mean is exactly zero. The baseline prediction is Y=0, or equal errors for the pair. A prediction \(\widehat Y\) is assessed by weighted squared-error skill

\[
1-\frac{\sum w_{ij}(Y_{ij}-\widehat Y_{ij})^2}
        {\sum w_{ij}Y_{ij}^2}. \tag{2}
\]

This is an R²-like reduction of *between-method log-ratio variation relative to no method distinction*. Negative values are meaningful: the predictor is worse than simply treating the methods as equal. It is not the variance of raw errors over ODEs, not prediction of the absolute physical error without a problem-dependent scale, and not the variance of a principal-component projection. Pairwise rank concordance is a separate criterion and need not agree with (2).

Use 74 physical/numerical formulations in the three earlier local benchmark sources (16 Earth + 48 cross-application + 10 spatial, with the two named aliases excluded). Restrict the primary inference to the ten published p5 tableaux from nine constructor families. Every one of the 740 truncation error cells and 2,220 coefficient/arithmetic error cells per channel is finite and strictly positive. Truncation uses the q53 row (the high-precision truncation channel is inherently independent of q); quantization/arithmetic use q11,24,53. The earlier aggregate is a median over two states and two meshes. In the new expected arithmetic study use 43 models and the two independent state ensembles described in `EXPECTED-ROUNDOFF.md`.

Macro-weight scientific source → broad domain → subtype → structure, then parent-constructor pairs, then repeated precision and step conditions. To calibrate a score, never use errors from either of a held-out method pair's constructor families, or from *any* ODE in its whole held-out scientific domain (alternatively: entire source). Fit zero-intercept weighted least squares for log ratios, with separate format calibration coefficients pooled across mesh conditions. Positive static scores use log score differences; a score that vanishes exactly uses separately the indicator of positivity and the log of the positive score. There are no arbitrary pseudocounts for zero residuals. The calibrated midrank variant avoids log zeros entirely. There is no ridge penalty or tuned regularization parameter. These are deliberately simple diagnostics, not a search for a large fitted surrogate.

## 2. Magnitudes predicted by the existing scorecard

The uncalibrated relative principal maximum predicts the ratio of exact-arithmetic local truncation errors directly by the ratio of the two static scores, explaining **80.63%** of their weighted log-ratio variation. A calibrated single log-score slope, with the crossed family and source or domain holdouts, explains 79.74% or 79.61%. The corresponding fixed pairwise ordering concordance is .9091.

The first rounded order-condition defect Q1 is the absolute deviation of the sum of the q-bit rounded output weights from one, scaled by 2^q. Q2 is the corresponding second order-condition defect, scaled by 2^q. Uncalibrated prediction by the ratio Q1_i/Q1_j is meaningful only when *both* scores are nonzero. If Q1 is exactly zero, an error starts at the next nonzero order condition; comparing a first-order failure against a second-order failure requires information about step size and the problem derivative scale. No finite arbitrary replacement for an exact zero solves this.

| Coefficient-error prediction | Log-ratio skill | Coverage among actual pairs |
|---|---:|---:|
| Q1, uncalibrated, both Q1 nonzero | .9270 | .7176 |
| First nonzero among Q1, Q2, uncalibrated, same first failure order only | .9333 | .7315 |
| Q2 alone, uncalibrated | −.7969 | 1 |
| Q1 midrank, calibrated, source / domain holdout | .5990 / .6025 | 1 |
| Q1 log+positivity, calibrated, source / domain holdout | .4609 / .4680 | 1 |
| Q1 and Q2 midranks, calibrated, source / domain holdout | .5924 / .5976 | 1 |

Thus one must not claim 93% predictive variance across all coefficient-error situations: this impressive asymptotic ratio result is restricted to the comparable same-order leakage regime. The first rounded-order score ranks all pair differences at .900 approximately, but log-ratio magnitudes are harder.

For the original small sample of realized local arithmetic increments, the absolute output-sum score gives uncalibrated log-ratio skill .2845, log-slope calibrated .3132/.3094 (crossed source/domain). The output-weight 2-norm gives .2721 or .3420/.3387. The independent-roundoff small-step energy with once-rounded RHS gives .3387 or .3474/.3442. No alternative studied here is a good predictor of single-evaluation arithmetic magnitudes.

If the three original scores (relative principal maximum, Q1, and absolute output-weight sum) are each calibrated independently by the declared single-score log model and the three benchmark channels are weighted equally by their own reference variances, the mean reduction is .5238/.5245 (source/domain). This is only one declared aggregation, not a universal accuracy variance. Regressing all six scores jointly gives poor held-out errors and does not justify a complicated fitted scorecard.

## 3. Expected arithmetic magnitudes, not single-evaluation noise

The separate 43-model experiment used independent state ensembles, so the response is the log ratio of measured **RMS arithmetic-only errors**. Each of its 2,580 error-magnitude cells per channel is strictly positive.

| Candidate | Full RHS increment, direct ratio | Full RHS increment, learned log slope(s), crossed source/domain | Once-rounded RHS increment, direct ratio |
|---|---:|---:|---:|
| Absolute output-weight sum | .6665 | .8441 / .8446 | .4839 |
| Output-weight 2-norm | .6143 | .8681 / .8684 | .4094 |
| Independent roundoff small-step energy with oracle store | .8253 | .8309 / .8319 | .8246 |
| Independent output and stage energies, fitted jointly | — | .8804 / .8806 | — |
| Constant-slope mantissa RMS | .4241 | .1543 / .1552 | .4775 |

The exact same physical independent-energy definition that predicts relative RMS magnitudes has a caveat. The 82–88% all-method prediction is largely a distinction between cancellation-prone and well-conditioned published methods. Restricting to the six nonnegative-weight methods, the uncalibrated small-step energy has R² = −.5073 full RHS and −.0264 once-rounded RHS. Fitting the two energies within these six families gives −.0128/.0257 full and .0766/.0797 oracle for source/domain holdouts. This is not evidence for a robust universal ordering among these conventional, well-conditioned methods. Their typical arithmetic increment RMS magnitudes differ by only about 4–6%. Stored-state arithmetic disparities are much smaller. Even calibrating a simple score gives at most about .05 held-out R² for all published p5 stored states; the six nonnegative-weight methods are essentially at the equal-error baseline.

The problem-conditioned energy using Jacobian-weighted stage scales and no fitted parameters yields log-ratio skill .923 all methods and .407 positive weights for once-rounded RHS, .867 and .101 for full RHS. The independent new source alone gives .959/.452 oracle and .943/.331 full. This supports the physics of output accumulation versus stage-value error propagation, **not an additional universal tableau-only score**.

## 4. Is the normalization or the norm responsible for the truncation result?

Fix p=5. For each rooted tree t of order six, define the relative principal residual and conventional B-series coefficient residual respectively:

\[
r_t \coloneqq t!\,\mathbf b^T\!\boldsymbol\Phi_t(A)-1,
\qquad e_t \coloneqq \frac{r_t}{t!\,\sigma(t)}. \tag{3}
\]

Here σ(t) is the tree symmetry factor. The conventional coefficient is what multiplies its elementary differential in the principal local error. The relative residual expresses fractional error in the exact elementary weight (and equivalently its exact B-series coefficient). Neither an orthogonal equal-weight geometry of the elementary differentials nor any particular distribution of ODEs is imposed by the order conditions.

Compute the same three norms under each of the two normalizations. The vectors and sums are exact rational; for an ℓ₂ norm retain its exact rational square. At fixed order RMS and ℓ₂ differ only by a common tree-count constant.

| Normalization | Norm | Uncalibrated log-ratio R² | Pairwise rank concordance | Calibrated log-score, crossed domain/families |
|---|---|---:|---:|---:|
| Conventional | ℓ₁ | .71791 | .88542 | .68992 |
| Conventional | ℓ₂ | .77716 | .88542 | .77243 |
| Conventional | ℓ∞ | .78832 | .89810 | .78859 |
| Relative | ℓ₁ | .76601 | .88542 | .75837 |
| Relative | ℓ₂ | **.80905** | .89810 | **.80579** |
| Relative | ℓ∞ | .80634 | **.90911** | .79609 |

Changing the normalization while holding the norm fixed improves the overall balanced magnitude prediction in this published p5 sample, but not in every individual source: the spatial-only conventional ℓ₂ and ℓ∞ skills (.7313/.7347) slightly exceed their relative counterparts (.7282/.7006). Changing ℓ₂ to ℓ∞ is much less consequential, and what counts as the better norm depends on whether ranking or predicting log magnitudes is the goal. The relative maximum is attractive as a simple interpretation: the worst fractional error of one principal order condition. The relative 2-norm is the more natural measure for certain isotropic/trace-normalized geometries of elementary differentials, and has marginally better magnitude skill here. Those observations are not universal guarantees.

In particular, a relative residual profile chosen by a simple tableau family can vary mainly along the chain defect. To isolate nonchain information, compare the existing independently verified fixed-stability-polynomial examples.

### 4.1 Bounded, fixed-stability mixtures of published methods

Use the seven published p5 parent formulas of `PEDIGREE-MIXTURES.md`. Convex output mixtures at fixed scalar stability polynomial (coefficient of z⁶ equal to α) produce exact order-five tableaux with bounded coefficients and genuine variations in the relative principal-error vector. Keep only comparisons with disjoint parent-constructor sets. Exclude observations on which every method has identical reference increment (for example a scalar/affine autonomous case with that fixed stability polynomial). Balance source/domain/subtype and parent-set pairs; the comparisons are dependent and not new independent constructors.

| Normalization and norm | α=1/720 (R² / rank) | α=1/800 (R² / rank) |
|---|---:|---:|
| Conventional ℓ₁ | −.184 / .552 | −.482 / .556 |
| Conventional ℓ₂ | −.060 / .546 | −.366 / .570 |
| Conventional ℓ∞ | −.094 / .561 | −.572 / .570 |
| Relative ℓ₁ | −.065 / .564 | −.218 / .487 |
| Relative ℓ₂ | .031 / .623 | −.060 / .467 |
| Relative ℓ∞ | .075 / .638 | −.011 / .551 |

Relative normalization reduces magnitude overstatement in these particular fixed-R blocks, but *none of the six scores is a good universal predictor there*. A single scalar norm loses information about signed directions of the tree defects, even within a bounded set of conventional-method pedigrees.

### 4.2 One explicitly constructed minimum-stage family

Use the eight parameter values at each of α=1/720 and α=1/1000 in the existing six-stage analytic family. These are two controlled sections of one mathematical construction, not sixteen independent published method designs. The variation can be much stronger than among the preceding convex mixtures. All results use the same no-fit ratio and pairwise rank criteria.

| Normalization and norm | α=1/720 (R² / rank) | α=1/1000 (R² / rank) |
|---|---:|---:|
| Conventional ℓ₁ | .593 / .851 | .416 / .796 |
| Conventional ℓ₂ | .636 / .850 | .402 / .796 |
| Conventional ℓ∞ | .601 / .840 | .322 / .796 |
| Relative ℓ₁ | .581 / .851 | .437 / .796 |
| Relative ℓ₂ | .622 / .851 | .422 / .793 |
| Relative ℓ∞ | .638 / .850 | .412 / .788 |

These controls give no decisive winning norm or normalization. They reinforce the distinction between an economical default to compare arbitrary tableaux and a much more detailed principal-error profile when choosing among methods with the same stability polynomial.

## 5. What did the earlier PCA actually show?

For the earlier 64-formulation, 26-tableau (p5–8) local error matrix, the three leading within-order **rank** principal-component variance fractions were .59461, .13223, .07839 (sum .80524). For standardized log error magnitudes they were .72939, .12281, .04494 (sum .89714). Only the first two rank eigenvalues and the first log eigenvalue exceeded their respective rankwise blocked 95% permutation thresholds. Three latent directions are therefore useful compression, not a theorem fixing the dimension of accuracy.

Rank-three bicross matrix completion held out entire constructor-family and scientific-source blocks and achieved .71687 rank skill and .83488 log skill (holding broad domain instead gave .72297/.83925). That reconstruction can use other observations for the same methods and scientific settings. It is neither the zero-measurement held-family prediction of named tableau scores in this study nor an intrinsic measure of their variance.

## 6. Replay

Use the environment and sibling paths defined in `EXPECTED-ROUNDOFF.md`.

```sh
OPENBLAS_NUM_THREADS=1 python scorecard_magnitude.py --tables-dir "$TABLES" --atlas-dir "$ATLAS" \
  --earth earth-aggregates.json.gz --spatial spatial-aggregates.json.gz \
  --constant /tmp/constant.json --theory "$THEORY" \
  --distributions roundoff-distributions.json.gz roundoff-gap-distributions.json.gz \
  --scales /tmp/roundoff-distributions-scales.json /tmp/roundoff-gap-distributions-scales.json \
  --output /tmp/scorecard-magnitude.json

# Norm × normalization comparison on all 74 prior formulations, no new RK solves:
OPENBLAS_NUM_THREADS=1 python normalization_comparison.py --tables-dir "$TABLES" --atlas-dir "$ATLAS" \
  --earth earth-aggregates.json.gz --spatial spatial-aggregates.json.gz \
  --ordinary-only --output /tmp/norms.json
```

For the fixed-R controls, the script reconstructs the exact convex-mixture definitions from the same published tables. The compact observation matrices preserve per-condition error magnitudes (they are not additional ODE runs). They can also be regenerated by the existing `pedigree_mixtures.py --write-observations` and the same steps/states in the application atlas's `matched.py`.

```sh
OPENBLAS_NUM_THREADS=1 python normalization_comparison.py --tables-dir "$TABLES" --atlas-dir "$ATLAS" \
  --earth earth-aggregates.json.gz --spatial spatial-aggregates.json.gz \
  --pedigree-observations pedigree-observations.json.gz \
  --matched-individual matched-individual-errors.json.gz --output /tmp/norm-controls.json
``` These controls use existing exact tableaux; no further research methods were fitted to their results. Derived statistics files can be regenerated from the supplied aggregate error distributions.
