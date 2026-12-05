# Expected local arithmetic error on independent state ensembles

**Result.** Averaging over realistic state variation makes the population RMS of arithmetic-only *increments* substantially more predictable than the error of an individual evaluation. A simple independent-roundoff energy works reasonably across published fifth-order methods, principally because it recognizes cancellation-prone tableaux. It cannot yet discriminate reliably among already well-conditioned positive-weight methods. The arithmetic error in the *stored final state* is a distinctly harder, much smaller between-method effect.

This study separates coefficient rounding and initial-value rounding from the arithmetic under test. It does not introduce a new stability measure or claim a universal arithmetic condition number.

## 1. Experimental design

The discovery panel uses 28 of the previously documented ODE formulations: eight Earth applications, twelve mechanics, circuits, materials, fluids, optimization, economics and numerical PDE examples, and eight atmospheric/spatial examples. The independent holdout uses 15 further formulations from the [gap-holdout catalog](../erk-accuracy-measures-gap-holdout/), including arclength continuation, noncommuting systems, nonlinear matrix gradient flow, constitutive friction memory, electromechanical energy exchange, interface tracking, thin films, particle balances and transport. All equations, parameters and original sources are in the earlier catalogs; no additional underlying mechanism count is claimed for these new state samples.

Before seeing these distribution results, fix the model list and state-sampling procedure in `roundoff_distribution.py`. For each model, jitter every nonzero initial component independently by a uniform relative factor in [−1/8,1/8]; leave initial zeros fixed, preserve the arclength root-locus constraint, and sample an independent time or spatial phase in [0,2H], where H is the prior local benchmark step. Solve that short initial-value problem by binary64 DOP853 using an 80-bit MPFR field evaluation. These are approximate points on independent nearby trajectories; no accuracy claim about DOP853 is needed because every measured step uses the *same supplied point* as reference. Guard the prescribed physical regular branches. There are two independently seeded halves, not one correlated long trajectory treated as independent data.

* Discovery: 28 models × 256 independent starts × 26 exact p5–8 tableaux × 3 formats × 2 step sizes = **1,118,208** method-condition comparisons.
* Holdout: 15 models × 192 independent starts × 18 published tableaux × 3 formats × 2 step sizes = **311,040** comparisons.
* Each comparison computes two finite-precision evaluations and one high-precision evaluation, for **2,858,496** finite-precision steps in total. Runs completed with no missing or invalid steps. The discovery extrapolation controls are not additional independent published constructor families.
* The binary significand precisions are q=11,24,53, with MPFR round-to-nearest and no IEEE exponent-range limitation. H and 9H/80 are separately rounded to the selected format; the former is a power of two, the latter is not. Tableau coefficients are rounded once. Use conventional direct Butcher accumulation, separately rounded multiply and add, in the stored order with zero coefficients skipped. Compute each stage clock by sequential row summation. No fused multiply-add or compensated summation.

At a given q, define the unit roundoff u = 2^(−q). Starting from the exact q-bit representation of the supplied state/time/step and exact dyadic coefficients of the rounded tableau, let the high-precision increment and next state be Δ and z. Measure the componentwise signed differences between their q-bit counterparts and these references, using a common scalar normalization.

For the increment, divide the error vector by u h times the root-mean-square magnitude of f(t,y). For the next state, divide by u times the RMS magnitude of z. These normalize a local arithmetic increment and final update on their corresponding scales. The same input and rounded coefficients are used on both sides, so neither quantization of coefficients, rounding of initial data, nor truncation error contaminates the comparison.

Make both comparisons twice:

1. **Full RHS:** all field arithmetic, including its internal operations and constants, is evaluated at q bits.
2. **Once-rounded exact RHS:** evaluate the field at the computed q-bit stage state and time using high precision, then round each returned component once. The stage and output Butcher arithmetic is unchanged. This removes intermediate rounding inside the particular RHS implementation, not its stage-input errors or its returned-value rounding.

The high-precision calculation uses 176 bits. At the first sampled state of every model, repeat each reference at 240 bits for every method, format and step; the largest difference is 1.492e−33 of the normalized unit-roundoff scale on discovery and 3.546e−36 on holdout.

For each case, method, precision, step and channel retain the RMS over states and components, median and 90th/95th percentiles of the per-state RMS, centered RMS, norm of the signed mean, zero fraction and maximum. Retain the same statistics for the two independent halves. The compressed aggregates preserve distribution evidence without copying millions of individual error records.

## 2. The typical increment ordering is much more reproducible

This primary inference compares ten published fifth-order methods from nine constructor families, balancing study → broad field → subtype → structure, then distinct constructor pairs. Precision and step size are repeated conditions, not extra independent systems. Accuracy means a weighted pairwise probability of predicting which of two different-family methods has the greater error; give half credit to predicted ties.

The theoretical small-step roundoff energy considered below has **no** tuned coefficients in these pairwise predictions.

| Method cohort and implementation | Discovery half-sample RMS ordering agreement | Predicted RMS ordering, discovery / holdout | Predicted 95th percentile ordering, discovery / holdout |
|---|---:|---:|---:|
| All published p5, full RHS increment | .818 | .813 / .835 | .794 / .814 |
| All published p5, exact RHS rounded once, increment | .841 | .838 / .859 | .817 / .850 |
| Six nonnegative-weight p5, full RHS increment | .613 | .595 / .642 | .565 / .600 |
| Six nonnegative-weight p5, exact RHS rounded once, increment | .670 | .659 / .694 | .621 / .678 |
| All published p5, full RHS, **stored state** | .576 | .622 / .620 | .565 / .582 |
| Six nonnegative-weight p5, full RHS, **stored state** | .516 | .511 / .470 | .493 / .506 |

For the same 28 discovery models, baseline step H and each precision, loading the *old* error at either one of the two original fixed state points gives 61.9–62.6% correct ordering by that theory score; a ranking learned from the same methods on other complete sources transfers at 59.7–62.3%. For the 256-state RMS the corresponding scores are 81.4% and 82.6%. This is a matched-case comparison, not evidence that the absolute expected error is universal over all initial-condition distributions.

Magnitude matters. Among all ten methods, the median larger/smaller increment-RMS ratio for a different-family pair is 1.192 on discovery (90th percentile 1.928). For the six nonnegative-weight methods the same ratio is only 1.045 (90th percentile 1.129). The *stored-state* ratios for those six are 1.0009 and 1.030. A universal fine ranking of such tiny output differences is neither supported nor clearly useful.

The exact weighted `sum(abs(b))` predicts discovery increment RMS ranks at .776 all methods and .500 positive-weight. The ordinary 2-norm of the output weights gives .796 and .549. A separate constant-slope uniform-mantissa calibration (including exact coefficients rounded to each q and sequential output accumulation) gives .704 and .519 for full RHS, or .730 and .559 for an ideal RHS rounded once. The holdout confirms this latter weakness: .715/.534 and .741/.591. Exact constant-slope arithmetic is a useful implementation check but not a new universal ranking.

## 3. Why a two-component energy is physically meaningful

The independent perturbation model in the accompanying roundoff-energy theory differentiates the direct Butcher arithmetic operations. For the small-step limit, the following coefficient-only squared energies are especially transparent:

```
C_out² = sum b_i² over nonzero coefficients not signed powers of two
         + sum (b_1 + ... + b_i)² over active additions after the first

C_stage² = sum b_i² over stages whose earlier-stage row is not identically zero

C_store² = sum b_i²

C_time² = sum b_i² over stages whose exact row sum is nonzero
```

Here zero additions and multiplication by signed binary powers are exact; the last multiplication by h contributes one extra unit when h is not a binary power. All energies are evaluated on the exact tableau in this analytic comparison. They refer to the specified direct Butcher evaluation order; permuting compatible output terms or changing the implementation can alter them. They are not invariants of an abstract one-step map.

The pre-specified intrinsic small-step oracle-energy candidate is the square root of C_out² + C_stage² + C_store², corresponding to the standard unit-relative scalar linear field, without any fitted coefficient. Six nonnegative-weight methods have limited differences in these scores. The stochastic-rounding theory and deterministic constant-slope theory have explicit assumptions and must not be conflated.

A *problem-conditioned* diagnostic clarifies the role of the stage term. At a supplied state define the squared relative scales

\[
\rho_x^2 \coloneqq \frac{\| D_{\mathbf y} f(t,\mathbf y)\operatorname{diag}(\mathbf y)\|_F^2}{\|f(t,\mathbf y)\|_2^2},
\qquad
\rho_t^2 \coloneqq \frac{\|t\,\partial_t f(t,\mathbf y)\|_2^2}{\|f(t,\mathbf y)\|_2^2}. \tag{1}
\]

Differentiating each local perturbation in a stage argument shows that its first-order effect in the increment is proportional to the field derivative. Small-step prediction under independent uniform *relative* roundoff modeled with variance u²/3 then has normalized mean square

\[
\frac{1}{3}\left(
 C_{\rm out}^2+C_{\rm store}^2
 + C_{\rm stage}^2\operatorname{E}\rho_x^2
 + C_{\rm time}^2\operatorname{E}\rho_t^2
 + \mathbf 1_{h\text{ not a power of two}}
\right). \tag{2}
\]

This is a leading-order model, not a certified bound on actual RNE. It neglects correlations between nearby stages, exact operations beyond the displayed structural masks, finite-step propagation terms and intermediate operations inside f. The exact first-order finite-step vector sensitivity in the theory packet avoids the small-step approximation but still needs the actual problem and perturbation convention.

An independent uniform within-binade residual phase has absolute RNE mean square ulp²/12. For uniform mantissa m in [1,2), E[m⁻²]=1/2. If the **normalized** sensitivities are independent of mantissa, the average squared *relative* roundoff is u²/6 rather than u²/3. That suggests replacing the factor 1/3 in (2) by 1/6. This is not exact for deterministic binary rounding: multiplication by fixed dyadic constants may occupy a very discrete subset of residual phases; relative and unnormalized absolute averaging are also different. The separate theory replays address these issues.

For an ideal RHS rounded once, calculate (1) by relative central finite differences of each field at all sampled states in 176-bit arithmetic, using the original q-bit initial inputs. No method errors are used to calculate them. With the binade factor 1/6 the observed/predicted RMS ratios (10th/50th/90th percentiles, balanced over model and method families) are:

| Cohort | Discovery | Independent source holdout |
|---|---:|---:|
| All ten p5 | .934 / 1.046 / 1.185 | .952 / 1.047 / 1.132 |
| Six nonnegative-weight p5 | .942 / 1.045 / 1.185 | .956 / 1.051 / 1.128 |

The contextual model ranks .879/.872 of oracle RMS comparisons in all p5 and .746/.718 in the positive-weight subsection (discovery/holdout). This is evidence that the arithmetic score has a genuine output-versus-stage-perturbation physical structure. It is **not** a single ODE-independent measure; the norm and state scaling in (1) depend on the problem representation.

The full-RHS comparison behaves differently. On discovery the median full-RHS versus once-rounded-RHS increment RMS ratio is 1.17; its 90th percentile is 2.92. The 90th percentile of norm(mean signed error)/RMS is .60 full RHS but .135 once-rounded RHS. Intermediate arithmetic and cancellation *inside* f can create a substantial, correlated bias, even when the exact vector field is the same. Any tableau-only score should be interpreted as a property of the solver, not of the implementation of the field.

Further predictive magnitude comparisons, using held-out method families and scientific domains, appear in `VARIANCE-AND-NORMS.md`.

## 4. Reproduction

Use Python 3.12, NumPy 2.3.5, SciPy 1.17.0, gmpy2 2.3.2 / MPFR 4.2.2 for exact replay of the supplied sample digests. Define TABLES and ATLAS and GAPS as the sibling high-order-trajectory, application-atlas and gap-holdout package directories. THEORY is the JSON score packet from the independent roundoff-energy derivation. The scripts below are in the Earth-applications packet alongside the two source model generators.

```sh
# Reuse the supplied compressed aggregates instead of rerunning 2.86 million steps.
# Optional full regeneration:
OPENBLAS_NUM_THREADS=1 python roundoff_distribution.py --tables-dir "$TABLES" --atlas-dir "$ATLAS" \
  --draws 256 --jobs 3 --output /tmp/roundoff-discovery.json.gz
OPENBLAS_NUM_THREADS=1 python roundoff_distribution.py --tables-dir "$TABLES" --atlas-dir "$ATLAS" \
  --gap-catalog "$GAPS/catalog.json" --published-only --draws 192 --jobs 3 \
  --output /tmp/roundoff-holdout.json.gz

# Reuse prior simulation and the constant-slope calibration.
python constant_roundoff.py --table-dir "$TABLES" --earth earth-aggregates.json.gz \
  --other-dir "$ATLAS" --output /tmp/constant.json
OPENBLAS_NUM_THREADS=1 python roundoff_distribution_analysis.py --tables-dir "$TABLES" \
  --input roundoff-distributions.json.gz --constant /tmp/constant.json \
  --theory "$THEORY" --output /tmp/distribution-analysis.json
OPENBLAS_NUM_THREADS=1 python roundoff_distribution_analysis.py --tables-dir "$TABLES" \
  --input roundoff-gap-distributions.json.gz --constant /tmp/constant.json \
  --theory "$THEORY" --no-fit --output /tmp/holdout-analysis.json
# Generate problem-conditioned derivative scales from the same seeded points, no RK reruns:
for ds in roundoff-distributions roundoff-gap-distributions; do
  OPENBLAS_NUM_THREADS=1 python roundoff_problem_scale.py --tables-dir "$TABLES" \
    --atlas-dir "$ATLAS" --input "$ds.json.gz" --constant /tmp/constant.json \
    --theory "$THEORY" --output "/tmp/$ds-scales.json"
done
```
Optional `roundoff_single_vs_ensemble.py` accepts the three earlier local-solve caches (Earth, application atlas, spatial) to replay the matched-state comparison, rather than creating a new collection of those raw data.
