# Finite-precision behavior of the optimal four-stage fourth-order ERK tableaux

A formal principal-error minimizer does not automatically minimize numerical error in binary arithmetic. This packet makes a paired comparison of the six proven conventional/relative-norm minimizers, the classical and 3/8 formulas, and six compact rational approximants. It isolates the deterministic error due to rounding the tableau coefficients from arithmetic during a step. It does **not** repeat the separate exact-arithmetic truncation experiments or count new ODE mechanisms.

**Main result.** Actual arithmetic-only RMS differences among these methods are small and not reliably ordered, even with hundreds of independently sampled state points. Coefficient leakage is large enough to distinguish methods, almost perfectly reproducible between independent application sources, and highly coherent across nearby states. The 3/8 rule avoids every first- and second-order coefficient-rounding defect for **every binary significand precision tested (indeed all q≥4)**. Some simple rational clock approximations to the six optima are especially worth considering, because their target principal norms are nearly optimal while their format-specific coefficient leakage can differ by several orders of magnitude.

## 1. Exact tableaux and compact rational comparisons

The eight original tableaux are from the certified high-precision exact-rational reconstruction packet for the six norm optima. For the algebraic methods, the reconstructed coefficient intervals have width below 2⁻⁴⁸⁰; `tableaux.py` independently verifies that both endpoints of each interval round to the same binary value as the rational reconstruction at every precision q=4,…,113 and at 256 and 352 bits. No rounded display tableau is treated as an exact order-four method.

The six rational approximants are constructed by replacing only the two clocks with the following exact rationals, then applying the exact tableau formulas from the optimizer proof. Every one satisfies all eight order conditions exactly. All fourteen methods have nonnegative output weights and the same exact stability polynomial of degree four.

| Associated optimum | Rational c₂ | Rational c₃ | Target principal norm increase |
|---|---:|---:|---:|
| Conventional successive minimax | 7/20 | 7/12 | .19230% |
| Conventional ℓ₁ | 3/8 | 3/5 | .02016% |
| Conventional ℓ₂ | 5/14 | 71/120 | .000222% |
| Relative successive minimax | 9/25 | 19/30 | 1.12448% |
| Relative ℓ₁ | 2/5 | 3/5 | .000449% |
| Relative ℓ₂ | 3/8 | 13/22 | .002035% |

For successive minimax, the increase compares the third decreasing absolute residual, after the two mathematically unavoidable entries. The other rows compare the total stated norms. The first three approximants are exact rational witnesses from the conventional optimum proofs; the latter three use short rational approximations of the clocks. These choices precede the finite-precision experiments; they are not selected to maximize a favorable format-specific outcome. A small change in an unsigned principal norm does not necessarily imply a small change in the actual nonlinear local truncation error, and that is not measured here.

## 2. Coefficient leakage: exact format dependence

Let \(A_q,\mathbf b_q\) denote the tableau whose individual coefficients are rounded to q binary significand bits with round-to-nearest, ties-to-even. Let \(u_q\coloneqq2^{-q}\). Define the normalized conventional order-condition defects by

\[
Q_k(q)\coloneqq u_q^{-1}
\max_{|t|=k}
\left|\frac{\mathbf b_q^T\!\boldsymbol\Phi_t(A_q)-1/t!}{\sigma(t)}\right|.
\tag{1}
\]

The norm of the first nonzero grade in (1), and the grade itself, are strong predictors of the arithmetic-independent perturbation introduced by storing the tableau coefficients. Every dyadic tableau necessarily has a nonzero defect of grade at most three: the third-order moment 1/3 is not dyadic.

Classical RK4 has exact dyadic A. Its weights are 1/6 and 1/3, each used twice; their rounded values differ by a factor two exactly, and the rounded weight sum is three times the rounded value of 1/3. Consequently Q₁(q)=1/2 for all q≥4.

The 3/8 rule has exact dyadic weights (1/8,3/8,3/8,1/8). Let a be the rounded value of 1/3. In exact arithmetic on the rounded tableau, its clocks are (0,a,1−a,1). Both the constant and linear quadrature moments remain exact:

\[
\mathbf b_q^T\!\mathbf1=1,\qquad
\mathbf b_q^T\!A_q\mathbf1=1/2.
\]

Hence its first nonzero grade is three at every q≥4. (The rounded stage-clock sums in an actual floating-point computation need not be exact; that is arithmetic, not coefficient quantization.)

In contrast, none of the six algebraic norm optima has grade-three first leakage in the 110 tested formats:

| Tableau | Grade 1 | Grade 2 | Grade 3 |
|---|---:|---:|---:|
| Classical | 110 | 0 | 0 |
| 3/8 | 0 | 0 | 110 |
| Relative lex / ℓ₁ / ℓ₂ | 62 / 68 / 75 | 48 / 42 / 35 | 0 / 0 / 0 |
| Conventional lex / ℓ₁ / ℓ₂ | 59 / 57 / 62 | 51 / 53 / 48 | 0 / 0 / 0 |
| Rational conventional lex / ℓ₁ / ℓ₂ | 69 / 65 / 62 | 41 / 45 / 48 | 0 / 0 / 0 |
| Rational relative lex / ℓ₁ / ℓ₂ | 64 / 36 / 58 | 46 / 52 / 52 | 0 / 22 / 0 |

### A short rational approximant with provably periodic leakage

The rational relative-ℓ₁ approximant with clocks (2/5,3/5) has exact tableau

\[
\begin{array}{c|rrrr}
0   &0&0&0&0\\
2/5 &2/5&0&0&0\\
3/5 &-3/20&3/4&0&0\\
1   &19/44&-15/44&10/11&0\\\hline
&11/72&25/72&25/72&11/72
\end{array}
\]

Its relative principal ℓ₁ norm differs from the exact global optimum by less than five parts per million. For this particular rational tableau the first nonzero leakage grade is exactly periodic modulo thirty for **all integer q≥4**:

* Grade one if q is divisible by three.
* Grade three if q≡2,8,10,20,22,28 (modulo thirty).
* Grade two otherwise.

To prove this, for a rational coefficient c in a binary binade [2ᵉ,2ᵉ⁺¹) its positive-magnitude quantization spacing is 2ᵉ⁺¹⁻ᵠ. Write the reduced coefficient denominator as 2ˢm with odd m. For sufficiently large q (already true at q≥4 for these coefficients), the normalized signed coefficient error depends only on the remainder of a power of two modulo m; no nondyadic coefficient is then a binary tie. All the odd parts divide 495 and 2⁶⁰≡1 modulo 495. The normalized coefficient perturbations are therefore periodic modulo sixty.

In each exact residue class, write the rounded weight and clock vectors as their exact values plus u_q times the corresponding periodic signed errors. The first moment residual is linear in u_q. The second is linear plus quadratic in u_q. Checking these coefficients rationally in all sixty classes gives the listed classification and rules out any isolated additional precision at which the linear and quadratic terms could cancel. The complete exact check is `periodic_leakage.py`.

There is also a simple limitation on symmetric rational designs. For distinct symmetric rational interior clocks c₂=j/m<1/2 and c₃=1−j/m in reduced form, quadrature forces b₂=b₃=m²/(12j(m−j)). If these weights are dyadic, coprimality forces j and m−j to be powers of two, and 3 must divide m. Thus j=1, m−j=2ᵏ with k odd. Nonnegative b₁=b₄=1/2−b₂ forces (2ᵏ+1)²≤6·2ᵏ, hence k=1. The only such symmetric rational design with nonnegative dyadic output weights is the 3/8 rule. This does not exclude nonsymmetric or algebraic clocks.

## 3. Paired simulation design

Use the already documented 28-model discovery and independent 15-model holdout tranches from the broad expected-roundoff study. Their within-field coverage includes Earth-system and hydrology models, mechanics, autonomous and nonautonomous matrix systems, optimization, circuits, semidiscrete PDEs, interface dynamics, spatial ODEs and transport. Their catalog metadata are retained in the compressed aggregates; the count of underlying ODE structures does not increase.

Generate fresh independent starting-state ensembles (not the prior two fixed-state truncation experiment, and not the earlier order-five roundoff draws). At each original initial value independently jitter every nonzero coordinate by a factor uniform in [7/8,9/8], preserving the specified root-locus constraint where appropriate; leave original zeros fixed. Sample an independent phase in the interval [0,2H], H being the previously declared model step. Short DOP853 integrations supply approximate nearby flow points. Their absolute accuracy is not a premise of the experiment; the measured low- and high-precision steps use the identical supplied state.

* Discovery: 28 models, 192 independent starting-flow points each, split into two independently seeded halves.
* Holdout: 15 models, 128 independent points each.
* Fourteen exact order-four tableaux, six precisions q=8,11,16,24,32,53, and two step sizes H and 9H/80 (rounded once to q), giving 1,225,728 paired method-condition comparisons.
* All computations use MPFR's binary significand precision with unbounded practical exponent range. These are not claims about subnormal arithmetic or the exponent range of a particular low-precision hardware format.

All compared steps start with the same q-representable time, state and step. Let the three state increments be:

* Δ: high-precision step with original exact coefficients.
* Δ_q: high-precision step with individually q-rounded coefficients.
* Δ_low: entirely q-bit direct Butcher arithmetic with those rounded coefficients.

Compute arithmetic with separately rounded multiply/add, zero coefficients skipped, stage sum and output accumulation in stored order, no fused multiply-add or compensated summation. In another low-precision implementation, evaluate the field at each computed q-bit stage using high precision and round its returned components only once. This is the once-rounded-RHS control, excluding intermediate arithmetic within the particular field implementation.

The coefficient perturbation Δ_q−Δ, arithmetic perturbation Δ_low−Δ_q, and combined perturbation Δ_low−Δ are measured separately. Normalize each componentwise signed increment difference by u_q h times the RMS magnitude of the field at the common starting point. Also measure the corresponding stored final-state perturbations, normalized by u_q times the RMS of the high-precision next state. None of these includes the truncation error of the exact method relative to the exact ODE flow.

Repeat the same exact- and rounded-coefficient reference at 352 rather than 256 bits on the first point of each model for every method, precision and mesh. Maximum independent precision-refinement disagreement is below 7.83e−61 on the normalized scale. There were no guard failures and no coefficient samples below 1e−40; the smallest observed nonzero normalized coefficient perturbation was 3.93e−10. All methods are therefore compared on the same complete paired sample.

## 4. Coefficient rounding predicts cleanly; arithmetic does not

For each paired method comparison, balance source, broad domain, subtype and structural model; treat mesh and precision as repeated conditions. The fourteen tableaux are deliberately related and are **not** fourteen independent constructor families.

On the combined discovery/holdout panel:

| Channel (measured population RMS) | Median larger/smaller method-pair ratio | Independent half-ensemble ordering agreement |
|---|---:|---:|
| Coefficient perturbation | 26.094 | .9996 |
| Full arithmetic-only increment | 1.0392 | .5480 |
| Once-rounded-RHS arithmetic-only increment | 1.0431 | .5526 |
| Combined finite-precision increment | 1.0556 | .6403 |
| Combined stored-state perturbation | 1.00051 | .5219 |

The coefficients have by far the clearest independent ordering. For each precision, sort all fourteen methods by the domain-balanced geometric mean of measured coefficient RMS. The pairwise orderings on the 28-model discovery and 15-model holdout source agree on all 91 pairs at q=8,11,16,24,32, and 90 of 91 at q=53. By comparison, the corresponding full-arithmetic-only agreement ranges from .495 to .725 depending on q.

Predict coefficient rankings with the first nonzero grade (higher is better) and, for equal grades, the normalized leading defect (smaller is better). This entirely tableau-derived ordering agrees with the measured pair ordering in .8851 of comparisons (or .9164 restricting to the eight original tableaux). Among equal-grade pairs, directly predicting the error-magnitude ratio by the ratio of normalized leading defects gives weighted log-ratio variance reduction **.9645** relative to equal errors, covering .4414 of comparisons. For the eight original tableaux the corresponding figures are .9754 and .3929. These are conditional same-grade results, not prediction of all mixed-grade magnitudes.

The different first nonzero grades also have precisely the expected small-step scaling. Divide the measured normalized coefficient RMS at 9H/80 by its RMS at H, then divide by the corresponding q-representable step ratio raised to k−1, where k is the first nonzero grade. Weighted 10th/50th/90th percentiles:

| Leading grade k | Observed / expected scaling |
|---|---:|
| 1 | .984 / 1.005 / 1.069 |
| 2 | .967 / 1.021 / 1.141 |
| 3 | .959 / 1.023 / 1.152 |

This follows because, in exact arithmetic on the rounded tableau, the first nonzero elementary-weight perturbation enters a local increment at order hᵏ. The normalization accounts for one power of h.

None of the simple proposed arithmetic-only scores predicts a reliable fine ranking among these well-conditioned methods. The output-weight 2-norm gives .535 correct ordering of full arithmetic RMS, the independent small-step output/stage/store energy .497, and the deterministic constant-slope mantissa RMS .506. The once-rounded-RHS control changes little. These weak rankings concern the tiny differences within a related nonnegative-weight method family; there is no contradiction with the earlier usefulness of these scores for identifying severe cancellation in more diverse method cohorts.

One subtlety of practical importance is the *coherence* of errors across states. The weighted median norm of the signed mean error vector divided by its RMS is .9952 for coefficient-only perturbations, .1075 for full arithmetic-only perturbations, and .0723 in the once-rounded-RHS control. For combined increment perturbations the median is .2618. Thus the first effect is almost completely coherent across nearby states, not independent noise. Its propagation over a longer trajectory matters even if it is small relative to realized arithmetic.

For example, on a constant vector field and an exact arithmetic integration using the rounded tableau, the coefficient error over a time T is exactly

\[
T\,f\,(\mathbf b_q^T\!\mathbf1-1),
\]

independent of the step count. This is a clean reason to prefer Q₁=0; the absence of second-order leakage is valuable as well. The measured local data do not in themselves prove a universal long-time global error or random-walk model for deterministic rounding.

## 5. Practical comparisons

The following are domain-balanced geometric mean ratios to classical RK4, across all six formats and both meshes. Smaller indicates less measured error in the specified channel:

| Tableau | Coefficient-only increment | Full arithmetic-only increment | Combined finite increment | Combined stored state |
|---|---:|---:|---:|---:|
| Classical | 1 | 1 | 1 | 1 |
| 3/8 | ≈.000015 | .985 | .900 | .996 |
| Relative lex | .100 | .979 | .914 | .998 |
| Relative ℓ₁ | .040 | .966 | .896 | .996 |
| Relative ℓ₂ | .148 | .980 | .909 | .999 |
| Conventional lex | .253 | .983 | .919 | .999 |
| Conventional ℓ₁ | .082 | .982 | .919 | .998 |
| Conventional ℓ₂ | .029 | .981 | .905 | .996 |
| Rational relative ℓ₁ | .00090 | .976 | .904 | .997 |
| Rational conventional ℓ₂ | .0245 | .988 | .912 | .997 |

The full finite-increment error of the relative ℓ₁ optimum is only 0.43% smaller than that of 3/8, and the short rational relative ℓ₁ approximant is only 0.38% larger. For the 95th-percentile finite increment, the relative ℓ₁ optimum versus 3/8 ratio is .9915 on discovery but 1.0037 on holdout. These are not compelling grounds to declare one method superior for actual arithmetic.

Ratios across individual formats reveal much more about coefficient storage:

| Tableau | Normalized coefficient RMS q=11 | q=24 | q=53 |
|---|---:|---:|---:|
| Classical | .4938 | .4938 | .4938 |
| 3/8 | ≈.000007 | ≈.000007 | ≈.000007 |
| Relative ℓ₁ | .002878 | .000775 | .24658 |
| Short rational relative ℓ₁ | .000185 | .49569 | .001457 |
| Conventional lex | .25159 | .24106 | .004035 |
| Conventional ℓ₂ | .25062 | .001386 | .25002 |
| Short rational conventional ℓ₂ | .24267 | .000465 | .001404 |

Thus in binary64 (q=53), the conventional ℓ₂ rational approximant has roughly 178 times less coefficient perturbation than its algebraic target, despite an approximately two-parts-per-million relative increase in the target principal norm. Its measured combined finite-increment RMS is within 0.05% of that target. The rational relative ℓ₁ method has about 169 times less coefficient leakage than its algebraic optimum at q=53, but about 639 times *more* at q=24. The relation changes because the format changes which order condition vanishes exactly.

There is no universal winner among the tested tableaux for all application errors. If selecting a practical default among these particular four-stage methods, the 3/8 rule remains attractive: the previously reported exact-arithmetic experiments also favor it on many problems, here its arithmetic RMS is near tied with the principal-norm optimizers, and its grade-three coefficient leakage persists at **every** binary precision. The rational near-optima are useful alternatives when a user cares about a specific principal norm and a specific coefficient format. Exact norm optimization alone would miss this trade-off.

## Replay

Use the following dependencies from the existing research packets:

* OPTIMA: the certified eight-method `tables.json` from the earlier optimum empirical comparison.
* ATLAS: the application-atlas directory containing the vetted mathematical expression evaluator `jet.py`.
* DISTRIBUTION: the Earth-applications expected-roundoff directory containing `roundoff_distribution.py` and the source-generator modules it imports.

Run in a Python environment with NumPy, SciPy, gmpy2/MPFR. The two compact retained aggregate files contain the model manifests and independent-half error distribution statistics; no raw state/trajectory caches are required. The `--manifest` argument can use those files themselves, since only their model metadata are read.

```sh
python tableaux.py --optima "$OPTIMA" --output /tmp/leakage.json.gz
python periodic_leakage.py

# Optional new independent replay of the exact same seeded experiments:
OPENBLAS_NUM_THREADS=1 python simulate.py --optima "$OPTIMA" \
  --atlas-dir "$ATLAS" --distribution-dir "$DISTRIBUTION" \
  --manifest discovery.json.gz --draws 192 --jobs 3 --output /tmp/discovery.json.gz
OPENBLAS_NUM_THREADS=1 python simulate.py --optima "$OPTIMA" \
  --atlas-dir "$ATLAS" --distribution-dir "$DISTRIBUTION" \
  --manifest holdout.json.gz --draws 128 --jobs 3 --output /tmp/holdout.json.gz

# All aggregate comparisons are reproducible without rerunning the simulations:
OPENBLAS_NUM_THREADS=1 python analyze.py --optima "$OPTIMA" \
  --leakage /tmp/leakage.json.gz --input discovery.json.gz holdout.json.gz \
  --output /tmp/analysis.json
```
