# Rational coefficient phases and independent arithmetic calibration, orders five through eight

This packet distinguishes two finite-precision effects:

1. Changing the tableau by rounding its coefficients once at a specified binary precision.
2. Performing the arithmetic of each RK step in that precision with those already rounded coefficients.

The first is a deterministic perturbation of the mathematical one-step map. The second is implementation- and state-dependent. They should not be identified or added as scalar magnitudes.

We reuse the existing 26 exact rational p5–8 tableaux. Every existing coefficient is rounded at significand precisions q=4 through 113 by MPFR round-to-nearest with unbounded exponent range. No RK step or trajectory is rerun and no application-census credit is added. For coefficient validation, the previous 45 independent external workloads supply archived initial-state errors at q=11,24,53 and steps H,H/2. Only their low-grade elementary differentials through grade five have been evaluated anew; their sum reproduces independently calculated Taylor coefficients to norm-scaled discrepancy at most 1.710e-14. Pure arithmetic validation reuses the independent-state ensemble aggregates: 28 discovery models and 13 gap holdouts. The two old continuous-Newton lineage and Kaldor signature collisions are conservatively excluded (the earlier gap experiment had 15 models).

All comparisons balance source, domain, subtype, formulation and distinct method-construction family pairs. Different classical orders are kept separate. Repeated precisions, meshes, starting states and related formula variants are not independent application counts.

## 1. Exact format-specific leakage

Let \(u\coloneqq 2^{-q}\) and denote the rounded tableau by \((\widehat A,\widehat{\mathbf b})\). For a rooted tree t of order k define the normalized coefficient perturbation

\[
 d_t(q)\coloneqq
 \frac{\widehat{\mathbf b}^{T}\!\boldsymbol\Phi_t(\widehat A)
       -\mathbf b^T\!\boldsymbol\Phi_t(A)}{\sigma(t)u}.
 \tag{1}
\]

This is the change in its conventional B-series coefficient divided by unit roundoff, not an absolute or relative arithmetic-error bound. Through the method's classical order, the second elementary weight in (1) equals \(1/t!\). One elementary scorecard is the graded pair consisting of the first nonzero tree order and its maximum magnitude.

Every finite dyadic tableau must have at least one nonzero perturbation by grade three: its chain weight is dyadic, and cannot equal \(1/6\). Thus for these higher-order methods that grade is at most three. Among 2,860 observed tableau/format combinations, 2,549 have leading grade one, 311 grade two, and none grade three. This is an exact statement about their rounded order conditions, not a claim about all possible higher-order RK methods.

Put \(\Delta A\coloneqq(\widehat A-A)/u\) and \(\Delta\mathbf b\coloneqq(\widehat{\mathbf b}-\mathbf b)/u\). Along that fixed rational perturbation direction, the elementary-weight coefficient is a polynomial of degree at most k in a formal variable. For each actual format we expand the complete perturbation polynomial through tree grade five. In particular, with \(\Delta\mathbf c=\Delta A\mathbf1\), the normalized first two order-condition errors are exactly

\[
 L_1=\mathbf1^T\!\Delta\mathbf b,
 \qquad
 L_2+uQ_2
 =\Delta\mathbf b^T\!\mathbf c+\mathbf b^T\!\Delta\mathbf c
       +u\Delta\mathbf b^T\!\Delta\mathbf c.
 \tag{2}
\]

The terms linear in the coefficient perturbation and the second-order terms are retained **with signs**; this matters when first-order terms cancel. Every expansion matches the separately evaluated rounded-tableau elementary weights in exact rational arithmetic. The independent gradient expressions for both order-three trees also agree with the polynomial's linear terms.

## 2. Deterministic rational phase moments

### Eventual periodicity

Write a positive rational coefficient as \(a=N/(2^v D)\), with odd D and coprime numerator. Let e be its binary binade exponent. For q sufficiently large, specifically \(q\ge e+1+v\), its scaled grid coordinate has fractional part

\[
 \frac{r_q}{D},
 \qquad r_q\equiv N2^{q-1-e-v}\pmod D,
 \quad 0\le r_q<D.
\]

Except for exactly dyadic coefficients (which are then represented exactly), ties are impossible because D is odd. Consequently the signed normalized perturbation of a is

\[
 2^q(\operatorname{fl}_q(a)-a)
 =\frac{2^{e+1}}D
 \begin{cases}
 -r_q,&2r_q<D,\\
 D-r_q,&2r_q>D.
 \end{cases}
 \tag{3}
\]

For negative a take the opposite sign. Formula (3) is periodic in integer q with period dividing the multiplicative order of 2 modulo D. The table-specific threshold is checked, and (3) is independently replayed against MPFR for every format at or above that threshold. All thresholds in this inventory are at most twelve.

This yields an exact **phase distribution** if the precision index is sampled uniformly modulo a common eventual period. Such sampling is a mathematical description of the rational coefficients, not an assumption that applications select IEEE precisions at random.

We determine individual denominator periods by modular recurrence, using a cap of 20,000. Unknown periods are disclosed rather than extrapolated from a finite observed sweep. The joint tableau period can be very large: for the two Dormand–Prince 65 formulae the verified common period is 3,439,800. The complete eventual leading-grade classification is directly enumerable for sixteen tables (common period at most 32,768). For each class we account exactly for any possible isolated positive root of \(L_2+uQ_2\) at a binary u. There are no isolated grade-three exceptions or grade-two pure-quadratic phases in these sixteen complete classifications. This does not assert the same for unenumerated phases.

The consistency zero/nonzero pattern, which only depends on the output weights, is proved for 25 of the 26 tables. Example exact fractions of eventual precision phases with zero consistency defect:

| Formula | Exact zero fraction |
|---|---:|
| Higham–Hall 5 | 1 |
| Butcher 5 | 1/3 |
| Butcher 6 | 1/4 |
| DVERK 65 (5) | 1/4 |
| Cash–Karp 5 | 223/990 |
| Dormand–Prince 65 (6) | 47/468 |
| Verner 8 | 13/60 |
| Dormand–Prince 5 | 0 |
| Both Fehlberg 78 output formulae | 0 |

In particular **Higham–Hall 5 is exactly consistent in every binary significand format q≥6**, an exact cancellation property, despite having nondyadic coefficients. Its second-grade leakage is always nonzero there, so order two cannot be retained after coefficient rounding. This is not a claim about a differently rounded or differently parameterized Higham–Hall implementation.

### Cancellation-aware first and second moments without enumerating a huge joint period

Let two normalized coefficient perturbation sequences have verified periods P and R and let g be their greatest common divisor. Over their common phase period the conditional positions of the two sequences, given the residue j modulo g, are uniformly independent by the Chinese remainder theorem. Therefore, for sequences x and y indexed at the same starting precision,

\[
 \operatorname{E}(xy)=\frac{g}{PR}
 \sum_{j=0}^{g-1}
 \left(\sum_{a\equiv j\pmod g} x_a\right)
 \left(\sum_{b\equiv j\pmod g} y_b\right).
 \tag{4}
\]

Equation (4) gives the exact mean square of **any linear combination** of the coefficient perturbations from pairwise residue sums, without enumerating the common period. Identical coefficient magnitudes have exactly the same signed rounding perturbation, up to the coefficient sign; we merge their gradient contributions before calculating moments.

The comparison models are independent marginal phases (retaining each exact marginal mean and variance but discarding other cross moments) and independent centered uniform binade errors (variance \(2^{2e}/3\) for binade e, after merging identical magnitudes). These are alternative models, not actual RNE laws.

For the four linearized tree coefficients at grades one, two and three, we calculate their full signed uncentered moment matrix by polarization. It is exact and intrinsic to the rational tableau **and the chosen phase distribution**. All available principal minors are nonnegative in exact rational arithmetic. Complete correlated matrices are established for 23 tables, and the first-grade scalar moment for 25. Small-period direct enumerations independently verify the CRT calculation.

This can matter enormously. Higham–Hall 5 has zero consistency mean square under the exact phase model but positive independent-marginal variance. The consistency phase mean square of Euler extrapolation 5 is .1366 times its independent-marginal prediction. The grade-two linear phase mean square of DVERK 65 (5) is .1633 times the independent prediction, whereas midpoint extrapolation 8 has ratio 2.0295. Independent errors may both overestimate and underestimate cancellation.

Across the **common finite sweep q=12 through 113**, the observed mean square divided by the corresponding full-phase mean square has range .812–1.120 (median 1.008) for nonzero first-grade moments and .829–1.208 (median .996) for second-grade linear moments. This numerical agreement is not needed for the exact phase calculation. It is a finite-phase coverage diagnostic.

## 3. Coefficient-only errors on the existing IVP comparisons

A scalar coefficient grade is not by itself the error of every ODE. The normalized increment difference caused by rounding the tableau has signed expansion obtained by contracting (1) with the elementary differentials, multiplied by h^(k−1) for grade k, and dividing by the RMS of the field. The leading grade-and-size score is a particularly economical intrinsic **format-specific descriptor**. Across unequal grades we compare asymptotic order first; for a magnitude skill metric we compare same-grade pairs only, so no arbitrary conversion between grades is made.

| All-method no-fit coefficient-only comparison | p5 | p6 | p7 | p8 |
|---|---:|---:|---:|---:|
| Leading grade then size, pair concordance | .9135 | .9945 | 1 | 1 |
| Same-grade log-ratio skill | .9819 | .9945 | .9921 | .9987 |
| Same-grade positive-score pair coverage | .7698 | .8533 | 1 | .7963 |

Log-ratio skill is one minus weighted squared predicted-minus-actual log error ratio divided by weighted squared actual log ratio; baseline predicts equal method errors. It can be negative. No logarithm floors are introduced for exact zeros. This is not a PCA variance statistic. In the literature-only panels, the grade-then-size concordances are .878, .982, 1, 1, and the same-grade skills are .910, .918, .947, .965 on coverage .689, .741, 1, .667 respectively. The last two panels each contain only two independent published families.

With actual field derivatives, use the complete signed coefficient perturbation expansion through grade five. Its no-fit log-ratio skill is .99999995, .999999995, .99997786 and .999999994 respectively, with full coverage. Even keeping only the terms linear in the coefficient perturbation through those grades gives skill at least .99997785 for every order. Actual/predicted absolute magnitude medians are essentially one. Thus higher powers of u are very small in these tested formats. The signed exact expansion, its first-order part and its second-order approximation are distinct calculations in the receipts; we do not infer a universal asymptotic law if a first-order cancellation occurs elsewhere.

### Does a format-independent rational phase descriptor help?

Write the four-component linearized phase vector for (leaf, two-vertex chain, three-vertex chain, three-vertex bush) as \(\boldsymbol\ell\). Define

\[
 M\coloneqq\operatorname{E}_q(\boldsymbol\ell\boldsymbol\ell^T).
 \tag{5}
\]

The matrix M is purely tableau/phase dependent. For a particular problem, let V be the corresponding elementary-differential columns, scaled by 1,h,h²,h² and the state-RMS normalization. Then the exact phase-expected linearized squared norm through grade three is \(\operatorname{tr}(VMV^T)\). This is a contextual contraction of an intrinsic descriptor, not another problem-independent scalar.

The following compares expected phase RMS against the sample RMS of actual coefficient errors at q=24 and q=53 (both beyond all eventual thresholds). These are **two fixed formats**, not a full random phase draw. The correlated and independent-marginal rows use identical available method-pair coverage.

| Phase-RMS prediction, pair-log skill | p5 | p6 | p7 | p8 |
|---|---:|---:|---:|---:|
| Exact correlated phase through grade 3 | .9750 | .9664 | .9808 | .9540 |
| Independent marginal phase | .4003 | .9669 | .9715 | .9521 |
| Available coverage | .7836 | 1 | .3889 | 1 |
| Independent uniform binade | .4826 | .9624 | .9523 | .9444 |

The p5 difference is genuine evidence that deterministic correlations of the rational coefficient phases matter. The p7 high score must be read with its incomplete coverage. The independent uniform model has full coverage, so its rows have a somewhat different tested method-pair set. A phase expectation does not replace the exact q-specific descriptor: on individual fixed formats its skill is lower.

### Do not conflate the arithmetic channel

The archived point-level pure arithmetic errors compare evaluation with the same rounded coefficients and supplied initial data. Across orders p5–8, actual coefficient-only error magnitudes rank the actual arithmetic-only RNE magnitudes with concordance only .578, .715, .734 and .743. Balanced median coefficient-to-arithmetic magnitude ratios are .201, .205, .324 and .245. Removing the extrapolation controls reduces coefficient-versus-arithmetic ordinal agreement to .485, .502, .527, .586, revealing the near-chance nature of that cross-channel comparison for ordinary methods. Coherent coefficient bias could accumulate differently on a long integration, but no new global numerical test is made here.

## 4. Independent RNE arithmetic calibration

The earlier ensemble study used direct Butcher arithmetic in exactly the stored order, separately rounded products and adds (no fused operations), skipping zeros, three precisions, and steps H and 9H/80. The exact rounded-tableau high-precision value is its reference, at the same rounded state and time. Increment differences are normalized by \(u|h|\|f\|_{\rm RMS}\); stored-state differences have a different state normalization. The ensemble repeats nearby states from independent seeds in two halves, 256 discovery draws and 192 gap draws each. The two implementations are full RHS arithmetic and RHS evaluation rounded only once per component. The latter removes intermediate rounding inside the particular RHS, not stage-argument or returned-value errors.

We extend the previously derived small-step arithmetic energy to every high-order panel. The no-fit static score is the square root of the sum of three squared energies:

* Output formation: the squared non-power-of-two weight terms plus the squared signed nonzero prefixes after the first addition.
* Stage-state addition: sum of squared weights on stages with nonempty prior rows.
* Once-rounded RHS storage: sum of squared weights.

The context version also uses the archived field-side relative scales
\(\rho_x^2=\|D_y f\operatorname{diag}(y)\|_F^2/\|f\|_2^2\)
and
\(\rho_t^2=\|t\partial_t f\|_2^2/\|f\|_2^2\),
averaged over the same sampled population. With the small-step independent-binade model, its normalized typical RMS square is

\[
 K^2\coloneqq\frac16\left(
 C_{\rm out}^2+C_{\rm store}^2+
 C_{\rm stage}^2\operatorname{E}\rho_x^2+
 C_{\rm time}^2\operatorname{E}\rho_t^2+
 \mathbf 1_{h\text{ not a power of two}}(\widehat{\mathbf b}^T\!\mathbf1)^2
 \right).
 \tag{6}
\]

Here \(C_{\rm time}^2\) is the sum of squared weights at stages whose exact rounded-tableau row sum is nonzero. The factor 1/6 is the independent uniform within-binade **relative** residual approximation with sensitivity/mantissa decoupling stipulated in the prior theory, not an identity valid for RNE. Finite-step propagation, phase correlations between different operations and actual RHS internal arithmetic are not captured exactly. We check the exact-tableau energies against the independent symbolic roundoff-energy derivation. Their q-rounded counterparts use the actual stored rational dyadic coefficients.

### Exact duplicate-operation correlation

An additional, conservative grouping follows from the direct computational tape. Two stages have identical operations if their ordered sequences of coefficients and already established earlier stage classes are identical. Inductively they also have identical stage-state/time computations and, for a deterministic RHS, identical rounded evaluations. Their stage-error contributions cannot be treated as independent. Merge their output weights for the stage-state, time and returned-value rounding energies. Identical output multiplication operands (same stage class and coefficient magnitude) have the same rounding error up to sign; combine signed multiplicities. The output addition prefixes remain in the original order. This is an exact equality of operations and the corresponding first-order coefficients at small step, **not** a claim that other, nonidentical operations are independent.

Only the eight extrapolation controls have duplicate stage tapes in this inventory. The structural correction substantially changes some store energies but makes little difference in the total normalized arithmetic score. It supplies a principled correction where relevant, not an empirically selected improvement.

A further comparator substitutes the previously archived direct constant-slope RNE output-dot RMS for the output energy. That earlier calibration used the relative binade spacing 2u, whereas the state ensemble here uses unit roundoff u. Its score therefore must be multiplied by two before treating it as a normalized RMS. This hybrid preserves the actual constant-dot cancellation in the output calculation but still models the other terms independently; it is not an exact general expectation.

## 5. What transfers across orders and domains?

The main comparison uses the literature formulae only. At orders seven and eight there are just two distinct published constructor families; their high pair rankings must be read accordingly.

| Oracle-RHS increment, no-fit log-ratio skill | p5 | p6 | p7 | p8 |
|---|---:|---:|---:|---:|
| Static pure-tableau energy, discovery | .8072 | .8191 | .5509 | .6439 |
| Static pure-tableau energy, holdout | .8658 | .8753 | .6314 | .8052 |
| Context energy on rounded tables, discovery | .9199 | .9088 | .6081 | .6582 |
| Context energy on rounded tables, holdout | .9644 | .9452 | .6405 | .7965 |
| Context energy holdout pair concordance | .8940 | .7828 | .9560 | 1 |

The field-context model is an explanatory calibration, not an intrinsic score. Its absolute agreement is nonetheless encouraging across all four orders. On independent gap holdout, quantiles of observed/predicted normalized arithmetic RMS are:

| Order | 10th | Median | 90th |
|---:|---:|---:|---:|
| 5 | .9524 | 1.0487 | 1.1443 |
| 6 | .9635 | 1.0607 | 1.1612 |
| 7 | .9260 | 1.0516 | 1.1558 |
| 8 | .9372 | 1.0473 | 1.1522 |

The same median factors on discovery are about 1.03–1.05. The grouped and ungrouped energies coincide on these published tableaux. The hybrid constant-dot model often gives a median nearer unity but does not consistently improve rankings or log-ratio skill (at order-eight holdout it gives .435 instead of .797).

Including all extrapolation controls gives contextual discovery skill .9923, .9977, .9982 and .9984. **Do not interpret those as high-resolution performance among ordinary methods.** Their cancellation-prone output weights make error ratios span orders of magnitude. For the six positive-weight p5 and two positive-weight p6 formulae the contextual discovery skill is .380 and .131, and holdout .422 and .374. Near-ties among well-conditioned methods are much harder to predict.

Two sorts of fitted calibration are also tested, keeping all other assumptions fixed. A one-factor absolute magnitude calibration uses other constructor families and other complete domains/sources. A one-slope log-ratio calibration excludes both compared method families and the entire heldout domain/source; it fits no intercept. At least three independent remaining families are required in training. We do not pretend the two-method literature panels at p7/p8 support such a fit.

For all-method discovery p5/p6, the cross-family/domain fitted contextual pair skills .986/.994 are slightly below the no-fit scores .992/.998. The p5 literature independent-source fitted score .959 is slightly below its no-fit .964. The one-factor absolute calibration modestly reduces the literature holdout median ratio (p5 1.017, p6 1.016), using only other method families and the preceding discovery source. There is no strong reason here to replace the simple no-fit expression by a fitted model.

### Bias, field rounding, and stored-state arithmetic

The cached RMS² = centered RMS² + norm(mean signed error)² identity is independently checked. In the ideal once-rounded RHS channel the median bias/RMS is about .056–.068 and the 90th percentile about .13–.14. For full RHS discovery, the median is .09–.10 and the upper quantile can exceed .6. Intermediate field arithmetic can introduce a much larger structured bias. Context scores still give meaningful coarse rankings in those data, but their full-RHS absolute errors are generally larger and broad assumptions about the field's implementation are not warranted.

The literature stored-state channel has median between-method RMS ratios near 1.0005–1.0034, with independent-half ordering often near chance. A contextual increment score is not a calibrated prediction for that differently normalized state component.

Most importantly, the coefficient score is **not** an arithmetic predictor: using the exact format-specific first-grade coefficient error to rank the pure arithmetic increment gives literature holdout pair-log skill −11.2, −26.6, −210 and −38.0 for p5–8. Some of the two-method panels happen to have consistent ordinal rankings, but the relative magnitudes are grossly different. The same quantities accurately describe coefficient-only errors because they characterize another mathematical effect.

## Conclusion and scope

The most defensible inexpensive coefficient descriptor is the exact leading grade and magnitude at the **specified coefficient precision**, preferably accompanied by the first two signed residuals. Its interpretation is immediate, and its held-out coefficient-only predictions are strong. A periodic correlated phase moment matrix is a mathematically principled optional descriptor of typical rational coefficient perturbations across a precision distribution. It can expose exact cancellations which independent uniform models miss, but actual finite formats should still use their exact deterministic errors.

For arithmetic, the static small-step Butcher energy is a separate implementation-specific tableau summary. It retains coarse discriminatory value; the contextual binade energy is empirically close to actual ideal-RHS RMS at every tested order. The distinction between coefficient storage error, stage/output arithmetic and internal RHS errors is essential. None of these statistics is asserted to be a universal exact-flow stability measure.

## Replay

Set `RK_PREV_TRANSFER` to the preceding signed-profile packet, `RK_FACTOR` to the prior Earth/roundoff-distribution receipt directory (with the combined cached aggregates, constant-dot scores, and field-scale files), and the input paths consumed by the prior modules. The independent theory directory supplies the exact roundoff-energy `energy-scores.json`. The stored `low-grade.json.gz` retains the compact archived input-error subset and new derivative maps, so its analysis replay needs no trajectory cache.

With Python, gmpy2/MPFR, NumPy and the previous safe DSL/jet modules:

```sh
OPENBLAS_NUM_THREADS=1 python phase.py --workers 3
# Optional: reconstruct low-grade maps and select old error rows (no solves).
OPENBLAS_NUM_THREADS=1 python collect_low.py --workers 3
OPENBLAS_NUM_THREADS=1 python coefficient_validation.py
OPENBLAS_NUM_THREADS=1 python arithmetic_validation.py
```

All method/format phase patterns, signed expansion coefficients, moment matrices, contextual and intrinsic score comparisons, absolute calibration and independent method/domain fit receipts are retained. Source checksums document the reused evidence. No new Lean theorem, stage bound, ODE solve or structural model count is claimed.
