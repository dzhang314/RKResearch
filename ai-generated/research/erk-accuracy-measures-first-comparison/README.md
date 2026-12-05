# Accuracy measures: first comparative study

**Status:** empirical, reproducible numerical experiments, not a universal
optimality claim or Lean theorem. The goal is a small ensemble of elegant,
problem-independent accuracy measures. Keep the four absolute stability
region measures separate. All methods in this study are explicit.

## Candidates

For a method of order p, let the principal error coefficients be
`e(t) = (b^T Phi_t(A) - 1/t!)/sigma(t)` for rooted trees of order p+1,
where sigma is the tree symmetry factor. Test the 1-, 2- and infinity-norms
of this vector, and the corresponding norms of the relative residual
`t! b^T Phi_t(A)-1`. The 1-norm of e bounds the leading local error
coefficient when all elementary differentials have norm at most one.
This is not an assertion that arbitrary actual elementary differentials
are independent. Scalar jets may identify several elementary
differentials; the scalar-jet score groups coefficients of identical
monomials in derivatives of the scalar vector field.

A particularly simple tableau-sensitive measure is

    C(r) = |b|^T (I - r|A|)^(-1) 1
    C    = C(1).

Absolute values are entrywise. Since A is strictly lower triangular, this
is a finite polynomial in r, with nonnegative coefficients. If stage
derivative perturbations satisfy
`||delta k_i|| <= epsilon + h L sum_j |a_ij| ||delta k_j||`
(L is a Lipschitz constant on the relevant domain), triangular induction
gives
`||delta increment|| <= h epsilon C(h L)`.
In particular C(1) is an absolute stage-derivative error amplification
bound in units of h epsilon when h L <= 1. It is not a complete floating
point error bound. C(0) = ||b||_1 and
C'(0) = |b|^T |A| 1; twice the latter normalizes the order-two
chain coefficient. None of these needs a chosen complex stability region.
The coefficient of r^k adds the absolute weights of all paths of k edges.

Another candidate is the componentwise relative condition number of the
order conditions, namely the maximum, over trees of order at most p,
of the sum of absolute partial derivatives of the scaled elementary
weight `t! b^T Phi_t(A)`, each multiplied by the corresponding absolute
tableau coefficient. This is the induced infinity-to-infinity norm of
the Jacobian under componentwise relative input perturbations. Every
unperturbed scaled elementary weight is one. A per-degree normalized
variant divides each row norm by the tree order; this is natural because
every row is homogeneous of that degree. Absolute expansion of the same
conditions is measured by `max_t t! |b|^T Phi_t(|A|)`. These distinguish
cancellation at the level of actual order equations, not just the chain.

The remaining comparison metrics include coefficient condition for R on
the unit tangent disk, maximum internal stage value and additive stage
error gain on that disk, previously proposed weighted residual score,
simple coefficient norms, and independent-error RMS models of the
ordered output summation.

## Design

* 35 rational tableaux initially, extended to 46 (1,13,11,10,11 of
  orders 1,...,5). The order-two and order-four families share the
  same stability polynomial within each order; a rational order-three
  family and six-stage order-five family broaden the comparison.
  Every asserted order condition was checked exactly over Q.
* 9,520 local one-step truncation comparisons on 17 nonlinear/linear
  prototype systems, two small step scales, eight initial states,
  using 192-bit MPFR and RK4 Richardson extrapolation. The successive
  reference estimates agreed to <1e-5 relative to the measured error
  (or the stated absolute floor) in all cases. This is a convergence
  check, not a rigorous error enclosure.
* 14,280 ordinary same-tableau roundoff trajectory comparisons,
  at 11,24,53 bits. All completed.
* Independent nine-system exact-flow holdout: quadratic and cubic decay,
  reciprocal growth, exponential rate, tanh relaxation, state-dependent
  frequency rotation, triangular exponential, polynomial clock and
  coupled scale. Three meshes on the unit time interval; eight starts.
  9,933 of 9,936 high-precision trajectories completed; three extreme
  ERK5 u=100 rotation trajectories exceeded the safety threshold.
  All corresponding low-precision solves completed. Exact flow formulas
  independently checked against high-precision Richardson, maximum
  first-step disagreement 2.20e-30.
* 86,112 one-step increment experiments (46 methods x 26 systems x
  8 starts x 3 scales x 3 precisions). Isolate increment formation before
  the final addition to the state, which otherwise obscures arithmetic
  differences between tableaux. Compare low precision to the same exact
  tableau and same representable input, and separately distinguish
  coefficient rounding from arithmetic using exact evaluations of the
  rounded tableau. Normalize by h times initial derivative norm and
  unit roundoff 2^(-bits). MPFR exponent range is wide, not IEEE formats.

## Results and decision after this iteration

Median Spearman correlation of per-system, per-scale, per-precision
median errors, calculated across methods. Constant metrics are skipped.
For truncation, compare within order; for roundoff we also inspect
all methods and a diagnostic subset of 33 methods whose old weighted
disk score is <25. The latter cutoff is a diagnostic, not a proposed
definition or decisive validation split.

On the 11 nonlinear/forced systems of the initial local study, principal
tree norms yielded correlations around .62-.79 at p=2, .78-.89 at p=4
and .85-.90 at p=5. On the independent exact-flow holdout's final
truncation errors:

| order | tree 1-norm | tree 2-norm | tree infinity-norm | relative infinity |
|---|---:|---:|---:|---:|
| 2 | .538 | .538 | .506 | .506 |
| 3 | .199 | .203 | .548 | .335 |
| 4 | .543 | .543 | .495 | .701 |
| 5 | .809 | .755 | .518 | .673 |

Thus keep the principal 1- and infinity-norms in contention; no one norm
wins uniformly. The chain residual alone is inadequate, especially among
methods with the same stability polynomial. Scalar jet grouping was not
uniformly better.

For actual one-step increment roundoff, pooled across the three step
scales, 24 and 53 bits, and the 26 systems:

| metric | all 46 | moderate 33 |
|---|---:|---:|
| output weight 1-norm | .663 | .288 |
| twice absolute first path moment | .460 | .536 |
| absolute path sum C | .727 | .511 |
| max relative order-condition Jacobian row sum | .702 | .580 |
| weighted disk residual | .547 | .057 |
| additive stage gain | .551 | .037 |
| stage peak | -.230 | -.050 |

C has correlations .757, .727, .704 across shrinking step scales;
arithmetic-only results .761, .704, .697. It beats the disk scores and
is far simpler; ordered summation worst-case and RMS alternatives were
also tested, but require implementation choices. The order-condition
Jacobian is especially promising in the moderate subgroup. Whole
trajectory roundoff correlations are weaker; coefficient rounding alone
is poorly predicted by condition numbers because binary representability
and actual rounding directions matter. Conditioning measures potential
sensitivity, not realized floating-point error for every operation.
Across-order comparisons may confound order and stage count; do not
interpret them alone as evidence of causation.

Next: independent high-order and extra-stage families, balanced
nonnegative-coefficient and signed-tableau samples, mixed-scale and
nonautonomous exact flows, precision and time-horizon splits,
within-family holdouts, rank and calibrated log-error evaluation,
and coefficient perturbation stress tests against theoretical sensitivity.
Prefer a smaller set if a measure is redundant.

## Reproduce

Dependencies: Python, numpy, scipy, matplotlib, mpmath, gmpy2
(MPFR 4.2.2, gmpy2 2.3.2). Run in this directory:

    python study.py
    python holdout.py
    python refine.py
    python refine2.py
    python increment.py
    python analyze.py
    python holdout-analyze.py
    python increment-analyze.py
    python validate.py
    python aggregate.py
    python summary_plot.py

The previous experiment and MPFR sweep sibling directories supply
shared methods, systems and the direct Butcher implementation.
To keep Git small, the published gzip contains grouped counts, medians,
10th/90th percentiles (nine significant digits), and SHA-256 digests
of the raw generated datasets rather than all individual start records.
Raw data can be regenerated using the scripts. Scores and analysis
transcripts are also included. The plot is regenerated by the last command.
