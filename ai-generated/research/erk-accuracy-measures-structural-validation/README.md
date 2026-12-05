# Does the order-five truncation result depend on the sampled methods and ODEs?

The [first empirical comparison](../erk-accuracy-measures-first-comparison/) and
[domain holdout](../erk-accuracy-measures-domain-holdout/) found low-dimensional
variation across five error blocks. Here the question is *prediction*, not just
variance explained. We fix the prior domain-holdout data, score methods within
order, and withhold complete tableau families and complete application domains or
mathematical structures. This study reuses the prior solves; it does not count them
as new runs.

## What is missing from a single order-five truncation score?

For a tableau of order p, consider its absolute relative principal-order
residual on the chain of order p+1 and its maximum over **all** trees of that order.
Equivalently the former is the absolute value of (p+1)! times the coefficient of
z^(p+1) in R(z) minus one. Only the chain can contribute for a constant-coefficient
autonomous affine vector field. Nonlinear fields in general see the chain **and**
branched trees; the maximum over branched trees alone is a different measure.
A zero chain defect means the leading term vanishes, not that linear solves at
positive step size are exact.

The eight p5 tableaux come from five construction families. Twelve of the
20 application systems are linear, including the reversible reaction; eight
are nonlinear. Among all eight tableaux, the chain defect has final-truncation
Spearman correlation 1 on eleven of the twelve linear systems (0.964 on the
twelfth, averaging the two step sizes). On the nonlinear systems it ranges from
−0.216 to 0.419. In contrast the maximum over all relative tree defects ranges
from 0.690 to 0.952 on the nonlinear systems and from 0.240 to 0.359 on the linear
systems. These are per-system results, not twenty iid observations.

**Between-family comparisons.** Pair only different construction families of the
same order; average method comparisons within a family pair, and weight family
pairs equally. Drop observed ties, count predictor ties as half credit. Average
meshes first rather than treating them as independent. Weight each of seven
mathematical structures equally (labels in structural.py).

| predictor of the larger order-five final truncation error | linear | nonlinear | all strata |
|---|---:|---:|---:|
| chain relative defect | .998 | .677 | .860 |
| maximum relative defect over branched trees | .585 | .718 | .642 |
| maximum relative defect over all trees | .785 | .842 | .810 |
| principal error vector Euclidean norm | .569 | .725 | .636 |
| chain on linear problems, all-tree maximum otherwise | .998 | .842 | .931 |

The last line uses no fitted weights, but does use knowledge of the RHS's
structure. It is a conditional rule, **not** a universal scalar. It gave .945
with equal ODE weights, .928 with equal application-domain weights, and .931
under an equal split between linear/nonlinear. Starting from equal structural
weights and deleting any one construction family gave .914–.943; deleting a
whole application domain gave .919–.961. These are sensitivity ranges, not
confidence intervals or population-frequency estimates.

The scores also carry some **magnitude** information. Where the two predicted
and observed errors are positive, compare log10 of their method-pair ratios to
the observed log10 ratio, without fitting an exponent. The structure-conditioned
rule has mean absolute discrepancy .199 decades (equal-score baseline .620 on
the same pairs); eligibility is .848. On linear systems the chain gives .057
(.509 baseline) with .733 coverage. The zero-chain pairs excluded from the latter
ratio comparison were not excluded from the ordering analysis.

**Important failure of identification.** Remove the three old members of the
parametric ERK5 family: on *every one* of the five remaining tableaux (four
construction families), the all-tree maximum actually equals the chain defect.
Hence no prediction can tell these two scores apart on this subset. The equality
does not hold in theory. In particular two members of the removed family share
the same entire stability polynomial and zero principal chain defect, but have
maximum relative defects 1/4 and 58/3. This shows why the distinction matters
and why the present named families cannot tell how often it matters in practice.

## How many directions survive validation?

For every family × domain split, train the empirical within-order rank transform
only on retained methods. Predict missing performance observations with truncated
SVD (bi-cross-validation). In block notation, given observed A, B, C in the
partition [[A,B],[C,D]], the estimate of D is C times the rank-k truncated
pseudoinverse of A times B, with family/order and mechanism/domain weighting.
This tests method-profile completion: other-domain performance of held-out
methods and other-family performance in the held-out domain are observed. It
does **not** predict errors on new ODEs from tableaux alone. Skill is 1 minus the
held-out squared error divided by the error of the within-order centered baseline.
Equal order weights, equal family weights within order, equal domain weights;
local and global truncation, isolated arithmetic and coefficient errors, and
trajectory roundoff are separate blocks with equal weight. Rows with tied
errors are retained. No singular-value ridge or adaptive rank selection.

| methods / held-out unit | rank 1 | rank 2 | rank 3 | rank 4 |
|---|---:|---:|---:|---:|
| p2–5, 35 tableaux / domain | .270 | .610 | .715 | .745 |
| p2–5, 35 tableaux / structure | .255 | .617 | .704 | .736 |
| p2–5, 23 new-only / domain | .327 | .596 | .669 | .669 |
| p2–5, 23 new-only / structure | .329 | .622 | .652 | .678 |
| **p5 final truncation only**, 8 / domain | .464 | .587 | .335 | −11.555 |
| p5 final truncation only, 5 new / domain | .794 | .569 | .499 | .499 |
| p5 final truncation only, 8 / structure | .360 | .494 | .363 | −12.303 |
| p5 final truncation only, 5 new / structure | .856 | .788 | .652 | .652 |

For all mechanisms the first three directions carry most of the predictable
variation. A few more help on some splits; the data neither demand exactly three
independent physical mechanisms nor prove statistical independence. For p5 final
truncation alone, rank two improves on rank one if the parametric family is
included. The improvement is .093–.181 in the domain split after dropping any
one family from the evaluation. **Repeating the whole fit without the old controls
reverses the ranking**: a second truncation axis is not independently established
in those conventional methods. The very negative rank-four p5 scores reflect
unstable near-singular high-rank extrapolation on tiny training sets; these are
not variance fractions.

## Scope and replay

These are small, deliberately chosen collections, neither random draws nor
representative frequencies across applications. The seven structure labels encode
one coarse partition; in particular twelve autonomous linear solves are not twelve
independent witnesses of a second nonlinear direction. The initial order-five
sample had only one construction family. The script additionally reports per-system
statistics on its exact-flow and reference-refined benchmarks for comparison,
without pooling them as independent method evidence. Ordering signed coefficients or
zero residuals at non-asymptotic step sizes still needs independent hands-on tests.

From this directory: `OPENBLAS_NUM_THREADS=1 python structural.py --output results.json`.
Dependencies: numpy, scipy, mpmath, gmpy2; the script reads the two sibling
packets' compact aggregates and exact rational tableaux and does **not** generate
files unless an output path is supplied. Use `--research-root PATH` for an
external checkout of ai-generated/research. The output is a regenerable diagnostic;
the source and summary suffice.
