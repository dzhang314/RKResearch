# Finite-step nonlinear accuracy envelopes and exact-displacement normalization

This packet develops a sharp finite-step analogue of the earlier
[principal-error minimax](../erk-accuracy-scorecard-synthesis/principal-error-minimax.md),
and a translation-invariant extension of the
[linear norm-ball envelope](../erk-accuracy-linear-relative-envelope/).
It contains independently audited mathematical arguments and exact/interval
numerical comparisons. It does not claim a new stage-count result,
Lean formalization, universal scalar accuracy ranking, or additional ODE
inventory.

## Mathematical conclusions

Normalize the starting point to zero, require an entire analytic
autonomous vector field with \(\|f(0)\|=1\) and induced multilinear
derivative bounds \(\|D^k f(0)\|\le1\) for every \(k\ge1\).
For dimensionless step \(0<\rho<1\), the sharp absolute
finite-step error over **all finite-dimensional real normed spaces**
is
\[
\sum_t \frac{\rho^{|t|}}{\sigma(t)}
\left|\mathbf b^T\!\boldsymbol\Phi_t(A)-\frac1{t!}\right|.
\]
This is the full conventional absolute coefficient series, not just
its leading-grade norm. The proof establishes actual convergent B-series
for the exact flow and explicit RK stages, including the symmetry
factors. Arbitrarily large finite \(\ell^1\) free-tree jet polynomials
attain every finite partial sum, proving sharpness of the supremum.
The exact-flow positive coefficient mass of grade n is 1/n; the
scalar majorant is \(-\log(1-\rho)\). The same theorem retains specified
normalized derivative weights \(q_k\le1\) as a product over vertex
outdegrees, including polynomial classes with \(q_k=0\) above their
degree.

This theorem does **not** assert Euclidean sharpness. The Euclidean
analogue has a convergent finite-dimensional compact semialgebraic
hierarchy by simultaneous span compression of all finite-grade
elementary differentials and an explicit uniform tail. It is generally
a different optimization; earlier signed principal examples already
show a strict Euclidean versus all-normed-space separation.

Relative-to-absolute-state norm has no finite origin-independent
nonlinear worst-case bound: translating the coordinates makes the
true endpoint arbitrarily small without changing the RK error or
initial derivative bounds. Pointwise smooth derivative bounds alone,
even all grades, also allow unbounded finite-step absolute error
if analyticity or suitable uniform neighborhood control is absent.
The proofs give elementary scalar counterexamples.

Normalize instead by the **exact flow increment**. In the entire
unit jet class the actual displacement satisfies
\[
-\log(\rho-1+2e^{-\rho})\le
\|\boldsymbol\varphi_\rho(0)\|\le-\log(1-\rho)
\]
throughout \(0<\rho<1\). The positive lower bound follows by
forward/backward radial comparison and a norming linear functional,
not a guessed coefficient. Dividing the sharp absolute supremum
by the two chord bounds brackets the true relative-increment envelope.
Both denominators are asymptotic to \(\rho\). A suitably truncated
Euclidean numerator-and-denominator optimization converges to the
exact Euclidean relative envelope. An original dimensional scaling
uses speed F and length L, \(\rho=hF/L\); for a polynomial field the
largest length fitting the chosen derivative norm bounds is determined
by its actual tensor norms at the state.

For affine fields \(f(y)=Jy+v\), the **exact** Euclidean
relative-displacement envelope over \(\|hJ\|_2\le\rho<2\pi\)
is the scalar disk maximum
\[
\max_{|z|\le\rho}\left|\frac{R(z)-e^z}{e^z-1}\right|,
\]
with the removable zero at the origin continued. Apply the preceding
norm-ball theorem after the invertible exact increment operator
\((e^Z-I)/Z\). In the class of all normed spaces the corresponding
exact supremum is the absolute Taylor coefficient sum of this quotient,
as witnessed by finite \(\ell^1\) shifts. The two formulas can differ
strictly even for forward Euler. These are exact class-dependent
worst cases, not empirical means or a choice-free scalar score.

For the full proofs see THEORY.md, WEIGHTED.md, STAGE-TAIL.md and
AFFINE-NORMS.md. An independent agent checked the full symmetry,
convergence, finite embedding, chord inequality, Euclidean hierarchy
and affine quotient; an independent check also passed the
cancellation-aware stage-tail indexing and monotonicity.

## Sharper finite-envelope certification

The naive unsigned-tableau bound replaces A by its entrywise magnitude
before expanding any trees. It can become astronomically large even
when every important low-grade stage coefficient cancels. Instead,
compute the signed weight of each already enumerated tree, take its
magnitude only afterward, and collect the true stage-state mass S_i
and stage-derivative mass K_i. The rooted child-multiset identity
is exactly \(K_i=g_q(S_i)\), with the scalar Taylor majorant \(g_q\).

For the remaining grades, retain the enumerated stage-state partial
sum and bound only the omitted linear combination by the already
bounded omitted derivative masses of earlier stages. This gives a
sharper recursive upper bound and a corresponding output tail bound.
Add a certified exact-flow positive tail. No empirical safety factor,
matrix-cap tuning or new tree grades are required. The replay reports
both original and improved upper certificates; it selects their
minimum where both exist. Any numerical size guard marks a certificate
as unresolved, not an error or evidence that the mathematical series
diverges.

## Archived polynomial comparison

Use 40 intended exact order-4-through-8 ERK formula entries from
the existing independent memory/electrodiffusion holdout: five
benign polynomial mechanisms, three frozen states and three steps.
The five mechanisms and method pedigrees were already registered;
there is no new structure count or new original ODE solve. Match
tableaux to the prior exact catalog, validate the conventional
principal coefficient sum, enumerate 7,813 trees through grade 12,
and compute the actual induced \(\ell^1\) derivative tensor norms
at the frozen states (augment the clock only for genuinely
nonautonomous formulations). The 45 normalized radii range from
.014637 to .507813; all fall inside the analytic guaranteed radius.
There are 180 independent scalar-majorant coefficient/tree-mass
checks and all 45 archived exact displacement enclosures lie strictly
inside the chord bounds.

The previous benchmark measures physical RMS and certifies its
true-flow reference and exact-intended-step difference. We compare
its conservative Euclidean error proxy (sqrt(physical dimension)
times RMS plus recorded uncertainty) against the theoretical
\(\ell^1\) envelope. This is a comparison using archived proxies,
not a new certified actual-error measurement. Every available
checked proxy is below its upper envelope.

| Envelope certificate | Naive finite / 1800 | New finite / 1800 | Naive factor-two bracket | New factor-two bracket | New factor-1.1 bracket |
|---|---:|---:|---:|---:|---:|
| Unrestricted unit analytic jets | 1350 | 1800 | 407 | 1579 | 1403 |
| Actual derivative-profile bounds | 1800 | 1800 | 878 | 1743 | 1673 |

Median upper/lower bracket ratios improve from 887.69 (finite naive
unit-jet subset) to 1.000452, and from 2.74686 to 1.00000481 for
the weighted profiles. These are computational improvements in
certifying the exact mathematical worst-case envelope. They are
not guarantees that the envelope equals the actual observed error.
In fact median observed Euclidean proxy / improved upper is .000533
for the full unit class, .003617 for the derivative profile; the
latter's largest ratio is .38748. The worst-case class is often
highly pessimistic for these actual problems.

The no-fit paired log-error-ratio skill (equal model/domain, state,
step and order blocks; distinct construction-family pairs; equal
prediction baseline) on 7,335 available comparisons is:

| Predictor | Ratio skill | Pair concordance |
|---|---:|---:|
| Conventional principal L1 | .696 | .790 |
| Unscaled principal maximum | .748 | .786 |
| Full unit-jet partial sum through grade 12 | .567 | .804 |
| Derivative-profile weighted principal | .787 | .821 |
| Derivative-profile partial through grade 12 | .755 | .829 |
| Actual signed principal contraction | .717 | .952 |
| Actual signed two-grade contraction | **.99721** | **.99956** |

Pair counts are not independent model counts; this is not PCA
explained variance or a fitted regression R-squared. The normed-space
envelope is rigorously meaningful but not a better practical
predictor on this test. The last two rows condition on the actual
field's elementary differentials. At p6, signed principal ratio
skill is only .039 despite .969 concordance; the signed next
grade restores .99928 skill.

Crucially, the secondary interval-aware analysis does **not**
treat partial sums or midpoints as the true full-envelope value.
For each method pair, the certified positive error-envelope
intervals determine a closed interval of possible log predicted
ratios. Compute the minimum and maximum squared discrepancies
from the archived observed log ratio; combine with the same
weights. The resulting no-fit skill brackets on all 7,335
comparisons are:

- Full unit-class exact envelope: [−.12935, .62055].
- Full derivative-profile exact envelope: [.64985, .75900].

Thus even the optimistic possible skill of the *exact full*
envelope is below the corresponding principal-only comparator
(.696 conventional L1 or .787 profile-weighted principal) on
this frozen panel. Profile envelope ordering is definite for
97.96% weighted comparisons, concordance .829 among those.
This conclusion is about the archived error proxies and these
weights, not a universal statistical theorem.

## Exact affine displacement-envelope calibration

Reuse the previous 68 exact catalog stability polynomials and
nine registered linear matrix mechanisms, two frozen starts
and three norm radii. Certify 272 quotient maxima (three centered
radii .25, 1, 4 and tangent disk center −1/radius 1), maximum
relative width \(9.99\times10^{-10}\). Numerator and denominator
Taylor series are continued at zero; use exact geometric tail
bounds, equal-degree Bernstein squared-polynomial ratios on
subintervals with positive denominator coefficients, and
dyadic subdivision. Independent actual complex quotient
witnesses check every bound. Another independent 8,704 direct
complex boundary samples have no disjoint violation (41 interval
overlaps at the certified boundary).

Reuse all 3,672 archived intended numerator intervals, computing
only the method-independent exact flow displacement norm by a
certified matrix exponential. Every actual relative displacement
error interval lies below the corresponding certified envelope,
with no zero displacement or boundary ambiguity. No RK map,
original trajectory or ODE mechanism is added.

On external-only independent-family comparisons at each radius:

| Radius | Previous relative-to-state disk skill | New relative-to-increment disk skill | New median actual/envelope |
|---:|---:|---:|---:|
| .25 | .97311 | .97012 | .07108 |
| 1 | .95874 | .94840 | .05197 |
| 4 | .91024 | .89897 | .02558 |

The new quotient is *more tightly calibrated in absolute magnitude*
than relative-to-state (old actual/envelope medians .03164,
.01344, .000672), while slightly worse at predicting method ratios.
It has the rigorous origin-independent interpretation, not an
empirical superiority claim. Example centered radius one: RK4
and 3/8 both .01126456; Dormand–Prince 5 .00071805; minimum-stage
order-11 witness \(4.75188\times10^{-8}\). At tangent disk
radius one RK4 is .22898824. Identical R always gives identical
affine envelope.

## Recommendation

Retain the signed conventional principal profile and effective
linear order/full stability polynomial, with coefficient leakage
and implementation-conditioned arithmetic measures separately.
The full analytic-jet minimax curve has exact, useful mathematical
content and a certified finite-radius evaluation method. The
linear exact-increment envelope is likewise a natural conditional
diagnostic. Neither justifies a new universal scalar default:
the norm, derivative class, radius, actual field geometry and
relative normalization matter. A known derivative profile and
actual signed multi-grade contraction are contextual, not
intrinsic tableau-only measures.

## Reproduction

With gmpy2 2.3.2 and python-flint 0.9.0 installed, run reproduce.sh
with the absolute path to the research directory. It reuses the
published linear-relative-envelope and memory-electrodiffusion
holdout siblings, checks pinned source hashes, computes interval
certificates in fresh scratch, checks the deterministic uncompressed
data hashes and executes secondary validations. The new data
contains no duplicate original ODE solutions. The two main
replays are numerical/exact-arithmetic, not Lean code.
