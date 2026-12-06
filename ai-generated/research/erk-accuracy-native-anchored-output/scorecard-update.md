# Accuracy scorecard: consolidated recommendation after the new validations

This is an update to the earlier
[scorecard synthesis](../erk-accuracy-scorecard-synthesis), not a
new fit, ODE count or replacement of its evidence. The additional
exact high-order methods, actual-format storage experiments, Euclidean
minimax analysis and native arithmetic interventions strengthen the
separation of error mechanisms. They do not support a universal
weighted accuracy index.

## What to report at a glance

Keep stage count \(s\), exact order \(p\), and the four already
agreed absolute-stability measures (negative-real-axis reach,
imaginary-axis reach, left half-disk radius, tangent-disk radius).
The following is the smallest accuracy scorecard still justified by
the present evidence.

**1. Generic smooth truncation.** Store the signed principal
rooted-tree residual vector, with its relative (unscaled) and
conventional representations:

\[
 r_t\coloneqq t!\,\mathbf b^T\!\boldsymbol\Phi_t(A)-1,\qquad
 e_t\coloneqq\frac{r_t}{t!\sigma(t)},\qquad |t|=p+1.
\tag{1}
\]

Here \(\sigma(t)\) is the tree symmetry factor; \(e_t\) multiplies the
ordinary elementary differential in the principal B-series error.
For the primary scalar retain the simple existing recommendation

\[
 D_\infty\coloneqq\max_{|t|=p+1}|r_t|.
\tag{2}
\]

Add the conventional 2-norm \(\|\mathbf e\|_2\) when familiar
literature comparisons require it, and the relative 2-norm
\(\|\mathbf r\|_2\) where magnitude prediction matters. These are
different summaries of the same residual, **not three independent
accuracy axes**. Neither the order conditions nor the ability to
construct an isolating polynomial ODE canonically selects a geometry
on elementary differentials: coordinate scaling reproduces alternative
normalizations. The preference for the relative maximum is an
empirical and interpretability choice, not a universal theorem.

**2. Linear truncation.** Retain the linear order and magnitude of
the first omitted Taylor coefficient of the stability polynomial,
expressed in the same relative convention:

\[
 \ell\coloneqq\max\{j:R(z)-e^z=O(z^{j+1})\},\qquad
 D_{\rm lin}\coloneqq
 \left|(\ell+1)!\,\mathbf b^T\!A^\ell\mathbf1-1\right|.
\tag{3}
\]

The stability polynomial determines both, so this need not be a
duplicated independent computation. The extra information matters
because purely linear autonomous ODEs see only chains; nonlinear and
near-affine systems do not see the same mixture of tree defects.

**3. Actual coefficient conversion.** Specify the intended storage
format and arithmetic expression. For \(q\)-bit independent conversion
(and any explicitly specified alternative mathematical stored map),
record the leading affected grade \(k\) and its signed residuals
in units of \(u=2^{-q}\):

\[
 r_{t,q}\coloneqq
 \frac{t!}{u}\left(
 \widehat{\mathbf b}^{T}\!
      \boldsymbol\Phi_t(\widehat A)
 -\mathbf b^T\!\boldsymbol\Phi_t(A)\right),\qquad
 k\coloneqq\min\{|t|:r_{t,q}\ne0\},\qquad
 M_q\coloneqq\max_{|t|=k}|r_{t,q}|.
\tag{4}
\]

When all elementary weights agree there is no leading affected
grade and the magnitude is zero. For exact intended high-order
methods converted to dyadic tableaux, \(k\le3\): the third chain
requires \(1/6\). At grades 1, 2 and 3 every tree has
\(t!\sigma(t)=k!\) (at grade three, the chain has factorial 6 and
the two-leaf tree has factorial 3 and symmetry 2). Thus the relative
and conventional leading coefficient magnitudes differ by the
common factor \(k!\); they have **identical rankings within the same
leading grade**. This removes an unnecessary normalization choice
for this particular leading-leakage diagnostic: the previously defined
conventional magnitude is simply multiplied by \(k!\) to obtain
\(M_q\), so no extra scorecard column or new default is needed. The full signed
grade profile remains useful where the leading grade alone cannot
explain a finite-step comparison. Different grades cannot be
combined by magnitudes alone without step and derivative scales.

The exact perturbation Jacobian norm and its sparse spine restriction
are optional worst-case conditioning certificates, not additional
default scores: they bound admissible coefficient perturbations rather
than predicting deterministic RNE errors on a particular problem.
Likewise the raw relative norm of rounded coefficients is not a
sound substitute for the elementary-weight leakage.

**4. Arithmetic of a stated implementation.** No problem-independent
scalar has survived as a reliable universal ranking of realized
floating-point error. If the reference implementation is fixed to
direct Butcher form with a specified arithmetic model, retain the
small-step energy \(K_0\) already defined in the
[earlier synthesis](../erk-accuracy-scorecard-synthesis#1-recommended-definitions),
and its output, stage and slope-store components. Label it as a
conditional test score, not an intrinsic mathematical tableau
property. For real finite-step problems a Jacobian/operation-sensitive
energy or actual ensemble arithmetic RMS is more informative. Do not
add a universal default merely by choosing a particular FMA or
anchored-output representation. These are exact-equivalent
mathematical methods with different finite arithmetic.

There is no reason to add each auxiliary norm, minimax envelope,
internal polynomial or stability coefficient as a new scorecard
column. Keep richer data available for close decisions and specialised
uses.

## Why these choices, quantitatively?

The strongest direct no-fit generic truncation comparison still uses
ten published fifth-order formulas on 74 application formulations.
With the equal-error baseline for weighted pairwise log magnitudes,
the conventional 1-, 2-, infinity-norm skills are .71791, .77716,
.78832; relative/unscaled skills are .76601, .80905, .80634.
Relative infinity-norm concordance is .90911 and relative 2-norm
concordance .89810. Source-specific rankings can reverse, and
matched-stability-polynomial comparisons among disjoint construction
pedigrees have much weaker scalar skill. This is why signed residuals
must be retained. On the same-polynomial p4 panel, static norms rank
actual truncation only around .53, whereas contraction of the signed
principal B-series coefficient with the actual problem derivatives
ranks .971/.986 at the two mesh levels. See the
[normalization and variance comparison](../erk-accuracy-measures-earth-applications/VARIANCE-AND-NORMS.md)
and [family-geometry studies](../erk-accuracy-measures-family-comparison-geometry).

The earlier rank-profile PCA's first three directions account for
80.52% of within-order standardized rank-profile variation, and
89.71% of corresponding log-profile variation, on the 64-application
panel. Those are compression fractions, **not** the fraction of
real-world variance explained by our scores. Only the first two rank
components and the first log component exceed the blocked permutation
cutoff. The three-factor representation is useful but not proof
of three independent population accuracy axes. The no-fit scores
above, and held-entire-family/source evaluations, answer genuinely
different prediction questions.

Actual coefficient leakage has strong predictive evidence in its
valid asymptotic regime. The first-grade and exact-size descriptor
works when methods have the same leading grade; on the broader
external application study the no-fit same-leading-grade positive
log-ratio skills were .910/.918/.947/.965 by orders five through
eight, with uneven coverage. Exact binary phase rank reversals
show why a precision-independent coefficient score cannot replace
the format-specific profile.

The two new storage interventions reinforce this interpretation.
[Discrete consistency-preserving rounding](../erk-accuracy-consistency-preserving-rounding)
found global minimax relative repairs for every inconsistent
53-bit tableau in the 67-literal-method catalog. Its median
perturbation cost is \(1.2683u\); pure coefficient error has median
ratio .02724 to independent rounding. Nevertheless, arithmetic
error and final stored-step error have medians approximately one.
[Anchored output](../erk-accuracy-consistent-output-difference-form)
changes only the first elementary weight, can require an implicit
nonrepresentable first coefficient, and may alter its relative
value by millions of units roundoff. Pure coefficient error is
as good in median as the discrete optimum while higher elementary
weights are unchanged. This is direct evidence against trying to
select numerical accuracy by a raw norm of coefficient changes.

For arithmetic, the frozen expected-energy studies distinguish
rooted-tree storage leakage from direct-Butcher stage and output
formation. On the 43-model fifth-order state-ensemble study, the
simple theoretical small-step energy had no-fit paired log-RMS
skill .8253, but on only nonnegative-weight ordinary methods the
skill was poor: their errors differ too little for an intrinsic
score to rank reliably. The actual hardware interventions make
this distinction sharper. The new anchored representation improves
native conditional formation RMS by roughly 37–39% in the separate
policy and increment arithmetic by about 18%, with material
arithmetic improvement in more than 83% of weighted cells.
The median stored-state error does not improve, and the median
trajectory endpoint error does not improve at any tested length,
format or policy. An exact midpoint counterexample rules out
universal monotonic improvement. Arithmetic of the implementation
is a real independent mechanism, not a reason to add a universal
fifth intrinsic scalar.

Finally, the recent independent exact p10–12 tableau reconstructions,
the [minimum-stage order-eleven comparison](../erk11-min17-accuracy-stability)
and the [20-stage order-twelve comparison](../erk12-current-upper20-accuracy-stability)
provide an important warning: exact minimal stage count and
numerical usefulness are not the same property. The latter
order-twelve formula has huge internal coefficients and is
oftentimes disastrously inaccurate compared with independent
order-twelve families. The anchored change improves its conditional
output but barely changes its full arithmetic error, demonstrating
why stage conditioning cannot be inferred from output weights alone.
The Euclidean minimax and exact near-order studies further show
that attractive limiting truncation profiles can coexist with
escaping coefficients and unfavorable finite-precision behavior.

## Residual uncertainty and priorities

The existing support is strong enough to keep the small scorecard
above, but not to declare an intrinsic norm uniquely best.

* There is still no population distribution of actual ODE workloads.
  The structural census deliberately distinguishes equation mechanisms,
  signatures, variants, states, precisions and method pedigrees;
  none of these counts establishes probabilistic representativeness.
  New precision and implementation experiments here add no equation
  structures.
* Independent method families remain sparse, especially high-order
  practical families with similar stability polynomials and different
  nonlinear signed residuals. Related formulas, extrapolation
  sequences and convex mixtures are controls, not independent
  constructors. Further isolated tests are less informative than
  well-matched independent families.
* The hybrid event-localization, long-time observable, geometric/
  continuum, high-dimensional, boundary-order-reduction and embedded
  adaptive studies now cover several previously missing mechanisms.
  They are still separate fixed protocols with limited overlapping
  exact references, rather than a unified representative
  adaptive/global benchmark. Broader nonnormal, stiff and spatially
  refined trajectories at fixed accuracy/work, nonautonomous forcing,
  and phase/invariant/observable error are the principal gaps.
* At small step sizes arithmetic and coefficient errors can dominate
  principal truncation; at long times correlations, final storage
  and global cancellation can dominate local formation improvements.
  Hardware, coefficient expression, FMA, storage schemes, and
  adaptive logic must be explicit in any predictive claim.
  Deterministic RNE does not justify a universal \(\sqrt N\) law or
  a precision-independent ranking.

The next most informative validation is prospective whole-pedigree
and whole-domain holdout of actual solver performance at fixed work
or prescribed error, especially for methods with nearly identical
intrinsic scorecards. It should preserve every signed error channel,
use independent references, and compare the four existing accuracy
descriptors before proposing more. The present evidence does not
justify changing the agreed default or multiplying the number of
reported scalar measures.
