# Analytic structural signatures, and how much structure predicts RK rankings

This is a **re-analysis of the same 315 previously tested equation formulations**. It adds zero application samples, zero parameter regimes and zero ODE solves. A polynomial-only classification ignored genuine mathematical distinctions in circuits, mechanical systems and time-dependent forcing. We now distinguish many of these without claiming a general algorithm for equivalence of ODEs.

|Among the 297 candidates left after declared family merges|Result|
|---|---:|
|Previously classified polynomial / strictly rational representatives|192 in total¹|
|Previously distinguished polynomial / strictly rational shapes|141 / 38 = 179|
|Previously unresolved candidates|105|
|Newly classified analytic representatives|60|
|New analytic signatures: dependence by coordinate and primitive|55|
|New analytic signatures: with pairwise interaction refinement|60|
|Combined **coarse / refined** signature count|**234 / 239**|
|Still unresolved (deliberately not counted)|45|

¹ The sum 192 is the prior receipt’s count of representatives; see that receipt for per-collection counts. There is no suggestion that 239 is the true number of scientific mechanisms, independent perturbation directions, or applications in the world. All counts are **relative to this finite inventory, its named family crosswalk, and the specified coordinates**.

## Algebra and equivalence actually checked

On the already-unclassified rows, accept finite rational expressions in the state and time, and in exponentials of **affine** forms. This includes sin, cos, tan, sinh, cosh and tanh, which are rewritten exactly, not treated as distinct pieces of syntax. For each coordinate and separately for real and oscillatory frequencies, choose a common frequency generating that coordinate’s rational lattice. Zero frequencies and constant phases are treated separately. At most one real frequency lattice and one pure-imaginary lattice per coordinate are admitted; each may be expressed in rational units or in rational multiples of π. Reject noncommensurate frequencies, unsupported constant arithmetic, nesting, variable square roots/powers, piecewise functions, or excessive symbolic expressions rather than treating their printed strings as unique.

Introduce independent variables for the ordinary coordinates and for exp(a x) and exp(i b x), omitting unused generators. In this extension, reduce the **whole** rational component by its polynomial gcd over the algebraic coefficient field. Scalar π can be represented as a transcendental constant only when not mixed with unsupported exponential constants. Rational constant shifts within an exponent use two additional constant generators as needed. Their independence over the algebraic numbers follows from Lindemann–Weierstrass: a polynomial relation would be a nontrivial algebraic linear combination of exponentials of distinct algebraic numbers. Rational-π phase shifts in a small supported set are handled as exact roots of unity.

**Why the change of variables is sound.** A polynomial identity in x, exp(a x), exp(i b x), with nonzero real a,b, would give a linear combination of exponential functions exp((ma+i nb)x) with polynomial coefficients. Their exponents are distinct and such exponential polynomials are linearly independent (apply constant-coefficient differential operators to annihilate all but one exponent). Apply the same argument coordinate by coordinate. Thus a remaining exponential generator really makes a component nonrational in the original variables. No numerical function samples decide equality. The method recognizes algebraically equivalent admitted descriptions even when written in different trigonometric forms.

The **coarse signature** records each component’s reduced numerator and denominator degree in each ordinary coordinate, and whether each associated real or oscillatory exponential generator occurs. Simultaneously permute the state labels and output rows, leaving time fixed, and canonicalize as in the prior audit. For dimension >6, use sorted row/self/other profiles, a weaker necessary invariant. This intentionally forgets coefficients, detailed frequencies and more of the function. Distinct signatures are sound differences under state-coordinate permutations and nonsingular diagonal coordinate/time scalings (between descriptions in the admitted class); equal signatures do not suffice to call two ODEs equivalent.

The **refinement** computes only for the four coarse collision classes. In each component and each pair of distinct original coordinates j,k (possibly time), ask whether any mixed partial derivative in the *lifted rational expression* is nonzero, using one generator from each coordinate group. This tests additive separability in the lifted rational function over those two groups; it is not a finite-difference threshold. Within-group generator inversion, rescaling or changes of lattice units preserve this criterion. Re-canonicalize this interaction array jointly with the coarse profile. The nine representatives in the four tied coarse blocks then have nine different refined flags. For example, y′=cos(t)y and the forced Prothero–Robinson y′=−sin(t)−κ(y−cos(t)) both depend on y and on unit-circle time exponentials. **Only the first has time multiplying the state**. This qualitative difference is useful to RK elementary-differential analysis.

The full 239 is not invariant under nonlinear state coordinates (e.g. an exponential scalar field can become constant after nonlinear reparameterization), arbitrary affine mixing, arbitrary time changes, or inserting a phase-state clock. Source-provided numerical parameters are fixed; setting one to zero may change its support within a larger family. We report the 234 coarser count alongside the 239 finer one to make the effect of our declared convention visible. Remaining 45 cases include noninteger algebraic powers, composite nonlinear exponentials, switched/friction laws, unsupported transcendental coordinate maps and grammar limits. **Unknown is not a new signature.**

## Checks independent of the reported count

All 60 analytic representatives replayed under coordinate reversal, mixed signed state scalings and time scaling. All nine members subject to interaction refinement also retained their exact refined keys. Nine adversarial unit checks cover angle addition, cancelling sin²+cos², rational factors split over √2, a removable trigonometric singularity, rewriting shifted tanh as an exponential quotient, and cases which should stay different. Two 50-decimal checks of each rational embedding against the source expression passed; largest relative discrepancy in the transformed trials was <7.5×10⁻⁵². Apparent formal equality is as an identity on the shared regular domain; removable singularities and source-restricted branch conditions still have to be tracked for numerical integration. The algebraic reductions and proofs, rather than high-precision agreement at two points, justify the fingerprints.

## Does an equation signature determine numerical accuracy?

No. Holding to the **same ten published fifth-order tableaux** with complete data on all 315 rows, select one observed representative per refined signature. Across 239 signatures, there are only **115 different complete method rankings** (114 if the last rather than first representative of each shared signature is used). The commonest ranking occurs on 37 templates. Two distinct templates disagree on a median **5 of 45 method pairs**. In the other direction, the 20 available pairs of distinct representatives with the *same* structural signature disagree on a median **3½ of 45** and as many as 16 of 45. Some such pairs come from different protocols. These are descriptive counts, not independent pairs; changing state, scale, coefficient or problem protocol can change the ranking. They show concretely why a new equation structure is neither necessary nor sufficient for a new accuracy ranking. A common ordering also does not mean common absolute errors; and 115 orderings is not a PCA dimension or number of independent accuracy axes.

The comparison uses exact principal coefficient norms on DETEST, the finer-mesh local estimator on dysts, small-step local truncation for the applied/Earth/spatial/gap sets, and first-step truncation from the trajectory study. No absolute errors are compared across protocols. Same-signature controls and within-source summaries are archived in empirical-coverage.json. All ten-way orderings for these representatives remain strict for the supplied relative tie-sensitivity checks. Much of the catalogue has a chaos-selection bias; use the independent matched-polynomial validations for choosing between tableau metrics.

## Replay

With standard Python, SymPy, and the prior packets at their indicated locations, use the *pinned dysts wheel without installing it*. Its SHA-256 is checked before reading its mathematical data. The scripts neither import the package nor run its code. Set the following paths:

    set -- --census ../erk-accuracy-measures-structure-census \
      --gaps ../erk-accuracy-measures-gap-holdout \
      --application ../erk-accuracy-measures-application-atlas \
      --trajectory ../erk-accuracy-measures-high-order-trajectory \
      --wheel /path/to/dysts-1.0-py3-none-any.whl
    python -B exp_census.py "$@"
    python -B analytic_audit.py "$@"
    python -B interactions.py "$@"
    python -B empirical_coverage.py --census ../erk-accuracy-measures-structure-census --gaps ../erk-accuracy-measures-gap-holdout

The primary, unrefined and refined compressed records are tiny. A few larger formulas have documented conservative size guards. No tested row needed to time out in this replay; slow hardware may need longer resource ceilings. performance-inputs.json.gz is the compact ten-method validation input; performance_extract.py documents and can rebuild it from the prior numerical outputs. Parameter variations or alternate algebraic spellings never create new data.
