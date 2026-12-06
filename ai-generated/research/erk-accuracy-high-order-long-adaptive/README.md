# Prospective adaptive work–accuracy study of higher-order ERK methods

This packet asks whether the previously studied tableau-intrinsic principal
error norms also predict **adaptive work**. It tests the same frozen method
and problem panel with a single documented, common step-doubling
implementation, separating exact-intended truncation, coefficient conversion,
and finite-precision arithmetic. The actual target is achieved endpoint
error versus **all RHS evaluations**, including rejected attempts.

**Main conclusion:** a large principal defect helps identify extravagant
methods in the pooled panel. Among the comparatively ordinary external
high-order families, neither the conventional Euclidean norm nor the
unscaled maximum norm improves upon a simple stage-count cost prediction.
An independently derived exact-flow control also exposes a precision
failure of the step-doubling estimator; smaller requested tolerance need
not yield smaller actual error. These are conditional experimental results,
not a new universal accuracy score.

## 1. Design and definitions

The design was frozen before the runs (SHA-256
`1dc798fb40a11b760246e2cabbde1c95e9e4374345ea3918cbd2eb1068213f81`).
There are 17 intended exact order-5, 6, 9–12 ERK tableaux:
the Dormand–Prince 5 method, two independent order-6 methods,
Sharp9, Tsitouras9, Curtis10, Feagin10, Ono10, He–Huang QD10,
Stepanov10, the internal minimum-stage order-11 method, two related
order-11 exact tableaux with the same stability polynomial,
Feagin12-nearby, Ono12, He–Huang QD12 and the internal 20-stage
order-12 witness. The Feagin12-nearby method is an independently certified
nearby exact member, not an assertion that the published decimal
coefficients are exact. Their order and exact coefficient pedigrees are
from the pinned preceding packets. The equal-R signed25 and weighted23
methods are **one construction family**, excluded as independent-family
comparisons of each other. The Dormand–Prince and Verner order-six
pair has independent pedigrees (both eight stages).

The nine previously registered benign ODE formulations, each with one
frozen state, are OU second moments, two coupled structural modes,
separate-field DC machine, Rosenbrock gradient flow, noncommuting
time-dependent linear dynamics, Cattaneo flux memory, closed
Becker–Döring cluster balance, periodic Cahn–Hilliard semidiscretization,
and a Brockett double-bracket flow. The horizons are four times the
earlier embedded-adaptive study's horizons, as listed in design.json.
These are **zero new distinct ODE formulations and zero new method
families**, not an application census. They are modest smooth horizons,
not a claim about asymptotic long-time or high-dimensional performance.

There are 11 format/tolerance combinations: MPFR significand bits
24 at absolute local RMS tolerances \(2^{-20},2^{-32},2^{-44}\), and
bits 53 and 113 at those and \(2^{-56}\). MPFR's broad exponent range,
separate operations and nearest-even rounding are fixed; this is
not a native IEEE or FMA experiment. The same autonomous polynomial
RHS operation DAG from the preceding study is used. Explicit time is a
state with derivative one in the nonautonomous model; it is excluded from
the physical RMS norm, but its stored arithmetic is not removed.
All initial components and all macro/half steps are exactly representable
at every tested precision. There is no input or grid-representation error.
The models' different physical scales are not declared equivalent:
all error comparisons are **within the same model and horizon**.

For a step \(h\) from the current represented state, use one full step
and two successive half steps of the same tableau. Let
\(\boldsymbol\Delta,\boldsymbol\Delta_1,\boldsymbol\Delta_2\)
be the computed increments. The higher-accuracy output is **the two-half-step
output**, not an extrapolation. The estimate used for acceptance is
\[
e=\frac{\|\boldsymbol\Delta_1+\boldsymbol\Delta_2-
                 \boldsymbol\Delta\|_{\mathrm{RMS}}}{2^p-1}.
\]
The increment sum/difference and squared-RMS comparison are performed
exactly on the represented values; this avoids additional rounding only
in the estimator's formation. The final-state difference is a diagnostic,
not a second controller. The controller requests the next step using
\(0.9(\tau/e)^{1/(p+1)}\), clamped between 1/5 and 5 on a dyadic
lattice of \(2^{20}\) ticks over the horizon. Initial macro step is
one quarter of the horizon, with exact integer nearest-even rounding
and final clipping. A rejection strictly shrinks the step; numerical
guard failures use factor 1/5, with partial RHS cost included.
The controller has no fitted or method-specific tuning.

The traversed stage count \(s\) is one plus the last nonzero output
weight's zero-based index; all preceding stages are evaluated.
Full step and first half share their initial derivative. Rejected
same-state attempts also reuse that derivative. Thus a normal trial
costs \(3s-1\) or, on a retry, \(3s-2\) RHS evaluations. No FSAL
reuse across accepted outputs, dense interpolation, or internal
stage elimination is assumed. The cap is 4096 actual RHS calls.
A failed/incomplete trajectory is not assigned an artificial endpoint
error. The fixed emergency magnitude guard \(2^{128}\) is for runaway
arithmetic only.

This is a controlled comparison, not a benchmark of the authors'
optimized embedded solvers, PI controllers, or dense-output features.
A particular implementation, method pedigree, tolerance scaling and
controller matter in practice.

## 2. Error channels and verification

For each completed trajectory, replay its **actual accepted mesh**
with the intended coefficients at 256 bits (I), and the coefficients
independently rounded to the target format at 256 bits (C). Compare
the actual target-precision output F and a rigorous endpoint
enclosure of the exact ODE flow. The differences I−truth,
C−I and F−C separate truncation, coefficient conversion, and arithmetic
for the **realized mesh**, not the effects of coefficient/arithmetic
changes on selecting that mesh. Their signed sum telescopes exactly
for the represented endpoint vectors. I and C are high-precision
numerical proxies, rather than claims of exact arithmetic of
every nonlinear discrete map. The truth-centered endpoint intervals
for F are rigorous, with directed norm rounding and reference radii.
The tightest completed q113 runs were independently rechecked
at 320 bits for I and C; 260 map checks pass, maximum component
difference \(2.70\times10^{-71}\).

References are extended from pinned earlier exact polynomial Taylor
residual tubes, restarting from the exact initial state with stronger
certificates where necessary. The two analytic-control models have
rigorous Arb closed-form or matrix-exponential references, with
independent precision/mesh checks. All nine reference radii are
less than \(10^{-54}\). For OU, the numerical reference uses
an augmented affine matrix exponential while the local true-flow
control separately uses the damped oscillator fundamental matrix
and covariance propagation. The other control uses the exact
solution of its noncommuting time-dependent system. Each local true
error is the exact physical-component flow error from the represented
start of that accepted macro step, including its represented clock.
Every reported local tolerance exceedance is certified from a lower
norm bound, not numerical comparison of two approximate solutions.

Both algebraic and enclosed coefficients use certified rounding;
the sole inconclusive tiny tap of the exact 17-stage order-11
tableau is not assumed to be zero. For that tap the code bounds
its product with the already-evaluated slope and checks that the
perturbation cannot alter the nearest-even row accumulator or
the resulting state addition. All 44,850 recorded margin checks
pass, with minimum log2 safety margin 392.72. The prescribed
zero surrogate thus makes no difference to those represented
computations.

Independent checks:
- 1200 high-precision controller comparisons, plus exact ties and clamps.
- All 1683 observation rows, cost/tick accounting; all 1444 completed
  endpoint interval inequalities and the exact signed difference identity.
- An independent **rational integer-quotient RNE interpreter** on all
  completed runs at the frozen loosest tolerance (all methods,
  models and formats): 457 exact endpoint matches, 4886 half steps,
  87,900 independent RHS replays, 1050 independent tiny-tap margins,
  and 1620 independent rounding tests. This replays the accepted
  mesh, not independent adaptive-control decisions.

There are 1683 planned runs; 1444 finish, 239 exhaust the RHS budget.
The actual work is 1,951,181 RHS calls, of which 318,028 are in
rejections, including 3852 guard-failure partial calls.
There are 45,591 attempts and 38,834 accepted macro steps.
All 1444 completed trajectories have all three channel proxies
and a certified actual endpoint-error interval. No accepted particle
balance state has a negative component in this panel.

## 3. Predicting work from principal defects

If a local error is asymptotic to a nonzero coefficient times
\(h^{p+1}\), the step needed for a tolerance \(\tau\)
scales as \(\tau^{1/(p+1)}\). This motivates, without any fitting,
the following **within-order** cost-ratio predictions:
\[
(3s-1)\left(\max_{|t|=p+1}
      |t!\,\mathbf b^T\!\boldsymbol\Phi_t(A)-1|\right)^{1/(p+1)},
\]
or replace the maximum unscaled defect by the conventional Euclidean
principal error norm. The latter uses the actual elementary differential
coefficient
\[
\frac{\mathbf b^T\!\boldsymbol\Phi_t(A)-1/t!}{\sigma(t)}.
\]
These are only cost proxies: neither includes the contraction of the
signed defect vector with the ODE's derivatives, changing step sizes,
or rejected work.

Predictors are compared with equal cost and the simpler cost proxy
\(3s-1\). For each completed independent-family, same-model,
same-order, same-format/tolerance pair, compare the predicted log
ratio with the actual log RHS-cost ratio. The no-fit skill is one minus
the weighted squared residual divided by the weighted squared actual log
ratio. Zero is equal-cost prediction; negative is worse than equal cost.
The weighting balances domain, model, available tolerance/format
and same-order blocks, and gives pairs equal weight within each block.
Missing/incomplete comparisons are omitted, and the comparison
counts are retained. This is not a fitted regression R-squared,
PCA fraction, or number of independent systems. Domain omission
sensitivity is reported in the summary.

| Format / panel (p≥9) | Stage only | Unscaled max | Conventional L2 |
|---|---:|---:|---:|
| 24 bits, all | 0.036 | 0.083 | 0.230 |
| 53 bits, all | 0.288 | 0.729 | 0.756 |
| 113 bits, all | 0.318 | 0.744 | 0.763 |
| 113 bits, external exact pedigrees | 0.273 | −0.206 | −0.181 |
| 113 bits, external, tolerance \(2^{-44}\) | 0.273 | −0.240 | −0.242 |
| 113 bits, external, tolerance \(2^{-56}\) | 0.303 | −0.138 | −0.133 |

The q113 panels have 659 and 490 available completed pair
comparisons, respectively. Independent-family ranking concordances
for the external-only panel are 0.772 stage-only, 0.447 unscaled
max and 0.467 conventional L2. All six leave-one-domain-out
versions of that external-only panel retain negative norm skill.
The apparent pooled benefit of the norms is largely driven by the
inclusion of much more ill-conditioned, large-defect designs.
Thus the aggregate covariance across coarse method quality should
not be interpreted as the ability to rank strong candidate tableaux
by work. Even at high precision and close tolerances, intrinsic
norms alone are not good cost predictors on this external panel.

In contrast, for the autonomous affine OU model, compare
independent families of the same nominal order and the same
first nonzero chain-error grade. Use the first actual scalar Taylor
coefficient defect and its grade, rather than all-tree norms.
At q113, the no-fit chain cost skill is 0.756 (pair concordance
0.927; 76 comparisons), against 0.587 stage-only, −0.841
unscaled all-tree maximum and −1.081 conventional L2.
This control explains why the error component visible to a problem
matters more than an all-tree magnitude.

The adaptive mesh can interact nonlinearly with method choice.
In exact arithmetic, identical stability polynomials imply identical
one-step maps for the affine OU system (including its constant
augmentation), so the exact step-doubling estimator, accepted mesh
and endpoint are identical. The exact rational control achieves
this equality at all four tested tolerances for each naturally
same-R pair. The stage-cost difference of the related p11 methods
remains: at \(2^{-56}\), signed25 needs 1331 versus weighted23's
1223 RHS calls for the same exact mesh and endpoint.
The two independent p6 methods have equal stage cost.
All eight q113 pair/tolerance affine experiments match their
exact affine meshes. This equality breaks at lower precision and on
nonlinear equations. Across eight non-affine models at q113 and
\(2^{-20}\), weighted23/signed25 intended endpoint-error ratios
range from 0.117 to 6223 despite the same stability polynomial
and the same local tolerance. At \(2^{-44}\), on the seven
jointly completed non-affine cases, the range is 0.0179–11.96.
These comparisons vary realized mesh as well as nonlinear method;
they are not fixed-mesh estimates of principal residuals.

## 4. Why the estimator can miss lower-order leakage

For any Runge–Kutta map, including exact arithmetic on its stored
coefficients, write its local defect
from the exact flow in a neighborhood of the starting point as
\[
\boldsymbol\Psi_h(\mathbf y)-\boldsymbol\varphi_h(\mathbf y)
=h^r\mathbf d(\mathbf y)+O(h^{r+1}).
\]
Here the expansion has no lower-degree terms throughout the
neighborhood, the remainder is locally uniform, and
\(\mathbf d(\mathbf y)\ne\mathbf0\) at the starting state.
An accidental cancellation at a single point is insufficient for
this conclusion. For a smooth field and smooth defect coefficient, one full step
has leading defect \(h^r\mathbf d\), while two half steps
have leading defect \(2^{1-r}h^r\mathbf d\). This follows by
composition and the fact that the exact-flow derivative tends to
identity as \(h\to0\). Consequently the usual order-p
step-doubling estimate, divided by \(2^p-1\), has asymptotic
ratio to the actual error of the accepted two half steps
\[
\frac{2^{r-1}-1}{2^p-1}.
\]
It tends to one when \(r=p+1\), but is less than one if a
rounded tableau's effective grade drops to \(r\le p\).
For \(r=1\) the leading consistency defect cancels completely
from the estimator. This is a statement in exact arithmetic on
the **stored coefficients** and does not depend on additional
arithmetic roundoff.

For example, the independently rounded q24 Stepanov10 coefficients
have \(\sum_i \hat b_i-1=2^{-27}\) exactly. For the scalar constant
RHS \(y'=1\), exact arithmetic with those coefficients produces
identical full- and two-half increments at every step, but an
error \(2^{-27}h\) over one step. Thus a zero estimate can
coexist with a genuine local error already before arithmetic
rounding. This manufactured test is an algebraic explanation, not
an added application count. The stored coefficient defects of all
tested methods are in rounded-leakage.json. Arithmetic rounding
only adds more possible estimator/true-error discrepancies.

The two independent analytic-flow controls give the following counts.
Only high-order (p≥9) runs are included in this table:

| bits | tolerance exponent | Certified accepted local exceedances / all accepted | Median of per-run median estimate/true error |
|---:|---:|---:|---:|
| 24 | 20 | 102 / 151 | 0.00163 |
| 24 | 32 | 579 / 579 | 0.000580 |
| 24 | 44 | 1320 / 1320 | 0.000000788 |
| 53 | 20 | 6 / 83 | 0.989 |
| 53 | 32 | 14 / 127 | 1.107 |
| 53 | 44 | 44 / 239 | 1.044 |
| 53 | 56 | 603 / 604 | 0.0173 |
| 113 | 20 | 6 / 83 | 1.073 |
| 113 | 32 | 14 / 127 | 1.106 |
| 113 | 44 | 3 / 238 | 1.073 |
| 113 | 56 | 0 / 481 | 1.028 |

These are correlated steps inside trajectories, not independent
experiments. The summary additionally reports per-trajectory exceedance
fractions, all 28 high-order runs in each cell, and completion counts.
No local error comparison in this table was interval-ambiguous.
At 24 bits / \(2^{-44}\) none of those trajectories completes
within the budget, and 365 accepted steps have zero final-state
difference but nonzero increment estimator (illustrating why those
two numerical conventions must not be conflated). At high precision
the method is asymptotic; at coarser steps, even exact intended
order need not make the estimator a rigorous error bound.

## 5. Achieved endpoint targets and diminishing returns

At q24, of 129 adjacent tighter-tolerance comparisons between
two completed trajectories, all 129 intended-truncation proxies
decrease. But 47 actual endpoint errors **increase while the work
increases**, with certified interval separation. Another 151
transitions lead from a completed to an incomplete trajectory.
At q53 the tightest tolerance \(2^{-56}\) leaves arithmetic the
largest of the three proxy channels in 99 of 124 completed cases,
coefficient leakage in 18, and truncation in only seven. Its
median actual endpoint error is 12.875 times the requested local
tolerance. In q113 all 130 complete tightest cases are still
truncation dominated, with median endpoint/local ratio 1.228.
Local tolerance is not the same mathematical quantity as endpoint
tolerance.

For each model and format, retain the nondominated sampled points
in actual RHS cost and certified endpoint-error bounds. Dominance
uses interval separation and does not assign nonexistent endpoints
to failed runs. Separately, for each prescribed **endpoint** target,
report the minimum observed work among runs whose upper endpoint
error bound meets that target (irrespective of which local
tolerance they requested).

At q24 all nine models attain the loosest endpoint target but
none attains the two tighter targets. At q53 the first three
targets are attained by some method on all nine models; only
one model attains the tightest endpoint target. At q113 eight
of nine attain that tightest target. Across the 36 q113
model/endpoint-target blocks, the minimum-stage order-11 witness
is the cheapest sampled order-11 choice in 29 (three for signed25,
four no qualifying order-11 choice). The order-12 upper20 witness
is cheapest at its order in only eight: Ono12 obtains 12.5,
He–Huang QD12 9.5, Feagin12-nearby four; two blocks have no
qualifying order-12 choice (ties allocated fractionally).
This is an observed finite panel, not an optimum over all
controllers, tolerances or all RK tableaux.

In particular, neither minimum stage count nor minimum principal
norm alone guarantees practical work–accuracy superiority. The
stable choices remain signed principal error information, explicit
format leakage and implementation-conditional arithmetic diagnostics,
with real work–accuracy experiments when comparing families.
No new scalar or fitted aggregate is recommended from this test.

## Reproduce

Run `bash reproduce.sh /absolute/path/to/ai-generated/research`
from this packet, with gmpy2 and python-flint installed (see
environment.txt). It creates a fresh scratch directory, reconstructs
the prior adaptive endpoint prefix using its pinned source (not a
private cache), regenerates certified references, simulates the
entire frozen panel, analyzes it, checks the independent rational
replays and compares all expected file hashes. The compact observation
file stores accepted integer meshes, work and rejection counts, exact
represented endpoint vectors, signed channel magnitudes, and certified
actual error intervals. There are no duplicate earlier raw solve
data in this packet.

This is a numerical/exact-arithmetic research result, **not a Lean
formalization** or a stage-count improvement.
