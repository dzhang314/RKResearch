# Embedded Runge–Kutta estimators, adaptive work and finite precision

## Main findings

An embedded error estimate generally approximates the **lower-order
output's** local defect, not the higher-order output's defect.
In exact arithmetic there is no universal inequality bounding the
latter by the estimate, even for a stable scalar decay step. We give
a rationally certified example using the familiar Fehlberg 8(7) pair:
the embedded difference is exactly zero at a negative real number
in its absolute-stability region, while the true higher-order
one-step error exceeds 0.0139.

An algebraically equivalent way of computing the estimate, subtracting
the first derivative from every later derivative, eliminates the
first-grade defect caused by independently storing the difference
weights. The actual finite-precision improvement is much smaller
because stage and right-hand-side arithmetic remain. It is not an
intrinsic tableau measure.

Finally, at fixed accepted RHS work, it is natural to consider the
principal error norm raised to the reciprocal of the order, multiplied
by the effective stages per step. This has an exact interpretation on
the manufactured canonical tree tests. On a diverse panel of actual
smooth ODEs, however, the usefulness of particular error norms varies
between orders; we do not adopt a new universal accuracy score.

The study verifies eight authentic rational shared-stage embedded
pairs and tests twelve previously catalogued structurally distinct
ODEs. There are 3,072 actual local maps and 3,072 adaptive trajectories
(3,042 complete), with independent true-flow references. The chosen
models, horizon, tolerances, controller, and arithmetic are fixed and
explicit. No new application census count, hardware precision claim,
stage-count theorem, production-solver ranking, or Lean proof is made.

## 1. What the embedded estimate measures

Let the outputs of a shared-stage pair have weights $\mathbf b$ and
$\widehat{\mathbf b}$, with orders $p$ and $q<p$, respectively.
For one step from the same exact initial value, denote the exact flow
by $\varphi_h$, the two numerical maps by $\psi_h,\widehat\psi_h$.
Define

$$
\boldsymbol\varepsilon\coloneqq\psi_h-\varphi_h,\qquad
\widehat{\boldsymbol\varepsilon}\coloneqq\widehat\psi_h-\varphi_h,\qquad
\boldsymbol\eta\coloneqq\psi_h-\widehat\psi_h.
\tag{1}
$$

Then $\boldsymbol\eta+\widehat{\boldsymbol\varepsilon}=
\boldsymbol\varepsilon$, exactly. If the lower-order principal defect
on this initial state is nonzero, the embedded difference tends to the
negative lower-order defect, with relative discrepancy $O(h^{p-q})$.
It is not, in general, an approximation with effectivity 1 to the
higher-order defect. In rooted-tree terms the elementary weight
difference at grade $q+1$ is precisely minus the lower-order
elementary weight defect there.

### Exact zero-estimator example

For Fehlberg 8(7), the exact scalar stability polynomials obtained from
the rational tableau satisfy

$$
R_8(z)-R_7(z)=
-\frac{z^8}{22574039040}
(325z^4-390z^3-4162z^2+408z-36936).
\tag{2}
$$

The quartic has opposite signs at -3.955092 and -3.955091, so it has a
real root in that interval. Rational interval Horner evaluation
throughout that interval encloses $R_8$ in
[0.0330901544, 0.0330967832]. A degree-40 exponential series and its
geometrically bounded tail enclose $\exp(z)$ in
[0.0191569060, 0.0191569252]. The displayed decimal endpoints are
rounded outward or used descriptively; the certificate stores exact
rational bounds. Thus both outputs at the exact root are stable and
equal, yet their true local error lies between 0.0139332 and 0.0139399.
The estimate is exactly zero.

There is also a completely rational example: take the scalar ODE
$y'=-3.955092y$, $y(0)=1$, with step $h=1$. Both output
multipliers have absolute value less than 1. The embedded difference
is approximately $4.64609125\cdot10^{-8}$, strictly less than
$2^{-24}$. The higher-order output error is greater than 0.01393,
over 200,000 times that tolerance. This is an exact-arithmetic
false acceptance for a simple absolute-error test, rather than an
estimate distorted by roundoff. It does not imply that a normal
controller necessarily proposes this step for any particular initial
value problem, or that the method is usually unreliable.

See `zero-estimator-certificate.json` and `profiles.py` for the
full rational signs, interval arithmetic, and both assertions.

## 2. A simple correction for estimator storage and cancellation

With exact shared stage derivatives $\mathbf k_i$, define

$$
\mathbf d\coloneqq\mathbf b-\widehat{\mathbf b}.
\tag{3}
$$

Consistency gives $\sum_i d_i=0$. Therefore

$$
\boldsymbol\eta=h\sum_i d_i\mathbf k_i
=h\sum_{i>1}d_i(\mathbf k_i-\mathbf k_1).
\tag{4}
$$

The second expression uses the same stages and no extra RHS
evaluations. Independently rounding the exact difference weights to
$d_i^{(m)}$, where $m$ is the binary significand precision, need
not preserve the zero sum. With exact evaluation of the stored
tableau, the centered expression is exactly the direct expression
minus $h(\sum_i d_i^{(m)})\mathbf k_1$. It implicitly replaces the
first weight by the negative sum of the others, without requiring
this sum itself to be representable.

Consequently the first-grade estimator defect is identically zero
for the stored centered representation. For a fixed smooth vector
field on a compact neighborhood, $\mathbf k_i-\mathbf k_1=O(h)$.
Under $O(u)$ coefficient storage perturbations, the centered
storage perturbation is $O(u h^2)$ instead of a possible $O(u h)$;
here $u$ is the unit roundoff. This statement assumes exact
evaluation with the stored coefficients. Independent errors in
computing the stage states and derivatives can still cause
$O(u h)$ arithmetic errors in the actual estimator. Thus removing
a grade of storage leakage does not remove a grade of all rounding.

In the exact audit, seven of eight direct stored difference vectors
have a nonzero first-grade defect at 11 and 24 bits, five at 53,
and six at 113. All centered vectors vanish at grade one and first
fail at grade two in these four formats. No extra tree condition on
the primary or companion output is claimed.

We compare four realizations locally: direct difference weights,
centered difference weights, subtraction of the two rounded
increments, and subtraction of the two rounded final states. The
last of these needlessly loses the resolution of the small increment.

## 3. Frozen experiment

Published exact inputs and provenance are in `tableaux.json`.
Independent exact rational verification covers 807 required rooted-tree
conditions, the first failing grades of both outputs, the leading
embedded weight difference, and the rounded estimator leakage.

|Pair|Orders|Shared stages|FSAL for higher-order output|
|---|---|---:|---|
|Cash–Karp|5,4|6|No|
|Dormand–Prince|5,4|7|Yes|
|Fehlberg|5,4|6|No|
|DVERK|6,5|8|No|
|Dormand–Prince|6,5|8|No|
|Verner|6,5|8|No|
|Fehlberg|8,7|13|No|
|Verner|8,7|13|No|

The primary rational coefficients and the 6(5) and 8(7) companion
weights come from the prior exact inventory
[high-order trajectory packet](../erk-accuracy-measures-high-order-trajectory).
The additional 5(4) companion weights are from the standard formula
implementations: [Cash–Karp](https://raw.githubusercontent.com/boostorg/odeint/master/include/boost/numeric/odeint/stepper/runge_kutta_cash_karp54.hpp),
[Dormand–Prince](https://raw.githubusercontent.com/boostorg/odeint/master/include/boost/numeric/odeint/stepper/runge_kutta_dopri5.hpp),
and [Fehlberg](https://netlib.org/ode/rkf45.f). Only mathematical
coefficient data are transcribed, not external solver source code.
The two outputs of a pair are not treated as independent method
families.

The six discovery equations are Ornstein–Uhlenbeck second moments
(autonomous affine), coupled modal beam, separate-field DC machine,
capacity competition, resonant three-wave envelope, and Rosenbrock
gradient flow. The six whole-formulation holdouts are noncommuting
linear time dependence (augmented clock), Cattaneo thermal flux
memory, Becker–Döring monomer exchange, Cahn–Hilliard periodic
semidiscretization, open four-particle Toda, and Brockett double
bracket flow. These are benign smooth formulations across several
computational and physical disciplines, with exact equations,
source provenance, states and steps frozen before experiments in
`models.json`. They do not constitute a sampled application
population, and "holdout" denotes whole formulations rather than
entirely disjoint broad disciplines.

Local tests use two fixed exactly representable dyadic starts and
four steps, each 8 times smaller than the preceding. The adaptive
tests use the first start, horizon equal to eight times the original
catalogue step, and initial step one fourth of the horizon. Errors
are physical-coordinate absolute RMS in the catalogue's dimensionless
coordinates. The augmented clock component is excluded. That clock is
integrated as part of the state, not computed with an independently
rounded array of abscissae.

### Arithmetic, controller and cost

The actual stages, derivative expressions, and output calculations
use ordered, separate MPFR nearest-even operations with independently
rounded $A,\mathbf b,\widehat{\mathbf b},\mathbf d$. Local tests use
11,24,53,113 bits; adaptive tests use 24,53,113 bits. Initial data
and local steps are exactly representable at these precisions.
MPFR's wide exponent range is used; this is not an IEEE exponent
or subnormal test.

For adaptive trials the primary step is always the higher-order
output. A shared I-controller accepts when the estimator's physical
RMS is at most the tolerance. The next step uses safety 0.9 and
exponent $1/p$, factor clipped to [1/5,5]. Step sizes and elapsed
time are represented on a dyadic grid of $2^{20}$ ticks per
horizon, all exactly representable at the tested adaptive precisions.
Controller norm/step calculation is at higher precision, separate
from the RK arithmetic. The tolerances are $2^{-k}$, with
$k=12,20,28,36$ at 24 bits and also 44,52 at the higher precisions.
No minimum tolerance floor is silently installed. The common
4096-RHS budget is enforced, and failures have no invented terminal
errors.

Cost is the actual number of RHS calls including rejected attempts.
The first derivative is reused following a rejection. When the last
stage exactly equals the primary output, as for Dormand–Prince
5(4), the last derivative is reused on the next accepted step; the
actual state equality required for this is checked. There is no
dense output, event handling, PI controller, or other solver-specific
optimization. We run both direct and centered estimators with the
same controller and primary arithmetic.

Each successful trajectory's accepted grid is replayed in 448 bits
with the intended rational coefficients and, separately, with the
stored dyadic coefficients. This isolates truncation, storage and
arithmetic **on that grid**; it does not claim the ideal arithmetic
would have selected the same grid. The vectors add to the total
error, not generally their norms.

### Independent reference and accounting

The 108 true-flow references (96 local and 12 finite-horizon)
are generated by a polynomial Taylor method independent of these RK
tableaux. Each segment's exact rational residual and Lipschitz tube
bound are propagated along the reference path, with an independent
512-bit, twice-subdivided, degree-raised check. The maximum
certified infinity-norm radius is $6.88\cdot10^{-67}$.
The largest ratio of reference radius to observed local defect
is $3.06\cdot10^{-56}$.

|Quantity|Count|
|---|---:|
|Intended local maps|768|
|Actual local maps|3,072|
|Selected 448/576-bit local replays|192|
|Adaptive trials|3,072|
|Complete adaptive trials|3,042|
|RHS-budget failures|30|
|Actual RHS calls|898,353|
|Attempted steps|122,910|
|Accepted steps|113,156|
|Rejected steps|9,754|

The maximum local high-precision replay discrepancy relative to
the replayed quantity is $3.63\cdot10^{-98}$. There are 216 selected adaptive-attempt replays, reproducing all recorded statuses, costs and grids; 212 complete. Re-evaluating intended and stored maps on those accepted grids at 576 bits changes the endpoint by at most $2.679\cdot10^{-113}$ times the intended truncation error. Across all complete adaptive runs, the certified endpoint radius divided by the intended truncation norm is at most $1.253\cdot10^{-64}$. See `validation.json`.
High-precision RK arithmetic is a controlled approximation; the true
reference enclosures and the rooted-tree checks are exact certificates.

## 4. Local results on whole-model holdouts

At the finest step the exact-arithmetic median estimate/lower-defect
norm ratio is 1.000045, whereas estimate/higher-defect ratio is
$2^{11.6033}$. At the coarsest step, 4 of 96 held-out paired local
observations underestimate even the higher-order defect. These data
agree with (1); they should not be interpreted as an estimate of a
failure probability for an application population.

Comparison of centered with direct estimator at the finest step
(96 observations per format):

|Precision|Median storage-error ratio|Median total estimator-error ratio|Centered total error smaller|Zeros direct / centered / increment subtraction / state subtraction|
|---:|---:|---:|---:|---:|
|11|0.00318|0.0989|85/96|3 / 23 / 11 / 87|
|24|0.00193|0.7115|75/96|1 / 11 / 7 / 93|
|53|0.00961|0.8289|71/96|0 / 12 / 8 / 90|
|113|0.00486|0.8849|69/96|0 / 0 / 0 / 4|

Ratios compare vector error against the intended mathematical
embedded difference (for storage, only the stored-tableau
perturbation). Medians are in log space; zero/infinite ratios, if any,
are explicitly counted in the summary. Every ideal embedded
difference in these comparisons is nonzero. An actual zero estimate
need not be consequential when the true defect is below the available
precision; the table does not call every zero a false acceptance.
Centering greatly reduces storage leakage but stage/RHS rounding
limits the total gain. At the finest step many rounded outputs
coincide, confirming final-state subtraction is not an appropriate
default way to evaluate a small embedded difference.

## 5. Adaptive work and finite-precision floors

On the six holdouts and at 24 bits with tolerance $2^{-36}$,
42/48 direct trials and 43/48 centered trials complete. Among the 42
shared successes the centered estimator gives median work 0.820
times and total endpoint error 0.824 times the direct version.
It uses fewer calls in 37 cases, more in 5; its actual endpoint error
is smaller in 26 and larger in 16. The centered controller is not
uniformly preferable. At 113 bits both estimator forms select the
same mesh on all 48 holdout cases at every tolerance.

Tightening tolerance at a finite-precision floor can harm accuracy:

|Precision|Tolerance exponent change|Estimator|Shared successful cases|Median cost factor|Median actual error factor|Cases with worse actual error|
|---:|---|---|---:|---:|---:|---:|
|24|28→36|direct|42|18.13|3.714|39|
|24|28→36|centered|43|14.55|3.174|39|
|53|44→52|direct|48|2.441|0.02305|0|
|53|44→52|centered|48|2.441|0.02442|0|
|113|44→52|direct|48|2.441|0.003997|0|
|113|44→52|centered|48|2.441|0.003997|0|

These are common-success comparisons, not claims that pushing a
solver below precision is beneficial. At 24 bits in the first row,
conditional exact-intended truncation falls by a median factor
$2^{-18.86}$, while actual error rises. At $2^{-28}$, arithmetic
already exceeds ideal truncation in all 48 direct held-out endpoints;
storage exceeds it in 39. At $2^{-36}$ both exceed truncation in
all 42 successful direct trials. Even at 53 bits and $2^{-52}$,
arithmetic dominates in 46/48 direct endpoints. These counts refer
to magnitudes of overlapping vector error channels. They do not
define disjoint causes or general precision thresholds.

## 6. Is there a useful per-RHS accuracy normalization?

Let $D_p$ be an intrinsic norm of the grade-$p+1$ defect vector.
The earlier canonical triangular ODE theorem gives, for the
factorial-relative norm, exact terminal error

$$
D_p\sum_{i=1}^N h_i^{p+1}.
$$

See [canonical tree tests](../erk-accuracy-equal-stability-polynomial-high-orders/canonical-tree-tests.md).
At fixed $N$ positive steps summing to $T$, Jensen's inequality
minimizes this at equal steps, giving $D_p T^{p+1}/N^p$.
With no rejections, shared-stage work is $sN$, or
$1+(s-1)N$ if FSAL is available. Thus the natural
work-normalized coefficient on these manufactured diagnostic
problems is

$$
s_{\rm eff}D_p^{1/p},\quad s_{\rm eff}\in\{s,s-1\}.
\tag{5}
$$

This exact interpretation applies to the relevant prescribed norm
and diagnostic. It does not make (5) universally predictive for
arbitrary ODEs, precision, controller, or work metric.

For the order $p$, companion order $p-1$ setting, the heuristic
local controller step is proportional to
$(\tau/D_{\rm lower})^{1/p}$. With negligible rejection and slowly
varying scalar error coefficients, this gives work proportional to
$s_{\rm eff}D_{\rm lower}^{1/p}$ at fixed tolerance, and high-order
global error proportional to
$\tau D_{\rm high}/D_{\rm lower}$. Varying error directions,
propagation, grid variation and stability restrictions are omitted
in this heuristic. It suggests distinguishing the following
questions rather than treating all pair quality as one norm.

- At **fixed nominal tolerance**, predict log RHS ratios by
  effective stage cost times the lower-principal norm's $1/p$ power.
- At **fixed achieved accuracy**, compare the work-normalized
  measured error score $W E^{1/p}$ against (5), using the
  primary principal norm, where $W$ is actual RHS count and $E$
  is conditional exact-intended terminal error.
- At fixed nominal tolerance, try the high/low principal norm ratio
  as a predictor of achieved truncation error, but do not assume
  the preceding heuristic is reliable.

We test these no-fit predictions at 113 bits, direct estimator,
tolerance exponents 28,36,44,52, comparing same-order method pairs
when both complete with at least eight accepted steps. There is a
four-step sensitivity replay as well. The error ratio score is
$1-\sum w(\ell-\widehat\ell)^2/\sum w\ell^2$, predicting observed
log ratios against the equal-ratio baseline. Negative values are
worse than that baseline. Weights balance broad domains in the
selected holdout; incomplete and short trajectories are reported,
not imputed. Repeated steps/tolerances from a method family are not
independent samples. This is not population variance explained.

|Order|Eligible/possible comparisons|Fixed tolerance work: lower relative max|lower relative L2|lower conventional L2|Achieved accuracy: higher relative max|higher relative L2|higher conventional L2|
|---:|---:|---:|---:|---:|---:|---:|---:|
|5|64/72|.943|.924|.858|.965|.699|.164|
|6|51/72|.972|.920|.763|.747|.609|.824|
|8|11/24|.731|.546|−.043|−4.430|−1.441|−.044|

Effective accepted stage counts are equal within each order in
this panel, so the stage-only comparator predicts equal work.
The lower-relative-max norm is surprisingly informative for the
fixed controller's nominal cost. For achieved accuracy the
primary relative max is stronger at order five, conventional L2
slightly stronger at order six; neither accounts satisfactorily
for order eight (only two published families and 11 eligible
comparisons). The high/low norm ratios also fail to predict
achieved error at fixed tolerance consistently.

For further checking the summary includes an initial-state local
defect oracle, which is problem-dependent, and comparison of
minimum observed work at actual common error thresholds, using
the discrete tolerance grid without interpolating or inventing
missing trajectories.

## Conclusion

Accuracy per accepted RHS evaluation has a simple mathematical
normalization on canonical tree tests. The embedded companion
needs its own error information if predicting adaptive work.
Neither the companion's error estimate nor a primary residual
norm provides a universal bound on the actual error. Moreover,
precision floors can reverse the entire work–accuracy relationship.
The evidence supports keeping intrinsic principal accuracy, actual
format leakage, and implementation arithmetic distinct; it does
not justify adding a universal embedded-pair score. The centered
estimator is a mathematically simple implementation option, not
a new invariant of an RK tableau.

## Reproduction

The frozen exact inputs are checked by `DESIGN.sha256`.
`prepare.py` records their provenance; standalone replay does
not require locating the upstream research packets. `profiles.py`
performs the exact tree and interval checks. `reference.py` and
`truth_base.py` reproduce the independent reference endpoints.
`local.py`, `adaptive.py`, `pair.py`, and `rkstep.py`
reproduce the local and adaptive arithmetic. `analyze.py`
generates the comparisons; `validate.py` checks the selected
higher-precision adaptive replays and the reference scale.

The compact `summary.json.gz` contains all aggregated comparisons.
`adaptive-cells.json.gz` retains all 3,072 terminal records and
budget failures. The raw local/reference/per-model files, though
reproducible, are not duplicated in the distributed packet.
`EXPECTED.sha256` commits to all generated files. All scripts work
offline on the frozen inputs. Python 3, NumPy, SymPy and gmpy2
versions are recorded in `environment.txt`. Use
`bash reproduce.sh` for a fresh replay, or
`sha256sum -c SHA256SUMS` to verify the sealed distributed files.
