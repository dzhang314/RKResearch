# Fixed-RHS-work accuracy of exact explicit RK methods

**Result.** At fixed RHS work, multiplying the existing relative
principal defect by the actual step size to the power of the method
order gives useful no-fit prediction of exact-arithmetic *truncation*.
The linear principal descriptor and precision-indexed coefficient
leakage also transfer to endpoint comparisons in their appropriate
regimes. None of these is a universal predictor of actual stored
endpoint error. Increasing the work reduces truncation in every
tested sequence, but often increases the actual finite-precision
error. This experiment supports the existing separated scorecard,
not another composite score or a new implementation default.

## 1. Frozen design

The method list and all selection rules were fixed before the new
trajectory solves (design SHA-256
d84048d811825b5fcffe2849d4d48e98a40394f63c13658b3dd1e26148398d74).
Use 30 distinct exact ordinary explicit tableaux of orders 4–12
from the previously verified catalog. These include classical RK4
and 3/8 as standard same-polynomial controls, independent external
p5–10 formulas, the p6 Dormand–Prince/Verner equal-polynomial pair,
the order-eleven minimum-stage witness and its related signed-25
and weighted-23 equal-polynomial controls, and four exact
order-twelve constructions (three external lineages and the
20-stage upper-bound witness). The p11 signed/weighted pair is
**not** counted as two independent constructors. Feagin12-nearby
is labeled an exact nearby reconstruction, not the original
printed decimal coefficients. This is a fixed selected catalog,
not an exhaustive survey of all methods.

Reuse nine already registered benign ODE mechanisms:

* nonnormal continuous QR, positive-definite geodesic, logarithmic
  LP central path, primitive shallow-water semidiscretization,
  and stellar Vlasov–Poisson phase-grid semidiscretization;
* Ornstein–Uhlenbeck second-moment affine equations, coupled nonlinear
  mechanical beam modes, noncommuting linear nonautonomous equations,
  and nonlinear Cattaneo thermal-flux memory.

The small-dimensional models use two previously fixed states; the
two higher-dimensional geometric/continuum models use one, for 16
state workloads. The horizon is the archived coarsest geometric
reference step, \(1/4\) for the noncommuting, moment and thermal
models, and \(1/8\) for the coupled beam. These are short,
smooth-flow comparisons with rigorous reference endpoints, **not**
a new long-time or stochastic application sample. There are zero
additional ODE structures. The explicit-time model is evaluated
in its standard autonomous augmentation with the clock as one
state variable of derivative one; the physical error norm excludes
the clock but its signed error is separately recorded. This
representation fixes the stage-clock convention without separately
rounding abscissae, and differs from the earlier native test's
explicit stored-abscissa convention.

For a target work \(W\in\{64,256,1024\}\), let \(s\) denote the
number of literal stages actually traversed (through the last
nonzero output weight, including all earlier stages). Define

\[
 N\coloneqq\lfloor W/s\rfloor,\qquad h\coloneqq T/N .
\tag{1}
\]

Use \(N\) uniform steps to the original horizon \(T\). No FSAL,
duplicate-stage reuse or automatic reduction is used. Work counts
actual RHS calls, not the stage-matrix arithmetic or wall time:
\(Ns\le W\), and the unused budget is recorded. The maximum unused
fractions are 31.25%, 6.25% and 2.34%, respectively. Thus the
smallest budget is a work **cap**, not an assertion that every
method uses exactly 64 evaluations. The larger budgets give
closer comparable costs. The order of the stages and output
summation is fixed as stored. Separate multiplication and addition
in MPFR (wide exponent range, nearest-even) are used at significand
precisions 24 and 53, not native IEEE exponent-limit arithmetic.
Each stage/output coefficient and the step are independently
rounded once; the starting state is rounded separately.

## 2. Endpoint error channels and independent reference

Let the true solution at \(T\) have endpoint \(\mathbf y_\ast\).
For the intended exact tableau and the rounded tableau, compute the
following five numerical endpoints using the same number \(N\) of
steps. The first four are mathematical-map evaluations at 256-bit
reference precision; the last uses the actual target arithmetic.

| Endpoint | Tableau | Step | Initial state |
|---|---|---|---|
| \(\mathbf y_I\) | intended | nominal \(h\) | original |
| \(\mathbf y_G\) | intended | stored \(\widehat h\) | original |
| \(\mathbf y_C\) | rounded | stored \(\widehat h\) | original |
| \(\mathbf y_S\) | rounded | stored \(\widehat h\) | rounded |
| \(\mathbf y_F\) | rounded, evaluated at target precision | stored \(\widehat h\) | rounded |

Consequently the signed endpoint errors are telescoping
differences: truncation \(\mathbf y_I-\mathbf y_\ast\), step/grid
conversion \(\mathbf y_G-\mathbf y_I\), coefficient conversion
\(\mathbf y_C-\mathbf y_G\), input conversion
\(\mathbf y_S-\mathbf y_C\), and arithmetic
\(\mathbf y_F-\mathbf y_S\). Their signed sum is precisely the
actual total error \(\mathbf y_F-\mathbf y_\ast\). We use the
physical weighted RMS norm defined in the earlier model study
(the packed symmetric matrix entries have the appropriate
Frobenius weights). We verify the telescoping equality in exact
rational arithmetic on the computed endpoint representatives,
and preserve signed vectors as binary64 diagnostics. The norms
do not add as if the channels were independent stochastic noises.
For nondyadic steps \(N\widehat h-T\) need not vanish; this effect
is in the grid channel, not the tableau-coefficient channel.

The five geometric formulations reuse their archived analytic
Arb or exact polynomial residual-tube reference. For the four
other formulations we independently extract the exact rational
polynomial from the previously frozen RHS operation program and
construct a high-degree Taylor polynomial \(\mathbf P\) in
scaled time \([0,1]\). Its defect
\(\mathbf P'-T f(\mathbf P)\) has a rigorous uniform bound
\(\eta\) by rational coefficient sums. Use an infinity-norm
Lipschitz bound \(L\) on the tube of radius \(1/64\) around
\(\mathbf P\). If the initial discrepancy is \(a\), Gronwall
bounds the solution departure by

\[
 (a+\eta)e^L\le (a+\eta)2^{\lceil2L\rceil}.
\tag{2}
\]

The bound is strictly smaller than the tube radius, proving
continuation within the tube and the endpoint enclosure.
The explicit noncommuting linear flow has an independent analytic
Arb expression checked against the Taylor enclosure. All 16 true
reference radii are below \(10^{-54}\). The output-error bounds
relative to the computed endpoints use directed square roots of
exact rational squared norms and the true-reference radius, not
a numerical zero threshold. The intended exact-tableau maps
remain high-precision numerical evaluations, not a formal
enclosure of their every coefficient arithmetic operation.

Independent checks:

* 270 intended-map and 270 stored-map replays at 256 versus
  320 bits give maximum discrepancies \(7.45\times10^{-75}\)
  and \(2.38\times10^{-75}\).
* On the affine moment model, for all 180 method/state/work
  combinations evaluated at nominal \(h\), independently
  enclose the intended endpoint by the augmented affine matrix
  polynomial \(R(hM)^N\) using the previous exact stability
  coefficient intervals; the maximum discrepancy enclosure
  is \(7.80\times10^{-74}\). This independently checks the
  stage solver against the scalar stability polynomial.
* For the one previously isolated, sign-unresolved tiny final
  tap of the 17-stage order-eleven construction, verify the
  adjacent-binade rounding margins at **every** reached stage
  where it could matter, for every mathematical-map and actual
  integration. All 92,952 component checks prove invariance
  of the rounded row sum, with minimum safety factor exceeding
  \(2^{396}\). The tap is not assumed mathematically zero.

All 2,880 planned records have all six error channels, with
no invalid stage, nonfinite output, unresolved margin or emergency
divergence guard triggered. Actual target-precision integrations
use 1,275,488 RHS evaluations. Offline reference and verification
calls are not method work.

## 3. Predictive comparison of the existing scorecard

For two methods of the same intended order \(p\) on the same
problem, initial state and work budget, the formal global
truncation scaling is \(h^p\) times a problem-dependent
principal coefficient. Compare the existing unsigned relative
maximum and conventional B-series Euclidean norm with the
work-only predictor:

\[
 h^p,\qquad D_\infty h^p,\qquad
 \|\mathbf e\|_2 h^p .
\tag{3}
\]

This is not a new intrinsic measure; stage count already determines
the actual \(h\) for the specified workload. The exact propagated
principal coefficient still depends on the equation. On affine
systems, at a common linear order \(\ell\), use
\(D_{\rm lin}h^\ell/(\ell+1)!\) instead. Same stability polynomial
**and same step sequence** imply exact affine-map agreement,
regardless of nonlinear defects.

For the precision-specific leading coefficient grade \(k\), compare
\(uM_q h^{k-1}\) only within the same grade and intended order.
The additional power \(h^{-1}\) relative to the leading local
defect reflects accumulation over finite time. The arithmetic
test uses the already defined direct-Butcher small-step energy
\(K_0\), explicitly to assess whether it transfers to this endpoint
task, not to claim that it should.

Use the paired log-error-ratio skill

\[
 1-\frac{\sum w(\log(E_i/E_j)-\log(S_i/S_j))^2}
         {\sum w\log(E_i/E_j)^2},
\tag{4}
\]

where the baseline predicts equal errors and \(S_i,S_j\) are
the stated no-fit predictions. Weight broad domains, models
within domain, states/work choices within model, and independent
constructor-family pairs equally. Each order group has equal
total comparison weight in pooled results; squared log-error
contrasts can nevertheless be larger for extreme constructions.
Same-lineage pairs are excluded from the primary comparison and
reported separately as controls. Exact affine ties are recognized
as ties in the log response and excluded from rank concordance.
Unresolved positivity is not repaired by a pseudocount. For
non-true-map channels the \(10^{-60}\) numerical-resolution cutoff
lies well above the observed high-precision replay differences;
no pair in the primary positive-error comparisons is lost.
Certified score intervals are evaluated at their narrow midpoints
for these numerical ratios. These are no-fit transfer and omission
diagnostics, not independent sampling estimates or PCA variance
explained.

### Exact-arithmetic endpoint truncation

| Predictor | All methods: skill / rank | Excluding internal exact witnesses: skill / rank |
|---|---:|---:|
| Work alone \(h^p\) | .2433 / .5582 | .0072 / .5153 |
| Relative \(D_\infty h^p\) | **.7976 / .8065** | **.7229 / .7914** |
| Conventional \(\|\mathbf e\|_2h^p\) | .7614 / .7021 | .5567 / .6656 |

The relative score's pooled skill remains .6978–.8089 after
excluding any whole construction lineage, and .7712–.8408
after excluding any whole broad domain. Across budgets its
skills are .8124, .7873, .7886. This is useful independent
work-protocol evidence for retaining the simple relative maximum,
especially where the methods differ in stage count. It does not
prove a universal best norm.

For example, by order the relative/conventional skills are
.962/.844 at p5, .570/.273 at p6, .910/.873 at p7,
.958/.792 at p8, −1.10/−.667 at p9, .709/.814 at p10,
.846/.884 at p11, and .135/−.567 at p12. The p9 block
contains only two external families; its work-only skill is .367.
The p11 block consists of internal constructions, not
independent external families. At p4 the universal chain
residual makes the relative maximum tie exactly, and the
conventional norm is also poor in this fixed-polynomial comparison.
At p12 the weak unsigned-score performance persists despite
the large magnitude contrasts of the exact witness. This is
why the signed residual profile remains necessary.

On the autonomous affine moment equations, the same-linear-order
chain-leading predictor gives skill .9840 and rank .9824,
versus .3623 and .5647 from the work-only factor \(h^\ell\).
The independent affine matrix-polynomial replay supports this
distinction between generic and linear truncation. The test
has two states of one affine model, not many independent affine
mechanisms.

### Coefficient storage and its first-grade meaning

| Significand bits | Same-leading-grade no-fit skill / rank | Excluding internal witnesses: skill |
|---:|---:|---:|
| 24 | .6442 / .9134 | .9033 |
| 53 | .6716 / .9289 | .8813 |

At 53 bits the pooled skill rises from .5927 through .6957 to
.7981 across the three budgets, as higher-grade effects become
smaller. Whole-domain exclusion keeps it in .6627–.6955.
The considerably poorer internal witness comparison illustrates
that high-order coefficient sensitivity can matter at finite
steps even when the first failed grade is known.

There is a particularly simple semantic explanation for the
first-grade coefficient residual. Suppose a fixed rounded
tableau has \(\sum_i\widehat b_i=1+\delta\). Its small-step
map is consistent with the autonomous field \((1+\delta)f\),
so on a fixed horizon its limiting solution is the true flow
with time rescaled by \(1+\delta\). As \(h\to0\) and then for
small \(\delta\),

\[
 \varphi_{(1+\delta)T}(\mathbf y_0)
       -\varphi_T(\mathbf y_0)
 =
 \delta T f(\varphi_T(\mathbf y_0))+O(\delta^2).
\tag{5}
\]

Thus the first consistency defect is not merely a large
polynomial residual: asymptotically it perturbs the effective
flow time. This also holds for the autonomous time augmentation.

Evaluate the signed prediction
\(\delta(N\widehat h)f(\mathbf y_\ast)\) at each cached
true-reference centre, using exact rational signed \(\delta\)
from the independently certified coefficient-rounding packet.
This adds no trajectory solve. The replacement of the endpoint
at elapsed \(N\widehat h\) by the nominal endpoint changes the
first-order prediction only at higher order in the conversion
errors. For the external methods with a first-grade defect at
53 bits and budget 1024 (352 state/method records), the observed
coefficient magnitude divided by this prediction has median
1.000008 and 10th–90th interval .99534–1.01966. The median
weighted direction cosine is .999998 and relative vector
discrepancy .00293. At budget 64 the external 90th-percentile
magnitude ratio is 2.062; including internal methods it is
16.49. The approximation is increasingly accurate in its
asymptotic regime but is not an intrinsic finite-step score.

### Arithmetic and actual total error

The small-step \(K_0\) fails as a predictor of **endpoint**
arithmetic: pooled skill −.2946/−.3064 at 24/53 bits, rank
.5333/.5288, respectively. Excluding the internal witnesses
gives even lower skills −1.614/−1.780. This is consistent
with the interpretation of \(K_0\) as an increment-conditioning
diagnostic for specified arithmetic, rather than an endpoint
roundoff model.

Using the relative truncation predictor (3) to predict **total**
stored endpoint error yields pooled skills −7.18 and −4.24 at
24 and 53 bits. The failure is not evidence against the
exact-arithmetic truncation theorem. At 53 bits, for p5 and
budget 64 (where truncation is usually dominant), its total
error skill is .7205 and rank .9479; at 256 and 1024 calls
this magnitude prediction fails as arithmetic takes over.
The experimentally distinct error mechanisms are not interchangeable.

## 4. Work, precision and actual numerical performance

The following are domain and family weighted fractions in which
one separated norm is the largest error channel. They are
descriptive for this panel and its short horizons.

| Bits | Work cap | Truncation largest | Arithmetic largest |
|---:|---:|---:|---:|
| 24 | 64 | 0% | 87.76% |
| 24 | 256 | 0% | 92.90% |
| 24 | 1024 | 0% | 93.23% |
| 53 | 64 | 41.60% | 53.58% |
| 53 | 256 | 14.45% | 79.49% |
| 53 | 1024 | 3.39% | 92.58% |

The complement comprises coefficient, initial-state and step
conversion errors. For all 480 measured intended-map method/state
sequences increasing the budget strictly decreases truncation
at each of the three levels; the family/domain-weighted median
largest/smallest truncation ratio is \(1.303\times10^{-9}\).
Actual total error behaves very differently:

| Bits | Median total error, 1024/64 | Fraction worse at 1024 | Strictly decreasing at every level |
|---:|---:|---:|---:|
| 24 | 3.592 | 85.74% | 9.96% |
| 53 | 1.585 | 53.58% | 25.78% |

This is a finite-precision crossover, not a general law that
more work is harmful. Lower orders at the coarser binary64
steps still benefit from work. At fixed RHS calls, high-stage
methods also perform fewer state updates; user-side work and
arithmetic models matter. The median total-norm/sum-of-channel-
norms varies from .80 to .93 across the six blocks, showing why
one cannot simply add absolute error scores.

No particular method universally wins actual total error at
the work caps. The observed best-method weights are concentrated
in several external order-ten and order-twelve formulas at
the larger budgets, with other winners in orders four through
eleven. Ties and true-reference interval ambiguity receive
shared weight. The best observed selected formula is not a
global optimum over RK tableaux.

The exact stage-bound witnesses make concrete tradeoffs:

| 53-bit median error ratio at equal work cap | 64 | 256 | 1024 |
|---|---:|---:|---:|
| min17 order11 / signed25, exact truncation | .001839 | .001641 | .001607 |
| min17 order11 / signed25, actual total | .677 | 1.009 | 1.371 |
| upper20 order12 / best of three external order12, exact truncation | 4.291 | 15.569 | 29.819 |
| upper20 order12 / best of three external order12, actual total | 116.27 | 18.51 | 1.428 |
| 15-stage Stepanov10 / best other external order10, exact truncation | .1923 | 1.0078 | 1.0034 |
| 15-stage Stepanov10 / best other external order10, actual total | 1.141 | 1.459 | 1.468 |

The minimum-stage p11 construction has an excellent intended
truncation comparison in this panel, but its actual arithmetic
can erase that advantage. The p12 upper witness is best in
exact truncation on one-quarter of the weighted contexts at
these budgets, yet worse than the best external order-twelve
method in median and particularly ill-conditioned at the
coarser actual binary64 solve. These are comparisons to the
best **observed** candidate in the specified set.

Same-polynomial controls also distinguish structure from cost.
On the affine moment equations RK4/3/8 and the two p6
equal-polynomial methods have identical exact intended maps
at every work level (same number of traversed stages).
On nonlinear models the median p6 Dormand–Prince/Verner
truncation ratio is 1.227–1.229. For the naturally equal-\(R\)
order-eleven weighted23/signed25 pair, the affine maps tie at
64 calls (both use two steps), and the shorter weighted23
has affine truncation ratio .35047/.35049 at 256/1024 calls
because it can take more steps. On nonlinear models its
truncation ratio instead has medians 740,044, 46,500 and
49,056. The shared stability polynomial does not control the
nonlinear coefficients. They are related constructions, not
independent pedigree evidence.

## 5. Scope and replay

This prospective protocol tests the existing accuracy descriptors
without fitted constants or an arbitrary combination of their
values. It strengthens the case for the simple relative principal
maximum as a default reporting scalar, the separate linear
descriptor, and actual-format leading coefficient leakage. It
also strengthens the evidence against treating a static
increment-energy score or a truncation norm as a universal
predictor of finite-precision endpoint error. **No new default
metric or implementation is adopted.**

The method/ODE inputs are reused from prior independent-source
and exact-reconstruction work. The trajectory/work protocol is
new and prospectively frozen, but the equations and method
families are not independent draws from a real workload
population. The per-order external sample is especially sparse
at p9 and p12. Longer, stiff/nonnormal, spatially refined,
adaptive and event-dependent performance still needs independent
work-level comparisons. Our short certified horizons do not
establish broad solver effectiveness.

The compact observation archive stores signed channel vectors
as floating diagnostics and rigorous true-reference endpoint
norm bounds as rational strings, along with stage/work status
and independent reference/margin checks. The source catalog
and previous reference bytes are hash-pinned; no old raw method
comparison or cache is copied into this packet.

With Python, gmpy2 and python-flint installed, run

    ./reproduce.sh /path/to/ai-generated/research

This regenerates the frozen design, rigorous reference centres,
all maps, complete paired summaries and the small signed
time-rescaling calibration. It verifies the derived file
hashes in REPRODUCE.sha256; SHA256SUMS checks the packet.
