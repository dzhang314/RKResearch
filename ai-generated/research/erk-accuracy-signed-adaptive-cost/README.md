# Prospective signed principal-error prediction of higher-order adaptive work

The preceding [adaptive work–accuracy experiment](../erk-accuracy-high-order-long-adaptive/)
showed that ordinary whole-tree principal norms do not reliably
rank the practical adaptive cost of established high-order ERK
methods. Here we test a more principled, **problem-conditioned**,
no-fit prediction based on the signed principal error contracted
with the elementary differentials of the actual ODE.

The main result is that this conditional predictor works very well
on a fresh model block in the asymptotic truncation regime, even
among the independent external families. A single initial-state
contraction nearly matches its ranking accuracy, while sampling
the exact flow improves absolute work prediction. Neither is
an intrinsic tableau-only scalar or a new default error score.

A second, explicitly exploratory analysis of the same observations
propagates the signed adaptive principal error to the endpoint.
Its median accuracy is good at the finest scale, but there are
important exceptions including reversed error directions, even
when the work predictor performs well.

## 1. Frozen holdout and protocol

The design was frozen before any new predictor or trajectory
calculation: SHA-256
`3a98813e586aba76e0a52a299e459485fd8bda773729243350a3faf534686cdf`.

Use the same 14 intended exact order-nine-through-twelve ERK
tableaux as the preceding high-order panel, with independently
verified rational/algebraic/enclosed coefficients and order
pedigrees. The two order-eleven signed25 and weighted23 methods
belong to one construction family. Feagin12-nearby is a certified
nearby exact member, not a claim about the unmodified published
decimal values.

The independent benchmark worker's
[five-model packet](../erk-accuracy-memory-electrodiffusion-holdout/)
provides the exact rational polynomial formulations, source
provenance, guards, initial states and certified base endpoint
references. These are deterministic generalized Langevin memory
drift, the smooth positive branch of Bouc–Wen hysteresis,
moving-mesh equidistribution, periodic ionic electrodiffusion of
a generic electrolyte, and soft-matter nonlocal aggregation
gradient flow. Use only its originally specified initial state
and horizon \(T=1/4\). This is a distinct adaptive regime, not
five additional models in the cumulative structural census.
No new RK family count is claimed.

For each method of order \(p\), test absolute local physical
RMS tolerances
\[
\tau=2^{-k(p+1)},\qquad k\in\{5,7,9\}.
\]
This predeclared scaling gives the same dimensionless nominal
step scale across orders without fitting method-specific
parameters. At the same order the actual tolerance is the same.
It does not make absolute errors on different physical models
commensurable.

The common step-doubling implementation takes one full step and
two successive half steps. Accept the two-half-step state,
without extrapolation. The exact rational formation of the
estimator from the three computed increments uses divisor
\(2^p-1\). Use the same I controller as the previous adaptive
study, safety factor 0.9, clamped factors 1/5 to 5,
initial step \(T/4\), nearest-even integer steps on a dyadic
\(2^{24}\)-tick lattice, and actual RHS work cap 16,384.
All stages and endpoints satisfy the model's strict guards.
A partial failed trial counts its actual evaluated RHS calls.
Reuse the starting slope between the full and first half step,
and on retries; no FSAL across accepted outputs. Ordinary trials
cost \(3s-1\) RHS evaluations, where \(s\) is the traversed
stage count. These are not the methods' production embedded
solvers or optimal controllers.

All computations use direct Butcher separated operations at MPFR
192-bit significand precision, wide exponent range, nearest-even
rounding, with exact coefficient rounding. The time variable is
augmented as a state with derivative one and excluded from the
physical error norm. Nondyadic initial values and rational RHS
coefficients are converted at the chosen precision. This is
designed to isolate truncation, not native IEEE performance.
A 256-bit independent accepted-mesh replay of each
model/method's tightest completed run checks the precision
sensitivity.

## 2. No-fit work prediction

For a smooth field, the order-\(p+1\) coefficient of local
truncation error is a signed vector:
\[
\mathbf d(\mathbf y)=\sum_{|t|=p+1}
\frac{\mathbf b^T\!\boldsymbol\Phi_t(A)-1/t!}{\sigma(t)}
F_t(\mathbf y).
\]
Here \(F_t\) is the elementary differential. The coefficient is
computed equivalently by formal truncated RK and exact-flow power
series, avoiding the need to enumerate all principal trees at
orders up to thirteen.

For the accepted two half steps, the local leading magnitude is
\(2^{-p}h^{p+1}\|\mathbf d\|_{\rm RMS}\). The asymptotic
controller step law with safety factor \(\eta\) gives the work
prediction
\[
\frac{3s-1}{\eta\tau^{1/(p+1)}}\int_0^T
\left(\frac{\|\mathbf d(\mathbf y(t))\|_{\rm RMS}}
{2^p}\right)^{1/(p+1)}dt.
\]
See [THEORY.md](THEORY.md) for its derivation, hypotheses and
global signed counterpart. It assumes a smooth nonvanishing
principal defect, sufficiently small accepted steps, and an
asymptotic regime without precision, lattice or persistent
rejection limitations. It is not a rigorous finite-tolerance
work bound.

Reconstruct the reference flow at 65 uniform nodes by exact
rational Taylor residual tubes (degree 48, 448-bit arithmetic),
certify every tube's model guards, and verify overlap with the
independently pinned previous endpoint enclosure. The exact
intended method and every reference-state node enclosure yield
an Arb interval for each signed local coefficient and its
physical RMS norm. Use composite Simpson integration over
32 and 64 intervals; report refinement discrepancy rather than
claiming a rigorous integral enclosure.

The complete signed prediction file, reference nodes and formal
verification were frozen before any adaptive solve in this
packet. Prediction manifest SHA-256:
`16d16c9af7e78fa63f79bc4b952a4a303cac99aec087179a892d0b4b33dcc205`.
The cheaper initial-state-only predictor, also predeclared before
observations in SECONDARY-DESIGN.md, replaces the integral by the
horizon times its initial value. It uses exactly the same stage
factor, tolerance exponent and safety factor. No quantity in
either predictor is estimated from observed work.

Comparisons use same-order, same-model, same-tolerance method
pairs from different construction families. The baseline is
equal work; also test \(3s-1\), stage cost multiplied by the
\(1/(p+1)\)-th power of the unscaled maximum principal defect,
and the analogous conventional Euclidean principal norm.
No-fit ratio skill is one minus weighted squared prediction
error in log work ratios divided by weighted squared observed
log work ratios. Equal predicted cost has skill zero; negative
is worse than this baseline. Pair weights balance model/domain
and available same-order/tolerance blocks. These fractions are
not PCA explained variance or fitted-regression R-squared.
The same observations occur in multiple pairs; the pair counts
are not independent model counts.

## 3. Verification and work results

All 4550 principal coefficient nodes (14 methods × 5 models ×
65 states) resolve a nonzero norm. The largest relative enclosure
width is \(2.44\times10^{-68}\). All lower-order formal residual
intervals contain zero, maximum absolute upper bound
\(1.92\times10^{-65}\). Independently compute with polynomial
objects instead of power series at every initial state (70
comparisons), including exact rational polynomial replay through
the principal grade on the two rational order-eleven constructions
(10 comparisons). There are 52,975 clock coefficient checks.
These checks complement the preceding exact method-order
certificates; they do not replace a Lean proof of order.

The largest relative Simpson 32-versus-64 work-integral
discrepancy is 0.002114. The finite node checks and quadrature
refinement are not a proof of nonvanishing over the entire path.

Of 210 planned adaptive runs, 206 complete and four
run out of RHS budget; no stage or endpoint guard rejection
occurs. All four failures were predicted to require more work
than the cap, and all 206 predicted-within-cap runs finish.
No artificial endpoint error is assigned to failures. The
actual total is 518,965 RHS evaluations, 8,109 accepted
macro steps and 310 rejected estimate trials, including
18,906 rejected RHS calls.

The independent 256-bit replay of the tightest completed mesh
in all 70 model/method combinations differs from the 192-bit
endpoint by at most \(1.26\times10^{-56}\) in any component;
the maximum physical RMS difference relative to the actual
endpoint error is \(6.58\times10^{-23}\). This is strong
evidence that the observed errors are truncation-dominated,
not a rigorously computed bound on all intended discrete-map
errors. The actual endpoint error interval uses the exact
represented state, the rigorous true-flow enclosure and
directed norm rounding; all 206 interval inequalities and
work/tick identities are independently verified in analyze.py.

The unresolved exceedingly tiny coefficient of the minimum-stage
order-eleven method is treated by the same certified rounding
margin test as the previous packet, not assumed zero. All
19,117 checks (including the precision replay) pass, with
minimum log2 safety margin 459.34.

### Work-ratio prediction across independent families

| Panel | Stage count | Unscaled max | Conventional L2 | Signed initial | Signed path |
|---|---:|---:|---:|---:|---:|
| All, all tolerances | .370 | .765 | .702 | .933 | .937 |
| External, all tolerances | .118 | .047 | −.488 | .425 | .425 |
| External, k=5 | .124 | −.255 | −.473 | .084 | .053 |
| External, k=7 | −.046 | .100 | −.889 | .510 | .569 |
| External, k=9 | .240 | .512 | −.188 | **.929** | **.932** |
| All, k=9 | .371 | .854 | .755 | **.987** | **.990** |

The external-only fine panel has 49 completed runs and 68
independent-family pair comparisons. The signed initial predictor
gets weighted pair concordance 1.000, signed path 0.993,
against 0.761 for stage count and 0.656 for both static norms.
All five leave-one-model/domain-out signed-path scores are
between .915 and .968; all seven whole-family omission scores
between .884 and .973. These are sensitivity checks of a
non-fitted prediction, not population-level uncertainty estimates.

At the finest tolerance scale, across all 66 completed runs,
actual/predicted cost median is 1.04465, with 10th and 90th
percentiles 1.02330 and 1.11920. Fifty-seven of 66 are within a
factor 1.1 and 63 within a factor 1.25. The median absolute
log2 discrepancy is .063 from the full path, versus .128
from the initial state alone. For the 49 external methods'
fine runs, these discrepancies are .068 and .129,
respectively. Initial-state information suffices for most of
the *ranking* in this particular short-horizon panel, but path
sampling improves absolute work prediction.

At the coarsest scale, trial/discrete-step costs and the
nonasymptotic remainder matter, and the signed predictor
does not improve on stage count in the external subset.
Work ratios approach the asymptotic scaling as tolerances
tighten. For complete adjacent runs, the median actual work
ratio divided by its predicted factor four is .790 (k=5 to 7)
and .918 (k=7 to 9). The corresponding accepted-step count
ratios are .823 and .963. The cost prediction is therefore
understood as an asymptotic interpretation, not a universal
finite-step guarantee.

## 4. Exploratory global signed error

This is a secondary analysis on the same frozen observations,
not another prospective or independent holdout. The step-doubling
law also gives the normalized leading global error vector
\[
\eta^p 2^{-p/(p+1)}
\int_0^T M(T,t)
\frac{\mathbf d(\mathbf y(t))}
{\|\mathbf d(\mathbf y(t))\|_{\rm RMS}^{p/(p+1)}}\,dt,
\]
where \(M(T,t)\) is the true variational propagator. This
predicts the numerical endpoint error divided by
\(\tau^{p/(p+1)}\), with the sign retained.
It can be computed by an inhomogeneous linear variational
equation along the already frozen path. We use the same
signed principal nodes and an independent exact rational
differentiation of the polynomial RHS to form the Jacobian.
A 16/32-interval RK4 propagation supplies a numerical
refinement check. No additional original ODE or target-tableau
trajectory is solved, and no observed endpoint error is used
to fit the prediction.

| k | Complete | Median observed/predicted magnitude | Median relative signed vector error | 90th percentile relative signed vector error |
|---:|---:|---:|---:|---:|
| 5 | 70 | .539 | .892 | 6.900 |
| 7 | 70 | .874 | .190 | 1.880 |
| 9 | 66 | .960 | .054 | .906 |

Fine external-only 49-run median magnitude ratio is .957,
median relative signed vector error .054, 90th percentile
.632. The median direction cosine is .999999; nevertheless,
some individual directions are severely wrong. The maximum
relative quadrature/propagation refinement discrepancy is
1.052%.

Feagin12-nearby gives a striking counterexample to treating
the principal work predictor as a global accuracy score.
For the generalized Langevin drift at the finest scale its
observed normalized global error magnitude is only .142
of the predicted magnitude, and its signed direction cosine
is approximately −.999999999. Its variational refinement
discrepancy is only \(3.60\times10^{-6}\), so the opposite
direction cannot be explained by the recorded propagation
refinement. Similar failures occur in the moving-mesh and
nonlocal aggregation cases. Finite-step higher-order terms,
cancellations and the realized mesh can defeat the leading
global-error asymptotic. These data alone do not distinguish
those explanations. In particular, a factor-ten uncertainty
in the local magnitude has a much smaller effect on an order-12
work prediction (power 1/13) than on the global error vector.

## 5. Implication for the intrinsic scorecard

The signed principal coefficients have real mathematical
content: contract them with the elementary differentials
to obtain the leading local error, and derive work and
global error from that quantity and the controller or
variational flow. The prospective fine-scale results are
much stronger than the static whole-tree norm ranking.
But the needed elementary differentials remain problem
dependent, and even the signed lead can fail at a finite step.
This supports retaining the signed principal profile, chain
and full scalar stability function, precision-specific
coefficient leakage, and implementation-conditional arithmetic
diagnostics. It does **not** justify a new scalar intrinsic
default, a universal ranking across ODEs, or a claim that a
specific fixed-dimensional statistical factor model is exact.

## Reproduce

Run
`bash reproduce.sh /absolute/path/to/ai-generated/research`
with gmpy2 and python-flint installed (see environment.txt).
Optional second argument points to the pinned benchmark-model
packet, and third to the preceding exact controller.py.
Default paths are the two published sibling directories.
The script reconstructs all certified reference nodes
and frozen predictions, verifies their hash before any
adaptive measurements, regenerates observations and analyses,
and compares all expected file hashes from a fresh temporary
directory. No previous private cache or duplicated model
catalogue is required.

This is a numerical/exact-arithmetic study, not a Lean
formalization or new stage-count result.
