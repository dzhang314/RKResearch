# Accuracy at orders 7–11 after fixing the entire stability polynomial

## Result and scope

A scalar stability polynomial cannot distinguish nonlinear accuracy, even at
orders 7–11. An exact construction makes this comparison possible for
independently designed tableaux: add a simple Picard chain that changes only
elementary weights of specified heights. We verified 18 original and 18
corrected rational explicit tableaux and compared them on a frozen panel of
12 polynomial ODE formulations.

The construction leaves every branched principal residual unchanged while
setting the linear stability polynomial to the next Taylor polynomial.
Actual local errors show that the signed residual vector matters: all-tree
norms can provide useful orientation, but no single norm consistently orders
the methods. The original order-11 signed-25 and weighted-23 stage tableaux
already have exactly the same complete stability polynomial, yet their
nonlinear errors differ dramatically.

This is a local, fixed-step, smooth-IVP study. The correction changes stage
cost, storage, coefficient conditioning, and finite-precision roundoff.
Neither a stage-minimum nor a work-equivalent comparison is claimed.
All 12 equation formulations occurred in prior catalogues; we claim **zero**
new independent application census entries. All arithmetic/tableau checks
here are Python exact rational/integer checks or numerical checks, not new
Lean formalizations.

## Exact construction

Let the scalar stability polynomial of an explicit order-$p$ tableau have
coefficients $r_j$ (including $r_0=1$). Let a target polynomial have
coefficients $d_j$, agreeing with $r_j$ through $p$. Interpret omitted
coefficients as zero. Define

$$
\delta_j\coloneqq d_j-r_j.\tag{1}
$$

Append stages
$$
Y_1=y,\qquad Y_j=y+h f(Y_{j-1}),\quad k_j=f(Y_j)
$$
through the largest index $D$ for which $\delta_D\ne0$, reusing the
original first stage $Y_1$. Add to the original increment
$$
  h\sum_{j=p+1}^{D}\delta_j(k_j-k_{j-1}).
$$
If there is no nonzero correction, the original tableau suffices.

For a rooted tree $t$, define its height to be the number of vertices in
a longest path from its root to a leaf. An induction on its children gives
the $j$-th Picard stage component of its Butcher weight vector, where $i_j$ is the physical
index of Picard stage $Y_j$ in the augmented matrix $A$:
$$
(\boldsymbol{\Phi}_t(A))_{i_j}=
\begin{cases}1&\operatorname{ht}(t)\le j,\\0&\operatorname{ht}(t)>j.\end{cases}
$$
Indeed the first stage is the constant 1 for the one-vertex tree and 0 for
every nontrivial tree. Each subsequent Picard stage multiplies the previous
stage's components for the children of the root. Appending stages does not
change any existing stage's component. The added output weight therefore
changes the elementary weight of $t$ by exactly
$\delta_{\operatorname{ht}(t)}$.

This proves all order conditions through $p$ are retained, not just the
linear conditions. At grade $p+1$ only the chain tree has height $p+1$.
Consequently **all branched principal residuals are unchanged**. The exact
stability polynomial is the desired target. In this packet the target is
$P_{p+1}(z)=\sum_{j=0}^{p+1}z^j/j!$. Matching this particular polynomial
is a diagnostic intervention; it is not asserted to be optimal.

Every resulting tableau retains exact order $p$ (there is a nonzero
branched grade-$(p+1)$ defect). Literal integer-cleared rooted-tree
verification covers 16,559 order conditions on each side and 108,054
base-versus-corrected height-law identities through grade $p+2$.
The same verifier checks the actual original and corrected scalar polynomial
coefficients.

## Frozen panels and pedigrees

|Order|Original method|Original stages|Corrected stages|Pedigree|
|---:|---|---:|---:|---|
|7|Fehlberg 7|13|23|Fehlberg 7/8 published|
|7|Verner 7|13|23|Verner 7/8 published|
|7|Euler extrapolation|28|35|extrapolation control|
|7|Butcher 6 doubled|21|34|step-doubling control|
|8|Fehlberg 8|13|24|Fehlberg 7/8 published|
|8|Verner 8|13|24|Verner 7/8 published|
|8|Euler extrapolation|36|44|extrapolation control|
|8|midpoint extrapolation|24|32|extrapolation control|
|9|rational triple|14|26|six-opening signed triple|
|9|moment splice|15|28|moment splice|
|9|moment splice|16|28|moment splice|
|10|mirror original|16|30|rational mirrored|
|10|mirror compact|16|30|rational mirrored|
|10|half-port|17|32|reverse port|
|10|ten-clock|18|31|reverse port|
|11|signed|25|41|signed reverse|
|11|weighted|23|39|signed reverse|
|11|offmesh|20|36|offmesh forward contact|

Exact inputs, source paths and SHA-256 hashes are frozen in
`tableaux.json.gz`; the upstream sources are existing sibling research
packets of RKResearch, including the published formula inventory and exact
research constructions. The original order-11 signed and weighted pair
has the same degree-17 stability polynomial without intervention. Related
variants retain a shared pedigree. The same method corrected or not is not
a new independent method family. The p7/p8 pair of named published families
also has a separate analysis that excludes extrapolation controls.

## Error experiment

The discovery block consists of Ornstein–Uhlenbeck second moments
(autonomous affine control), Nosé–Hoover thermostat, resonant three-wave
envelope, separate-field DC machine, capacity competition, and coupled modal
beam. The whole-formulation holdout consists of Allen–Cahn, Cattaneo thermal
flux memory, primal-dual constraint flow, Giesekus tensor shear, noncommuting
time-dependent linear system, and open four-particle Toda. These are held-out
formulations, not six independent new application domains. The nonautonomous
linear model is implemented using an augmented clock state; only physical
coordinates enter the error. Exact tableau arithmetic gives the usual clock
$\mathbf c=A\mathbf1$; actual finite-precision execution is the augmented-clock
implementation, not an independently rounded clock array.

Each uses four exactly representable dyadic starting states and three
dyadic steps, successively smaller by a factor of eight, frozen before
analysis. Equations, nodes, steps, and upstream provenance are in
`models.json`. Of 144 true-flow endpoints, 108 are reused from the prior
certified near-order finite-precision experiment and 36 have a new
Taylor-polynomial residual and Lipschitz-tube certificate. The reported
reference-error radius divided by the smallest corresponding observed ideal
local error norm never exceeds $7.331\cdot10^{-55}$.

An intended rational tableau is evaluated at 448-bit precision. A
separately rounded tableau (each independent $A,\mathbf b$ entry rounded to
nearest-even at binary precision $q$) is also evaluated at 448 bits.
The actual implementation evaluates that stored tableau and the frozen
polynomial RHS operation DAG by sequential, separate MPFR round-to-nearest
operations at $q=24,53,113$, broad exponent range. Thus one can distinguish
exact-intended truncation, coefficient storage error, arithmetic error
(including RHS arithmetic), and total error. These are vectors, not
independent nonnegative error terms. Both increment and final state output
channels are retained.

There are 15,552 actual local steps, 1,728 selected 448/576-bit replays
(maximum relative discrepancy $4.802\cdot10^{-131}$), and 168
independent exact rational equal-map tests on the autonomous affine model.
No ideal observations are unresolved. This is high-precision certification
of local comparisons, not hardware binary32/64/128 or long-time integration.

## Signed residual comparison

Use the conventional rooted-tree factorial $t!$, symmetry factor
$\sigma(t)$, elementary weight $\mathbf b^T\!\boldsymbol{\Phi}_t(A)$, and
principal grade $n=p+1$. Write
$$
r_t\coloneqq t!\,\mathbf b^T\!\boldsymbol{\Phi}_t(A)-1,\qquad
e_t\coloneqq \frac{r_t}{t!\,\sigma(t)}.\tag{2}
$$
We compare the relative $\ell_\infty,\ell_2$ norms of $r$ and the
conventional $\ell_1,\ell_2,\ell_\infty$ norms of $e$. The signed
principal prediction, in contrast, is the vector
$h^{p+1}\sum_{|t|=p+1}e_t F_t(y)$; the two-grade prediction adds the
corresponding signed grade-$(p+2)$ contribution. Here $F_t$ is the
ordinary elementary differential of the autonomous (possibly augmented)
vector field. Contractions are exact rational calculations on the frozen
degree-at-most-three vector fields. 112 complete independent exact
step-series replays check these expressions against rational polynomial RK
composition minus the exact solution's Taylor coefficients.

For each model, step and method, use the RMS over four initial states of
the Euclidean local increment error relative to the true increment norm.
For a same-order method pair, compare the measured log error ratio with
the log ratio predicted by its score or signed contraction. The no-fit
skill is
$$
1-\frac{\sum_i w_i(\ell_i-\widehat\ell_i)^2}
         {\sum_i w_i\ell_i^2}.
$$
Weights balance broad domains and distinct pairs of method pedigrees,
then their member models, pairs and step sizes. Pairs within a single
pedigree are excluded (the natural p11 pair is reported separately).
The baseline predicts equal errors, $\widehat\ell_i=0$; a negative
skill is worse than that baseline. This is not population variance
explained, PCA explained variance, or a calibrated regression. No
parameters are fitted to the holdout. The affine control is excluded
from these nonlinear-ranking statistics.

### Holdout log-ratio skill, matched entire stability polynomial

|Order|Relative max|Relative L2|Conventional L1|Conventional L2|Conventional max|Signed principal|Signed two grades|
|---:|---:|---:|---:|---:|---:|---:|---:|
|7|.54751|.56116|.34452|.37884|.46434|.99850|.999988|
|8|.03742|−.10998|−1.46098|−.86119|−.26908|.99854|.999987|
|9|.79849|.82182|.79060|.81853|.78701|.99850|.999994|
|10|.86463|.86585|.93260|.92057|.86821|.99973|.999993|
|11|.85992|.87008|.87954|.86910|.86841|.95557|.940206|

The p7/p8 panels compare six different-pedigree pairs, p9 two,
p10 four, and p11 two. The relative-max pairwise ranking accuracies
are .7500, .6111, .9167, 1.0000, and .9722, respectively; signed
principal accuracies are 1.0000 for p7–10 and .9444 for p11. Two
grades give .9722 at p11, 1.0000 for the others. These are descriptive
samples, not independent-population estimates.

For the two named published families alone at equal R, the p7 relative max
skill is .84518, relative L2 .84138, conventional L2 .86726, and signed
principal .99734. At p8 they are .23182, .45778, .38730, and .99784. All
unsigned norms rank correctly on only two thirds of the p8 held-out
comparisons; signed contraction ranks all of them correctly. Thus the
failure is not just an extrapolation-artifact result.

### Uncorrected-panel control

|Order|Relative max|Relative L2|Conventional L2|Signed principal|Signed two grades|
|---:|---:|---:|---:|---:|---:|
|7|.93060|.89795|.42493|.99994|.999999|
|8|.69274|.48468|−.97241|.99946|.999993|
|9|.91081|.91502|.91442|.99772|.999970|
|10|.81451|.82559|.79502|.99979|.999993|
|11|.86569|.86974|.87379|.95985|.939364|

In particular the unsigned relative norms appear more successful on
original p7/p8 methods partly because the linear direction varies.
Full-polynomial matching is therefore a useful diagnostic control.

The exact rank of the matched principal residuals (over the rationals)
is 4,4,3,4,3 for p7–11; the affine difference rank is 3,3,2,3,2.
The full grade dimensions are 115,286,719,1842,4766. Each available
independent vector in this tiny panel contributes a distinct direction.
This says nothing about a universal finite-dimensional compression;
a small sample cannot establish saturation.

### The naturally equal-R order-11 pair

The signed-25 and weighted-23 constructions differ in 2,180 grade-12
branched coefficients and 8,655 grade-13 branched coefficients, despite
identical full degree-17 R. Their relative principal maximum residuals
are about $1.2153\cdot10^3$ and $3.6170\cdot10^8$. Their exact
autonomous affine maps agree in every tested state and step; they are
members of the same construction lineage, not independent families.

Across the six held-out formulations, median log base 2 RMS local
increment error ratio (weighted / signed) is 28.502 at the coarsest
step, 21.646 at the middle, and 19.796 at the finest. Even the time-
dependent linear holdout shows roughly a 265-fold difference. Scalar R
does not characterize general nonautonomous linear propagation:
composition with the clock exposes time-derivative and ordering
effects.

The large higher-order components of the weighted tableau also give
a clear counterexample to treating two grades as a guaranteed finite-h
approximation. For matched p11, principal and two-grade log-ratio skill
at the coarsest step are .90847 and .86418; at the finest they are
.999274 and .99999959. Two grades are an asymptotic expansion, not
an error bound.

## Finite-precision caveat

The matching correction adds 7–16 stages. At the coarsest step, the
following are the unweighted held-out medians of corrected/original RMS
relative **increment** errors (medians in log space exponentiated):

|Order|Ideal|24 bits|53 bits|113 bits|
|---:|---:|---:|---:|---:|
|7|.448|1.032|.928|.448|
|8|.604|1.000|1.000|.604|
|9|.990|1.036|1.040|.990|
|10|.970|1.002|1.004|.970|
|11|1.000000006|.9999991|1.0000003|1.000000006|

The exact improvement of p7/p8 is generally absorbed by finite precision.
For final-state output, the coarsest-step median ratios at both 24 and 53
bits are 1 for every order (many methods produce the same rounded state).
At 113 bits the coarsest medians match the ideal ratios closely.

Considering all 324 matched held-out method/model/step cells, the
coefficient-storage RMS error exceeds the ideal RMS error in 324,294,62
cells at 24,53,113 bits; arithmetic RMS error exceeds it in 324,305,72
cells, respectively. These counts describe overlapping channels, not
disjoint causes, and are not weighted extrapolations to the application
population. The exact rounded stability polynomials are *all distinct*
among the matched methods at each order at each of those formats. Even
the original natural order-11 pair has different rounded R at all three
formats. An exact mathematical comparison at common R must not be
confused with a hardware polynomial or arithmetic equivalence.

## Recommendation

Retain an intrinsic unsigned principal residual measure for comparison
at a glance, but do not claim exact-flow or finite-precision universality.
Keep chain/nonchain information available if linear behaviors matter.
Signed elementary differential contraction explains nonlinear error on
these held-out models almost completely in the sufficiently small-h
regime, without learning anything from the measured errors; it is
necessarily problem-dependent, not a new intrinsic scalar. More grades
are useful when leading errors are small only within a verified range
of steps. Coefficient storage and implementation arithmetic remain
distinct diagnostics. The evidence does not justify a new default
intrinsic score or a universal ranking of the tested tableaux.

See also `canonical-tree-tests.md` for an exact direct meaning of the
factorial-relative principal residual norm on manufactured tree-indexed
ODEs. Those diagnostics are deliberately not part of the comparative
application census.

## Reproduction and files

The sealed design and exact inputs are in the four files checked by
`DESIGN.sha256`. `prepare.py` records how the inputs were selected
from neighboring RKResearch packets; it is not needed for standalone
reproduction. `core.py`, `profiles.py` implement exact rooted-tree
and Picard-chain verification; `truth.py` verifies/generates the new true
references and copies the 108 inherited certified endpoints from the
frozen input; `jets.py` implements exact signed contractions and series
audits; `rkstep.py`, `run.py` implement the fixed direct-Butcher
arithmetic; `analyze.py`, `finite.py` generate all comparative results.

The compact results are `profile-summary.json`, `summary.json.gz`,
`cells.json.gz`, `finite-summary.json.gz`, `finite-cells.json.gz`,
and `format-polynomials.json`. `EXPECTED.sha256` commits to all
regenerated exact profiles, signed contractions, flow references,
observations, and summaries; large raw generated caches are not
duplicated. For full replay install Python 3.11+, gmpy2 2.3.2
(MPFR 4.2.2) and NumPy (version recorded in `environment.txt`) and run
`bash reproduce.sh`. The script works inside a new temporary directory,
checks frozen inputs and all generated hashes, and leaves the original
packet untouched. To check the sealed distributed files alone use
`sha256sum -c SHA256SUMS`.
