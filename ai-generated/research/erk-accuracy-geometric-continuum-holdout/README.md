# Independent accuracy holdout: geometric flows and continuum reductions

**Result.** The existing accuracy scorecard is supported, with no
justification for adding another universal scalar. The conventional
and relative norms describe the same signed principal residuals;
neither uniformly predicts actual errors better. Computing both after
computing the signed profile is inexpensive. The exact leading binary
coefficient-leakage grade is particularly informative and cheap.
Arithmetic conditioning remains specific to the implementation and
error channel.

This is an independent holdout of five source-traced computational
mathematics and physics formulations, with six nested exact starting
states each and three dyadic step sizes. The 40 tableaux include
20 published formula outputs, eight extrapolation controls, eight
four-stage order-four methods (six rational optimizer reconstructions
and the classical and 3/8 rules), three existing stage-optimal rational
RKResearch constructions, and one printed-source audit control.
There are 90 independently enclosed reference endpoints, 3,600
exact-intended local error records and 10,800 precision records.
No invalid stages or failed phases occurred. The 47,200 RK step
evaluations are not 47,200 independent problems.

Two small exact results supplement the comparisons:
- Every explicit RK method on the specified nonlinear rational SPD
  geodesic depends exactly on its stability polynomial, despite the
  noncommuting matrix initial data (Section 2).
- After literal binary coefficient rounding, classical RK4 always has
  first nonzero coefficient-leakage grade one, whereas the 3/8 rule
  always has grade three, with explicit normalized magnitudes
  (Section 4).

The [consolidated scorecard](../erk-accuracy-scorecard-synthesis)
and [prior high-dimensional study](../erk-accuracy-high-dimensional-holdout)
give the comparison conventions. No stage-count bound, general
finite-step error theorem, or Lean formalization follows from this study.

## 1. What was newly exercised?

These are new **equation formulations**, not new initial conditions of
previous mechanisms. All parameter values, physical dimensions, sparse
arithmetic programs, exact states, and steps are frozen in models.json.

|Mechanism|Dimension|Source and distinction|
|---|---:|---|
|Continuous QR of a nonnormal matrix flow|8|[Dieci and Van Vleck, On the error in QR integration](https://doi.org/10.1137/06067818X). Thin orthonormal frame, preserving the ordering of QR factors; not a symmetric eigenvalue double-bracket or Riccati flow.|
|Affine-invariant SPD matrix geodesic|6|[Tumpach and Larotonda, Totally geodesic submanifolds](https://doi.org/10.1007/s41884-024-00146-z). Noncommuting positive-definite position and symmetric velocity matrices, rational second-order geodesic equation; not a matrix square-root iteration.|
|Simplex LP logarithmic central-path ODE|5|[Gonzaga, barrier path-following](https://doi.org/10.1137/0801018), [Sun and Liao, continuous path-following](https://doi.org/10.3934/jimo.2018107). Differentiate the exact primal-dual complementarity path with positive, decreasing barrier; not an unconstrained Newton or saddle-gradient trajectory. The particular small LP and parametrization are ours.|
|Smooth periodic shallow water in height and velocity|16|[An efficient finite difference method for the shallow water equations](https://www.sciencedirect.com/science/article/pii/S0021999120305581), [Salmon, conservation in shallow-water models](https://journals.ametsoc.org/view/journals/atsc/64/2/jas3837.1.xml). Two-wave, nonlinear height/velocity transport; not scalar Burgers or dispersive KdV.|
|Gravitational Vlasov–Poisson phase-grid transport|30|[Numerical study of one-dimensional collisionless stellar systems](https://users.math.msu.edu/users/ycheng/papers/jeans.pdf), [Vlasov–Poisson in 1D](https://doi.org/10.1093/mnras/stu2308). Collisionless self-consistent spatial mean field with a velocity transport flux; not externally driven Kramers transport or local Broadwell collisions.|

The last two are deliberately small smooth method-of-lines
semidiscretizations. We do not copy a spatial scheme from those papers,
claim convergence to the continuum, simulate shock solutions, or count
different meshes. In the stellar example the spatial Poisson operator
is periodic mean-zero, and the finite velocity-domain flux has zero
boundary faces. Its force matrix is the exact rational discretization
of the stated illustrative gravitational potential equation. The
shallow-water method uses centered differences of the two primitive
fluxes on a periodic ring of positive height. Our error comparison is
among time integrators of those fixed spatial ODEs.

The exact structural audit uses the existing conservative
coordinate/support canonicalization. All five new signatures survive
a reversal of coordinate order and nonzero signed state/time scaling;
none collides with a classified prior signature or with another new
one. Relative to the frozen previous 249-signature ledger, the count
is therefore **254**. This is not a claim of inequivalence under
arbitrary coordinate transformations, a globally complete ODE census,
or 254 statistically independent scientific mechanism draws. Initial
states are nested within each formulation, not added to the count.

### Exact method inventory

The prior rational p5–8 panel supplies 18 published outputs and eight
extrapolation controls. We independently transcribed the original
[Fehlberg NASA TR R-287 Table VIII](https://ntrs.nasa.gov/api/citations/19680027281/downloads/19680027281.pdf)
(1968, printed p.49). Both its sixth- and seventh-order outputs pass
all 37 and 85 usual vector order conditions respectively, and fail
18 and 105 next-grade conditions respectively. For conservative
comparisons, all closely related Fehlberg formula designs share a
broad pedigree; likewise we group common Verner and Dormand–Prince
lineages.

We also tested three rational stage-minimal study constructions
([order seven](../erk-seven-factorial),
[order eight, dispersed](../erk-eight-dispersed),
[order eight, rank-three](../erk-eight-rank3-four)).
All lower tree conditions and a nonzero next-order residual are
rechecked from their literal coefficients, not inferred from their
names. They are **research controls**, not extra independent
published methods.

One further source check found that the literal printed Huťa–Penjak
1984 eleven-stage formula, advertised as seventh order, actually has
ordinary order five (see [source audit](source-audit.md)). It is
included only as an independently labeled exact order-five control,
not as an order-seven formula or an independent published p5 method
designed for that order.

## 2. Independent references and signed derivative checks

The thin QR equation is

$$
 Q'=A Q-Q U(Q^T A Q),
$$

where $U(H)$ is the upper-triangular matrix with diagonal $H_{ii}$
and entries $H_{ij}+H_{ji}$ for $i<j$. We choose a nonnormal
nilpotent $4$-by-$4$ matrix $A$ and exact orthonormal $4$-by-$2$
initial frames. Differentiating the positive-diagonal QR factorization
of $\exp(tA)Q(0)$ gives precisely this equation on the frame manifold.
The matrix exponential is a finite rational polynomial and the
independent reference uses Gram–Schmidt with rigorous square-root
enclosures. No orthogonal correction or retraction is made in the
target RK solves.

The SPD geodesic has the form

$$
 P'=V,\qquad V'=VP^{-1}V.
$$

Take initial values $P(0)=LL^T$ and
$V(0)=L\Lambda L^T$, where $L$ is invertible rational and
$\Lambda$ is diagonal rational. The true reference is
$P(t)=L\exp(t\Lambda)L^T$,
$V(t)=L\Lambda\exp(t\Lambda)L^T$. We choose noncommuting
$P(0),V(0)$; the factor $L$ in these formulas includes a fixed
orthogonal eigenbasis in its columns.

**Nonlinear equations that behave exactly linearly for RK.**
Fix $K=P(0)^{-1}V(0)$. The linear constraint $V=PK$ is
preserved by the vector field wherever $P$ is invertible:
$P'=PK$ and $V'=PK^2$. Consequently every explicit RK stage
starting in this linear subspace, on which all required inverses
exist, remains in the subspace by induction on the stage index.
On it the vector field is linear. The one-step map is precisely
$P\mapsto P R(hK)$, followed by $V=PK$.
For the same reason, every branching elementary differential
at such a state vanishes: the derivatives of arity at least
two restricted to tangent vectors in this subspace vanish,
and all elementary differentials are tangent by induction.
The only nonzero trees in each grade are chains in the present
six initial states (all checked exactly through grade ten).
Thus this genuinely different rational matrix ODE provides a
new linear-behaving control, **not** a new nonlinear truncation
direction. A nonlinear coordinate formula by itself does not
determine which part of the signed principal residuals is visible.

For the logarithmic LP path, let its variables be
$(\mathbf x,\lambda,\mu)$, $s_i=c_i-\lambda$, with
$\sum x_i=1$, $x_i s_i=\mu>0$, $\mu'=-\mu$. Differentiating
these identities gives

$$
 \lambda'=\frac{\mu\sum_i1/s_i}{\sum_i x_i/s_i},
 \qquad x_i'=\frac{x_i\lambda'-\mu}{s_i}.
$$

The reference instead finds the unique root
$\mu(t)\sum_i(c_i-\lambda)^{-1}=1$, below $\min c_i$,
with $\mu(t)=\mu(0)e^{-t}$. Strict monotonicity in $\lambda$
and $\mu$ permits exact rational sign bisection at the endpoints
of the Arb enclosure of $\mu(t)$. All three analytic reference
formulas are independently enclosed with Arb at 336 and 416 bits.

For both continuum reductions, a high-precision Taylor polynomial
$\mathbf P(\theta)$ on $0\le\theta\le1$ is converted to exact rational
coefficients. Bound the residual by the sum of absolute coefficients of
$\mathbf P'-h f(\mathbf P)$, componentwise in the infinity norm.
An exact Lipschitz bound $B$ for $hf$ on the tube of radius $1/64$
about this polynomial gives an endpoint error at most
$(\text{initial discrepancy}+\text{residual bound})2^{\lceil2B\rceil}$,
since $\log 2>1/2$. This bound is smaller than the tube radius,
so the ordinary differential inequality is valid throughout.
The Taylor enclosure also proves positivity of height/density
along each reference segment. A distinct higher-degree and
higher-precision Taylor calculation confirms the centers.

Exact checks compare the polynomial or rational arithmetic programs
with the matrix/flux formulations, prove relevant initial
invariants, and verify Poisson/QR operations. A separate DOP853
binary64 calculation provides a numerical cross-check, not the
source of the rigorous enclosures.

|Reference / derivative check|Result|
|---|---:|
|Largest reference radius|$3.474\cdot10^{-57}$|
|Largest independent refinement discrepancy|$4.084\cdot10^{-59}$|
|Largest DOP853 cross-check discrepancy|$2.221\cdot10^{-16}$|
|Smallest measured intended local error|$3.688\cdot10^{-29}$|
|320- vs 384-bit increment replays (400 steps)|$4.261\cdot10^{-95}$ max|
|SPD checks against exact full-polynomial update (80 steps)|$1.878\cdot10^{-95}$ max|
|Exact rational true-series/tree identities|300 grade checks|
|Independent exact formal RK principal/next-grade expansions|25 checks|

The signed elementary differentials are computed at every frozen
exact state using rational derivatives. For the rational fields,
mixed derivatives are obtained in the truncated polynomial ring
of direction variables; repeated directions use a single variable
with its appropriate multiplicity and factorial. The
ordinary univariate Taylor recurrence is separate from the tree
recurrence; the sum over the tree coefficients agrees exactly
at every grade through ten in all 30 states. The additional
formal RK-series checks use direct polynomial arithmetic in $h$.
Besides verifying the truth comparison these checks validate the
signs, symmetries and next-grade contraction.

## 3. Smooth truncation, no fitted weights

For each error channel, compare same-order formula pairs on the
identical model, state, step and format. Each mechanism gets equal
weight, each unordered pair of distinct broad construction pedigrees
gets equal weight, and comparisons within a pedigree pair and repeated
states/steps/formats are averaged. The eight p4 forms belong to
one fixed-$R$ family and are reported separately. The primary
published panel has 10/5/3/2 outputs by order, from only
8/5/2/2 broad pedigrees. Thus family-held-out comparisons at orders
seven and eight have no nonempty pairwise panel when a pedigree
is removed; we do not infer population-wide high-order transfer.

Use the no-fit pair-log skill, one minus the weighted squared
log-ratio prediction error divided by the weighted squared
observed log ratio, with baseline equal errors. One is perfect,
zero is the equal-error baseline, negative is worse. This is
not PCA variance or a calibrated population cross-validation $R^2$.
Rank concordance, positive-pair coverage, leave-model and
leave-pedigree-out summaries are retained separately.
Exact-zero predictions are not replaced by arbitrary positives.

The conventional coefficients are
$e_t=(\mathbf b^T\!\boldsymbol\Phi_t(A)-1/t!)/\sigma(t)$,
the signed relative ones $r_t=t!\sigma(t)e_t$.
For exact order $p$, the actual principal comparison is the
Euclidean magnitude of $\sum_{|t|=p+1}e_t F_t$, multiplied
by $h^{p+1}$. The two-grade comparison also includes the signed
order-$p+2$ terms before taking the norm. For SPD we count the
two equal off-diagonal matrix entries with their Frobenius
multiplicity; the other defined dimensionless coordinates use
component RMS. No ODE family is scaled to favor a particular score.

|Published-only log-ratio skill|p5|p6|p7|p8|
|---|---:|---:|---:|---:|
|Relative L1|.892|.565|−.171|.713|
|Relative L2|.944|.644|−.339|.469|
|Relative maximum|.966|.724|−.752|−.896|
|Conventional L1|.848|.485|−.839|.719|
|Conventional L2|.899|.542|−1.411|.781|
|Conventional maximum|.902|.534|−2.447|.785|
|Signed principal contraction|.99758|.99033|.99898|.98163|
|Signed two-grade contraction|.99993|>.99999|.99963|.99832|

The principal signed comparison has 86% finite positive-score
coverage at p6 (the missing cases have a vanishing principal
chain, often on the SPD flow); all other signed-principal
columns and all two-grade columns have full coverage. The
p4 fixed-polynomial results are much harsher: relative maximum
and conventional maximum tie all eight methods; conventional L1
and L2 skills are −10.245 and −1.943, whereas signed principal
gets .99636 and signed two-grade .99995. Exact truth ties on SPD
are excluded from order concordance.

Relative maximum is a successful coarse measure at p5/p6, but on
the nonnormal QR formulation alone the conventional L2 is better,
with skills .976/.917 versus .890/.603. The p5 leave-mechanism-out
skill intervals are [.958,.978] for relative max and [.887,.915]
for conventional L2; at p6 [.696,.777] and [.510,.621]. At p8
even the relative maximum's correct ranks cannot rescue its
magnitude prediction. The full signed problem-aware expansion
resolves such discrepancies, but it is not an intrinsic scalar.
Nothing warrants another fitted unsigned norm.

### Stage count does not guarantee numerical accuracy

The following are descriptive median ratios to the same-order
published-output median on each of the 90 common state/step cells.
The arithmetic column compares individual normalized increment
errors at 53 bits, not stored-state errors or a statistically
independent RMS population. A smaller stage count is also not
a work-normalized error comparison.

|Existing exact candidate|Stage count/order|Truncation ratio|Arithmetic ratio|
|---|---:|---:|---:|
|Factorial-localized seven|9/7|85.96|56.68|
|Dispersed eight|11/8|31.86|1.16|
|Rank-three eight|11/8|189.55|1.07|
|Literal printed Huťa–Penjak control|11/5|.00360|.90|

The dispersed order-eight candidate has maximum internal
coefficient magnitude about 1,056, but its increment arithmetic
on these small benign steps is modest; cancellation warnings
alone are not calibrated error scores. The seven-order candidate
has much worse arithmetic here. This is why a numerical accuracy
scorecard is meaningful beyond existence and stage-optimality.

## 4. Exact binary coefficient leakage and an all-precision comparison

Let $\widehat A,\widehat{\mathbf b}$ be the once-rounded binary
coefficients, $u=2^{-q}$ and $\widehat{\mathbf c}=\widehat A\mathbf1$,
with exact arithmetic in these definitions. For every order-$p$
method with $p\ge3$, at least one of the following four weights
must differ from its target:

$$
 \widehat{\mathbf b}^T\mathbf1,\quad
 \widehat{\mathbf b}^T\widehat{\mathbf c},\quad
 \widehat{\mathbf b}^T\widehat{\mathbf c}^{\odot2},\quad
 \widehat{\mathbf b}^T\!\widehat A\widehat{\mathbf c}.
 \tag{1}
$$

The targets are $1,1/2,1/3,1/6$; the latter two cannot be
represented by a dyadic rational. Consequently the first
nonzero coefficient-leakage grade $k$ is at most three.
These four weights suffice to compute $k$ exactly, and the
maximum conventional difference in that grade divided by $u$
(the bush at grade three has symmetry two). No large tree
enumeration, high-order tensor or floating threshold is needed.
The direct formulas agree with the exact tree replay for all
120 tableau/format pairs. In each of the three formats 34
tables first fail at grade one, five at grade two, and one at
grade three, although the individual memberships change.

Here is an exact all-$q$ comparison of the two standard
four-stage fourth-order rules. Use normal binary rounding to
nearest with unrestricted exponent range. Write
$r=\operatorname{RN}_q(1/3)$ and
$\delta=r-1/3=(-1)^q u/6$ for $q\ge2$ (successive powers
of two alternate residues modulo three). The rounded classical
RK4 weights are $(r/2,r,r,r/2)$, so their exact sum is
$3r\ne1$. Thus its normalized coefficient-leakage descriptor is

$$
 k_{\rm classical}=1,\qquad D_q^{\rm classical}=\tfrac12.
 \tag{2}
$$

For 3/8 all output weights are exactly representable and the
rounded row sums are $(0,r,1-r,1)^T$. Their weighted sum is
exactly $1/2$. Its two third-order weights are
$(3/4)(r^2-r)+1/2$ and $(1+r)/8$. After subtracting the
targets and dividing by their symmetries and $u$, the two
signed conventional grade-three leaks are respectively

$$
 \frac{3\delta(r-2/3)}{8u},\qquad
 \frac{\delta}{8u}.
$$

The latter is nonzero; their largest absolute value gives

$$
 k_{3/8}=3,\qquad
 D_q^{3/8}=
 \begin{cases}
  1/48,&q\text{ even},\\
  1/48+u/96,&q\text{ odd}.
 \end{cases} \tag{3}
$$

Equations (2)–(3) hold for all the indicated significand
precisions, independently checked at every $q=2,\dots,113$.
They concern storage of mathematical coefficients only.

|Published coefficient-conversion comparison|p5|p6|p7|p8|
|---|---:|---:|---:|---:|
|Leading grade, then magnitude: rank|.932|.954|.987|1|
|Same-grade magnitude log skill|.978|.938|.973|.995|
|Positive same-grade coverage|.702|.733|1|.667|
|Signed contraction through grade three, skill|>.9999997|>.9999998|>.9999998|>.9999998|

The grade comparison is lexicographic/asymptotic; the actual
finite-step error also depends on the relative magnitudes of
the derivatives and powers of $h$. On the present cells,
the median classical/3/8 coefficient-conversion error ratio
is about 2,703 at the coarse steps and 722,566 at the fine steps
in each format. Yet the corresponding median *total increment*
ratios lie between .88 and 1.21 across precision/step blocks.
Their common stability polynomial and large difference in storage
leakage do not suffice to identify the smaller total arithmetic
or truncation error.

## 5. Arithmetic and overhead

Each local evaluation uses the same explicit direct Butcher
representation, ordered sums and separate multiplication/addition,
skipping exact zero coefficients and trailing unused stages,
MPFR RNE with no exponent limits and no fused operations.
The error splits are:
- exact-intended increment versus the independent true increment;
- exact rounded-coefficient increment versus exact-intended;
- rounded initial state increment versus exact initial state;
- low-precision increment versus high-precision evaluation at the
  same rounded tableau and start;
- total increment and final stored-state error separately.

We additionally evaluate an **oracle RHS** using exact rational
arithmetic on the represented stage state, rounded once to the
active precision. It isolates the model in which stage formation,
returned slope storage and output formation are the respective
arithmetic error sources. The full RHS column also includes
rounding in the fixed arithmetic program for the ODE. Internal
rational constants are rounded once in that implementation.
There is no claim of equal rounding behavior under alternative
algebraic formulations or FMA.

Arithmetic is compared as the RMS over the same six states of
the actual increment error divided by $u|h|\|f(y)\|_{\rm RMS}$.
The simple static small-step energy $K_0$ from the consolidated
scorecard weights the output summation, stage state addition
and stored RHS terms. The contextual version multiplies the
stage contribution by the averaged derivative ratio
$\|D f(y)\operatorname{diag}(y)\|_F^2/\|f(y)\|_2^2$ (with
the stated output weights for SPD). Its predicted normalized
RMS is divided by $\sqrt6$ in the independent relative phase
model. Neither is an assured RNE bound.

|Published arithmetic log-ratio skill|p5|p6|p7|p8|
|---|---:|---:|---:|---:|
|Static $K_0$, full RHS|.699|.627|.193|.397|
|Context energy, full RHS|.764|.666|.211|.397|
|Static $K_0$, exact-once-rounded RHS|.646|.647|.218|.308|
|Context energy, exact-once-rounded RHS|.700|.696|.239|.308|

The median oracle actual/predicted contextual normalized RMS
is 1.018/1.063/1.042/1.067 across p5–8; full RHS is
1.251/1.240/1.202/1.217. The full ten/ninetieth percentiles
and model-specific figures are recorded. Static and contextual
energy predict final stored-state arithmetic poorly: the
published rank concordances for static $K_0$ are
.541/.589/.533/.578. For the nearly tied fixed-$R$ p4 family
even the oracle increment ranks are near chance. Maximum
coefficient magnitudes and unit absolute-path envelopes remain
useful warnings, not universal calibrated scalar rankings.

### Computational cost of obtaining the intrinsic scores

Once the signed principal coefficient vector is known, both
normalizations and all three conventional vector norms are
linear scans of the same tree list. Conventional conversion
requires division by one fixed integer $t!\sigma(t)$ per entry.
The exponential tree-count expense lies in computing the
weights, not in choosing the vector norm. A signed profile
retains essential information at little extra storage cost
compared to extracting and discarding it after taking a norm.
The problem-aware signed contraction additionally requires the
ODE derivative information, so must not be represented as
equally cheap or equally intrinsic.

For binary conversion the direct formulas (1) take only
$O(s+\operatorname{nnz}(A))$ scalar operations; the static
output/stage/store energy and unit absolute-path propagation
have the same dependence. Exact integer bit costs depend on
the coefficient bit lengths. The exact linear polynomial can
be found by a chain recurrence alone.

|Order|Principal grade trees|All trees through principal grade|
|---:|---:|---:|
|4|9|17|
|5|20|37|
|6|48|85|
|7|115|200|
|8|286|486|

An illustrative warm-cache Python/GMP computation on this
panel gave p8 median exact tableau profile time about 5.0 ms,
relative maximum scan 10 microseconds, conventional L2 squared
from relative entries 93 microseconds, one-precision leakage
including coefficient rounding 89 microseconds, and static
conditioning from the rounded tableau 46 microseconds. The
timing receipt is not a platform-independent benchmark;
overhead.py checks the direct formulas exactly and repeats the
timings on the current machine.

## Conclusion

Retain the signed conventional and/or relative residual vector
as the mathematical record. For a small summary, relative maximum
and a conventional L2 companion are inexpensive ways to describe
the **same** principal residuals under different derivative-scale
conventions. Neither is a universal accuracy ranking. Keep linear
order and leading chain magnitude, and the exact coefficient
leakage grade and magnitude at the intended binary precision,
separate from truncation. Report an arithmetic-energy or absolute
path diagnostic only with its implementation/reference-test
convention. It does not remove the need to assess actual problem
geometry, especially matched stability polynomials, nonlinear
invariants and final stored-state errors. The evidence is now
strong for this separation, not for adding fitted or expensive
universal scalar scores.

## Reproduction

All frozen data are compressed once, without copying the prior
ODE caches or public source PDFs. The exact rational matrix
programs and independent reference routines are complete.
Run bash reproduce.sh with the previous research directory
as its sole argument (defaults to the containing research
directory). Dependencies: Python, gmpy2, python-flint, NumPy,
SciPy and SymPy. The exact order conditions, signed profiles,
reference enclosures, mixed jets, direct experiments, no-fit
summary, source-table and structural audits, and binary identities
are regenerated and checked against REPRODUCE.sha256.
The illustrative runtime measurements are rerun but not held
to byte-identical timings. Check distributed files with
sha256sum -c SHA256SUMS.
