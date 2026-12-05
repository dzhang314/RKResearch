# Derivative-bounded minimax principal error versus measured accuracy

## Result

The conventional principal coefficient $\ell^1$ norm has a precise
minimax meaning, but that meaning should not be confused with predicting
the accuracy of actual ODE solves. Using the real derivatives of an
ODE at its initial state in the sharp derivative-bounded envelope
can overestimate its actual principal error by many orders of
magnitude. The largest identified loss comes from replacing a specific
sparse derivative tensor by its unrestricted induced operator norm.
Cancellations within elementary differentials and across trees produce
further losses.

We reproduce all three residual normalizations and compare $\ell^1$,
$\ell^2$, and $\ell^\infty$ on previously measured local errors.
The more narrowly controlled, identical-stability-polynomial panels
show why even the sharp bound is often a weak ranking. There is no
uniform winning normalization or norm. In particular, the conventional
$\ell^1$ minimizer of four-stage order-four methods can greatly
improve a derivative-bounded envelope without improving actual
principal errors on a new set of states.

No new ODE solves or independent application counts are included. We use
2,304 exact method/state principal contractions, 33,989 literal lower
order-condition checks, and 6,720 prior finite-step observations.

## 1. The three normalizations

For a rooted tree $t$ of order $n=p+1$, define

$$
 \delta_t\coloneqq \mathbf b^T\!\boldsymbol\Phi_t(A)-1/t!,
 \qquad e_t\coloneqq\frac{\delta_t}{\sigma(t)},
 \qquad r_t\coloneqq t!\delta_t.
 \tag{1}
$$

Here $\sigma(t)$ is the tree symmetry factor. The **raw** defect
$\delta_t$ omits the symmetry and factorial scaling; the
**conventional** defect $e_t$ is the B-series coefficient of the
corresponding elementary differential; the **factorial-relative**
defect $r_t$ is the residual of the normalized order equation.
This explicitly resolves the possible ambiguity in "unscaled".
The principal local error vector is $h^n\sum_t e_t F_t$.

For comparison, the earlier
[sharp minimax theorem](../erk-accuracy-scorecard-synthesis/principal-error-minimax.md)
gives the exact worst-case norm of the principal coefficient, over
finite-dimensional normed spaces and vector fields with fixed
pointwise derivative bounds $m_k$, as

$$
 \sum_{|t|=n}|e_t|\prod_{v\in t}m_{\deg^+(v)}.
 \tag{2}
$$

When $m_k=F/L^k$, every tree of order $n$ carries the common factor
$F^n/L^{n-1}$. Thus the conventional $\ell^1$ norm is a sharp
minimax principal error constant for that derivative class.
This is a theorem about a worst-case class, not a probability model
of ODEs, and its sharpness need not hold with arbitrary further
structure or a fixed Euclidean dimension.

## 2. How much information do the bounds discard?

For an actual polynomial vector field at a specified state, use the
state $\ell^1$ norm and the exact induced multilinear operator
norms $m_k=\|D^k f\|_{1\to1}$. Such a multilinear norm is the largest
output $\ell^1$ norm on a tuple of standard basis coordinates:
expanding arbitrary inputs in the basis proves the upper bound,
and the maximizing basis tuple attains it.

Define an absolute derivative contraction recursively:

$$
 \mathbf M_\bullet\coloneqq |f|,\qquad
 \mathbf M_{[t_1,\ldots,t_k]}
 \coloneqq |D^k f|(\mathbf M_{t_1},\ldots,\mathbf M_{t_k}).
 \tag{3}
$$

The tensor absolute values are entrywise. Induction gives
$|F_t|\le\mathbf M_t$ componentwise and
$\|\mathbf M_t\|_1\le\prod_{v\in t}m_{\deg^+(v)}$.
Consequently

$$
\begin{aligned}
\Big\|\sum_t e_t F_t\Big\|_1
&\le \sum_t|e_t|\|F_t\|_1\\
&\le \sum_t|e_t|\|\mathbf M_t\|_1\\
&\le \sum_t|e_t|\prod_{v\in t}m_{\deg^+(v)}.
\end{aligned}
\tag{4}
$$

The successive ratios in (4), going from the largest quantity to
the smallest, separate three losses:

1. **Operator structure:** replacing the actual absolute derivative
   tensors by their scalar induced norms.
2. **Within-tree cancellation:** replacing actual elementary differentials
   by the absolute derivative recursion.
3. **Cross-tree cancellation:** replacing the signed sum of tree
   contributions by the sum of their individual norms.

All inequalities and contractions are checked in exact rational
arithmetic for the frozen polynomial states. Derivative order
above the polynomial degree vanishes exactly. In the augmented-clock
experiment, the derivative class is in the full augmented state,
but the error norm excludes the clock component. This is a legitimate
upper bound for the physical-coordinate error.

The three predictive envelopes are problem-conditioned, not new
intrinsic tableau measures. A fourth conditional score restricts
the conventional $\ell^1$ norm to trees with nonzero derivative
bound. The signed elementary differential contraction is the
exact problem-side principal vector, not a new scalar invariant.

## 3. Data and accounting

The frozen inputs are reused from:

- [Equal stability polynomial high-order study](../erk-accuracy-equal-stability-polynomial-high-orders):
  18 original and 18 Picard-corrected explicit rational tableaux,
  orders seven through eleven, 12 distinct smooth polynomial
  equations, four states and three steps per formulation. The
  corrected tableaux share the complete $P_{p+1}$ stability
  polynomial within each order; nonlinear principal coefficients
  are unchanged. Original and corrected panels are analyzed
  separately and dependent pedigrees retained.
- [Embedded adaptive study](../erk-accuracy-embedded-adaptive):
  8 pairs, 16 exact rational outputs of orders four through eight,
  12 distinct smooth polynomial formulations, two states and four
  local steps. Within the same order, common named designer
  lineages are conservatively grouped. No adaptive solve is
  repeated.
- [Exact four-stage order-four optimizers](../erk4-principal-minimizers-empirical):
  six certified algebraic optima reconstructed by exact rational
  clocks with coefficient enclosures below $2^{-480}$, plus the
  classical RK4 and 3/8 tableaux. These are evaluated on the
  embedded packet's polynomial states by exact principal
  contraction only. This panel is a related-family comparison, not
  eight independent designs.

No new structural count is claimed; model sets overlap and are
not pooled as independent applications. Each has its original
whole-formulation discovery/holdout division. The frozen inputs,
upstream hashes, and exact equations are retained in the compact
`panels.json.gz` and `source-manifest.json`.

|Panel|Exact method/state contractions|Exact lower conditions|Reused measured finite-step observations|
|---|---:|---:|---:|
|High-order original and matched|1,728|33,118|5,184|
|Embedded pair outputs|384|807|1,536|
|ERK4(4) optimum panel|192|64|0|
|Total|2,304|33,989|6,720|

These are calculations, not independent samples. The old local
reference checks remain in their source packets; the new exact
principal comparisons require no flow estimation. High-order
observed local-error vectors are retained as physical-coordinate
norm logarithms. The embedded observations retain Euclidean norms
converted from the previous RMS logs; they are not claimed to be
observations of the $\ell^1$ error.

## 4. Sharp-envelope slack on actual derivatives

The following are weighted medians of base-two logarithms of the
ratios in (4) on the six held-out formulations per panel.
Domains, models within a domain, method pedigrees, methods within
pedigrees, and states are balanced. Medians of components need
not sum to the median of the whole ratio.

|Panel|Order|Operator structure|Within-tree|Cross-tree|Whole bound / exact principal norm|
|---|---:|---:|---:|---:|---:|
|ERK4(4) optima|4|4.75|1.28|0.67|7.24|
|Embedded outputs|4|4.79|1.36|0.91|7.35|
|Embedded outputs|5|6.71|1.41|1.53|9.56|
|Embedded outputs|6|9.10|1.70|2.29|12.56|
|Embedded outputs|7|10.08|1.84|1.18|13.31|
|Embedded outputs|8|12.19|2.17|2.81|16.78|
|Matched complete R|7|9.12|1.58|1.43|11.18|
|Matched complete R|8|10.67|1.95|1.66|14.01|
|Matched complete R|9|11.94|2.16|1.90|15.95|
|Matched complete R|10|12.36|2.23|2.60|16.52|
|Matched complete R|11|12.80|2.73|3.48|17.96|

Thus on the selected high-order states the sharp derivative-bounded
worst-case envelope can be thousands to hundreds of thousands of
times larger than the actual principal coefficient. The largest
logarithmic source of slack is generally the unrestricted tensor
norm, even when (2) uses the **actual** derivative norm of that
problem. Cross-tree signs remain important, particularly for
predicting relative accuracy among methods whose residual norms
are close. These figures do not estimate an application distribution.

The envelope is a bound on the principal term only. In the
high-order panel, 72 observations per step length have zero
principal envelope (the autonomous affine control at matched
$P_{p+1}$) but positive true local error at higher grades. Even
when the bound is nonzero, four coarse observations exceed
$h^{p+1}$ times it: the order-eleven weighted-23 tableau and its
polynomial-matched version on capacity competition (ratio 1.086)
and primal-dual flow (ratio 2.734). At the two smaller steps there
are no such exceedances with a positive bound. Higher-order terms
are not controlled by (2); the theorem must not be presented as
a rigorous finite-step certificate.

## 5. No-fit relative accuracy comparison

For two same-order methods evaluated at the same model, state and
(if relevant) step, the prediction is the difference of the
logarithms of their scores. The target is the difference of their
exact principal norm logs or actual local-error logs. The
no-fit skill is

$$
 1-\frac{\sum_i w_i(\ell_i-\widehat\ell_i)^2}
         {\sum_i w_i\ell_i^2}.
 \tag{5}
$$

The equal-error baseline is zero. A negative value is worse than
the baseline. Domain/model/state and distinct pedigree-pair
weights are fixed, no fit is used, and the affine ties are excluded
from nonlinear ranking. This is not population or PCA explained
variance. The optima panel deliberately compares related methods;
all paired quantities are retained, but no independent-family
interpretation is applied to it. Nonlinear principal coefficients
in these comparisons are nonzero.

### Holdout skill against exact principal l1 norm

|Panel|p|Conv L1|Conv L2|Raw L1|Raw L2|Rel L1|Rel L2|Rel max|Derivative envelope|Actual tree triangle|
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
|ERK4(4) optima|4|−3.918|−.566|−4.318|−2.162|−1.784|−.075|0|−2.818|−1.153|
|Embedded|4|.489|.653|.194|.293|.560|.729|.784|.530|.686|
|Embedded|5|.579|.724|.369|.464|.692|.834|.885|.742|.861|
|Embedded|6|.614|.787|.514|.705|.490|.587|.716|.708|.721|
|Embedded|7|.680|.789|.584|.732|.834|.853|.591|.804|.942|
|Embedded|8|.563|.619|.377|.237|.591|.429|−.527|.612|.721|
|Matched R|7|.355|.394|.133|−.032|.489|.567|.516|.429|.555|
|Matched R|8|−1.502|−.873|−2.598|−2.567|−.374|−.120|.003|−.634|−.151|
|Matched R|9|.777|.818|.690|.776|.781|.812|.801|.808|.928|
|Matched R|10|.925|.893|.919|.877|.844|.872|.871|.918|.935|
|Matched R|11|.883|.862|.876|.838|.903|.896|.885|.889|.981|

The complete summary includes conventional maximum, raw maximum,
visible-tree $\ell^1$, absolute-jet envelope, Euclidean target,
original unmatched panel, full/coarse/fine measured local-error
comparisons, ranks and coverage. The finest observed high-order
$\ell^1$ errors agree closely with the corresponding principal
comparisons. For matched order eight they give skill −1.502,
−.873, and .003 for conventional L1, conventional L2, and relative
maximum, respectively. Rank concordance is .271, .271, and .604.
Even knowing the exact individual elementary differential norms
but discarding inter-tree signs gives skill about −.150.

For matched order eight, the deficit of conventional L1 compared
with conventional L2 survives every leave-domain-out comparison
(skill difference between −.832 and −.556), as well as every
leave-pedigree-out comparison (between −1.152 and −.060).
At matched order ten its advantage over conventional L2 survives
each domain deletion (.008 to .063), but only two distinct
pedigrees are present so leave-one-pedigree-out cannot be
evaluated there. The method populations remain small and
purposeful; these are sensitivity ranges, not confidence intervals.

The raw normalization without symmetry is not a uniform improvement.
It happens to do well at order ten, but does worst among the
compared L1 measures on the matched order-eight group. The sign
and direction of the residual vector are fundamental information
that no one of these unsigned norms retains.

## 6. Conventional L1 optimum compared with L2 and controls

On the polynomial held-out states used here, the exact
principal-norm comparison of the eight four-stage order-four
tableaux gives these domain-balanced geometric ratios to classical
RK4:

|Tableau|Derivative-profile envelope|Exact principal l1|Exact principal l2|
|---|---:|---:|---:|
|Classical RK4|1|1|1|
|3/8|.841|.962|.967|
|Conventional L1 optimum|.707|1.003|1.025|
|Conventional L2 optimum|.716|1.020|1.049|
|Conventional lexicographic optimum|.726|1.031|1.065|
|Relative L1 optimum|.716|.979|.992|
|Relative L2 optimum|.713|1.010|1.033|
|Relative lexicographic optimum|.776|.976|.987|

The conventional L1 optimum has the smaller actual principal L1
and L2 norm than the conventional L2 optimum in 90% of the
weighted states, and the smaller derivative envelope in every
state. Nevertheless classical RK4 attains the smallest principal
L1 norm among these eight tableaux in 60% of the weighted states,
the 3/8 rule in 20%, the conventional L1 optimum in 10%, and
the conventional lexicographic optimum in 10%. These are weighted
fractions of a small, related-family panel, not population
probabilities. It is possible to optimize the exact minimax
quantity quite successfully while obtaining no corresponding
practical gain.

This complements rather than repeats the earlier broad actual
finite-step and long-time comparisons of these optima: here the
new calculation is the exact derivative-bounded envelope and
its gap decomposition on the frozen polynomial states.

## Conclusion

Conventional L1 is mathematically principled as a sharp worst-case
principal coefficient bound for a specified derivative class.
Factorial-relative max and L2 have the canonical tree-test
interpretation and often perform better in empirical relative
accuracy comparisons, but not universally. The actual derivative
norm envelope, the tighter absolute tensor bound, and even the
true unsigned individual tree contributions lose important
problem structure and signed cancellation. There is no reason
to promote another universal default from this study, or to
claim that minimizing any of the nine unsigned norms suffices
to optimize real ODE accuracy.

## Reproduction

The frozen tables, ODE expressions, initial states and reused
observed error norms are in `panels.json.gz`; exact upstream
provenance hashes in `source-manifest.json`. `prepare.py`
records how these inputs were extracted (the upstream local
raw caches can be recovered by their own replays). The new
standalone replay needs only the frozen inputs, Python, NumPy
and gmpy2. It does not run the preceding ODE solvers.

`bounds.py` checks all exact lower order conditions, derivative
tensor bounds and signed contractions. `analyze.py` produces the
hierarchical comparisons. `EXPECTED.sha256` commits to each
generated exact-bound log packet and summary. Use
`bash reproduce.sh` for an independent fresh replay, or
`sha256sum -c SHA256SUMS` to check the distributed files. These
are mathematical/exact rational and empirical results, not Lean
formalization or ordinary-stage bound improvements.
