# Stump-contraction Gram bounds for the Euclidean principal error

The sharp Euclidean principal-error minimax depends on signed
coefficients, as shown in the
[earlier exact theorem](../erk-accuracy-euclidean-minimax).
We derive a semidefinite upper relaxation using the contraction
properties of stumps, and a cheaper sparse linear-programming bound
using quartets of stumps. Both are mathematically defined without
fitting application frequencies.

Neither improves the empirical scorecard. On all actual order-four
and order-five profiles in the selected panel the Gram relaxation
is exactly conventional L1. Its improved higher-order worst-case
bounds do not improve the measured error rankings. The relaxation
itself need not equal the sharp Euclidean norm.

Two exact supplements are included:
- [Grade-five saturation](grade5-saturation.md): precisely 128 of
  512 full-support sign patterns attain conventional L1 in the
  Euclidean derivative class. Classical RK4 does; 3/8 does not.
- [Strict relaxation gap](relaxation-gap.md): two exact rational
  17-stage order-four tableaux have the same entire stability
  polynomial, absolute residuals and stump-Gram score 9, yet
  true Euclidean minimax 9 and strictly below 8.9999.

## 1. Gram contraction under a stump

Fix grade $n$, Euclidean derivative norms
$\|D^k f(0)\|_{2\to2}\le1$ through degree $n-1$ (including
$\|f(0)\|_2$), and conventional grade-$n$ residuals $\mathbf e$.
Every elementary differential $F_t$ has norm at most 1.

A simple stump has a root, one missing child, and fixed side
subtrees $s_1,\ldots,s_l$. Inserting $t$ gives
$S(t)=[t,s_1,\ldots,s_l]$, of grade $|t|+c$, where the cost
$c=1+\sum_i|s_i|$. The associated linear map is

$$
 L_S(\mathbf v)=D^{l+1}f(0)(\mathbf v,F_{s_1},\ldots,F_{s_l}).
 \tag{1}
$$

It has norm at most 1. This is one-hole subtree substitution,
not arbitrary root merging of elementary differentials.

For each grade $r$, define

$$
 (G_r)_{tu}\coloneqq \langle F_t,F_u\rangle,\quad |t|=|u|=r.
 \tag{2}
$$

Insertion by a fixed stump is injective on trees of grade $r$
(cancellation of root child multisets). Let $P_S$ select the
corresponding grade-$r+c$ output indices. Applying (1) to every
linear combination of input trees gives

$$
 G_r-P_S^TG_{r+c}P_S\succeq0,\qquad r+c\le n.
 \tag{3}
$$

Every one-hole substitution factors into simple root stumps along
the path from its hole to its root. Costs add. Composing the
selection matrices and telescoping (3) proves the constraint
for every composed stump at its correct cost. Thus simple root
stumps suffice; the identity context adds no constraint.

One can instead start with a single Gram matrix of all grades.
Setting its cross-grade blocks to zero preserves every constraint:
a given context increases all orders by the same fixed cost, so
its difference matrix becomes block diagonal with the corresponding
positive semidefinite principal submatrices. The top-grade
objective is unchanged. Grade blocking is therefore exact for
the relaxation, not a claim of actual cross-grade orthogonality.

## 2. The semidefinite upper relaxation

Require every $G_r\succeq0$, diagonal entries at most 1, and
all constraints (3). Define

$$
 D_{\rm G}(\mathbf e)^2\coloneqq\max_G \mathbf e^TG_n\mathbf e.
 \tag{4}
$$

The feasible set is compact, and every actual derivative jet
is feasible. For the sharp Euclidean minimax $\mathcal E_n$,

$$
 \mathcal E_n(\mathbf e)\le D_{\rm G}(\mathbf e)\le\|\mathbf e\|_1.
 \tag{5}
$$

The final inequality follows from the Gram realization with
unit diagonal bounds. The square root of (4) is a norm on signed
coefficients (a supremum of seminorms, with a positive diagonal
feasible family). It is only an upper relaxation: individual
linear slices of a symmetric tensor do not characterize its
joint multilinear norm. The strict-gap supplement proves this
limitation even with all context costs included.

For grades through four, the actual Euclidean norm always
equals L1, hence (4) does too. For the earlier four-tree mixed
sign example, (3) for composed unary extension and the binary
stump with side leaf gives the same sharp parallelogram bound.
Thus (4) is exact for both sign profiles and their unary
extensions.

### Rank-one saturation test

For signs $s_t=\pm1$ set $(G_r)_{tu}=s_ts_u$. Each difference
in (3) vanishes if $s_{S(t)}/s_t$ is constant over its input
grade. Match the signs of the nonzero top coefficients and
solve the remaining sign equations over $\mathbb F_2$.
A solution proves $D_{\rm G}=\|\mathbf e\|_1$.

For full support this is also necessary: attaining the L1
bound forces a unit-diagonal rank-one top Gram with these
signs. Iterated unary contraction then forces each lower
Gram to equal its selected top submatrix (the difference is
PSD with zero diagonal, hence zero). Every other context
difference also has zero diagonal and vanishes. For partial
support the rank-one test is sufficient, not asserted necessary.

|Grade|Unique profiles|Exact sign-Gram saturation|Packed Gram variables|Root-stump LMIs|
|---:|---:|---:|---:|---:|
|2|1|1|2|1|
|3|1|1|5|3|
|4|1|1|15|7|
|5|13|12|60|15|
|6|8|7|270|32|
|7|5|2|1,446|69|
|8|8|0|8,116|154|
|9|4|0|49,157|354|

All noncontrol tableau profiles of grades five and six saturate;
only the manufactured mixed-sign controls do not.
The true Hilbert saturation theorem in the supplement
distinguishes classical RK4 and 3/8 although the relaxation
does not.

## 3. Sparse Hadamard-stump packing

Suppose two distinct inputs $t,u$ of equal grade and two
composed stumps of equal cost give four distinct outputs
$S(t),S(u),T(t),T(u)$ at grade $n$. Suppose all four coefficients
are nonzero and the sign products within the two pairs are
opposite. Extract an equal absolute mass $m$ from the four
coefficients, retaining their signs.

For any feasible Gram vectors, contraction and the
parallelogram law give a bound

$$
 m\big(\|F_t+F_u\|_2+\|F_t-F_u\|_2\big)\le 2\sqrt2\,m
$$

(up to global signs in the two groups), rather than the
ordinary triangle bound $4m$. Enumerate all such quartets of
distinct top indices, retaining a witness context path.
Allocate masses subject to

$$
 \sum_{Q\ni t}m_Q\le|e_t|,\qquad m_Q\ge0,\qquad
 M\coloneqq\max\sum_Qm_Q.
 \tag{6}
$$

Splitting terms between quartets is allowed but using coefficient
mass twice is not. Applying the quartet bounds and the triangle
bound on the remaining mass proves

$$
 D_{\rm G}(\mathbf e)\le
 \|\mathbf e\|_1-(4-2\sqrt2)M.
 \tag{7}
$$

This sparse LP is much cheaper than the full SDP. It is a
signed upper score, not a fitted aggregate or claimed norm.

Rounded LP proposals have exact rational feasible primal
masses and dual nonnegative tree weights $y_t$ with
$\sum_{t\in Q}y_t\ge1$. Thus the verified packing mass is at
most $M$, which is at most $\sum_t|e_t|y_t$. Every candidate
quartet and every selected context path is checked exactly.
For the 41 normalized profiles the interval widths for the
optimal packing bound (7) are at most $3.83\cdot10^{-11}$.
The exact four-tree example attains (7); in general it is
weaker than (4). The grade-nine named profiles have normalized
packing upper bounds .9191–.9488.

## 4. Rigorous numerical certificates

CVXOPT and SCS only propose matrices. The normalized rational
objective is approximated by a dyadic vector; the L1 triangle
bound on the Gram score proves an exact Lipschitz transfer.

For the primal, round the matrices to dyadic integers, add
decreasing grade-dependent diagonal shifts to repair all PSD
constraints, and rescale by one divisor to satisfy diagonal
bounds. Every repaired matrix and context difference is
checked exactly.

For the dual, choose nonnegative diagonal multipliers
$\lambda_t$ and PSD matrices $Y_{S,r},Z_r$. The exact
linear-form identity is

$$
 \sum_t\lambda_t G_{tt}-\mathbf e^TG_n\mathbf e
 =\sum_r\langle Z_r,G_r\rangle+
 \sum_{S,r}\langle Y_{S,r},G_r-P_S^TG_{r+c}P_S\rangle.
 \tag{8}
$$

It bounds the squared objective by $\sum_t\lambda_t$.
Rounding, diagonal repairs and exact residual construction
give the checked dual witnesses. Exact fraction-free
Sylvester elimination checks all relevant PSD conditions.
Numerical solver feasibility/optimality flags are not proofs.

At grade nine, the full dual proposals did not yield a useful
tight upper certificate. We keep exact packed integer primal
matrices and the independent sparse-packing upper bounds,
rather than duplicate dense factor/dual data. These four
full-SDP optima remain numerically unresolved. The compact
primal-only witnesses were independently rechecked by exact
elimination, including their largest grade blocks.

A scalar signed polynomial jet also gives a rigorous lower
bound for the true Euclidean minimax. A feasible relaxed Gram,
in contrast, is a lower bound only for the relaxed optimum.

## 5. Empirical comparison, no new ODE solves

The frozen selection contains 36 actual method records and
nine manufactured controls, 41 unique normalized profiles
after deduplication. It reuses the exact optimizer and embedded
pair panels, all p7 high-order original/matched tableaux,
and the two named p8 parent families, both original and
matched. Algebraic optimizer tableaux are their certified
rational reconstructions, not claims about exact algebraic
signs of tiny residuals. Existing pedigrees, model holdouts
and weights are retained; the related p4 panel is separate.

Compare predicted and observed same-order log ratios of
principal Euclidean errors. All predictions are no-fit.
For interval scores we use extremal possible squared log-ratio
discrepancies, obtaining a conservative skill interval;
this descriptive statistic is not population or PCA explained
variance. Ranks count unresolved overlaps explicitly. The
finite fine-step error comparison and discovery results are
also retained, using the existing observations.

|Held-out panel|p|Conv L1|Conv L2|Relative max|Packing bound|Stump Gram skill interval|
|---|---:|---:|---:|---:|---:|---:|
|p4 optima|4|−4.187|−.683|0|−4.187|−4.187 exact|
|Embedded|4|.494|.659|.790|.494|.494 exact|
|Embedded|5|.566|.716|.883|.566|.566 exact|
|Embedded|6|.614|.783|.713|.612|[.6162693,.6162697]|
|Embedded|7|.603|.745|.614|.573|[.5258,.5517]|
|Embedded|8|.549|.606|−.432|.526|[−.584,.850]|
|Matched R|7|.329|.367|.510|.307|[.2577,.3100]|
|Matched R, named only|8|.292|.339|.098|.277|[−.314,.545]|
|Uncorrected high-order|7|.298|.419|.930|.260|[.2342,.2448]|

At matched order seven, Gram, packing and L1 all have rank
concordance .6806 versus relative maximum .7639. The wide
order-eight Gram intervals leave the named-pair rank
unresolved. Packing has determined ranks, but the same as
L1 here. The tighter worst-case bound does not yield a
uniformly better actual error predictor. No new default
intrinsic score is warranted.

## Reproduction

The frozen normalized coefficients and scales are in
profiles.json.gz, extracted exactly from the earlier
[derivative-minimax-envelope packet](../erk-accuracy-derivative-minimax-envelope).
The source hashes identify the reused data, not duplicated
ODE caches. The exact sign, sparse packing and remaining
dyadic witnesses are in the corresponding certificate files.
The grade-five and gap supplements have independent
integer/rational checks.

Run bash reproduce.sh with the upstream derivative-envelope
sibling present (or pass its absolute directory as argument).
Certificate verification and the descriptive statistics
require Python, gmpy2 and NumPy; optional numerical proposal
generation additionally uses SciPy, CVXOPT and SCS.
The exact replay may take about two minutes due to large
integer principal minors. Do not use the development
--estimate shortcut as a proof replay.
Check the distributed files with sha256sum -c SHA256SUMS.
No new application census entry, ordinary stage-bound
improvement or Lean theorem is claimed.
