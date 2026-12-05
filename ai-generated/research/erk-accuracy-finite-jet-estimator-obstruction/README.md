# Limits of error estimation from finitely many sampled derivatives

## Finite-step obstruction

**Theorem.** A deterministic algorithm that accesses a scalar autonomous
vector field only by finitely many pointwise derivative queries cannot
give a finite universal error bound for an IVP step. This remains true
if the queried derivative orders are arbitrarily large but finite and
the vector field is restricted to bounded, strictly positive,
real-analytic functions on the real line.

**Proof.** Consider $y'=f(y)$, $y(0)=0$, at time 1. Run the algorithm
on the constant function $f=1$, assuming it terminates with finite
output and bound. Let $x_1,\ldots,x_s$ be all points it queries, and
let $m$ be the largest derivative order queried. Choose an even
integer $2k>m$. Define

$$
 P(x)\coloneqq\prod_{i=1}^{s}(x-x_i),\qquad
 f_M(x)\coloneqq 1+M\frac{P(x)^{2k}}{1+P(x)^{2k}},
 \qquad M>0.
 \tag{1}
$$

If there are no queries, use the empty product. At every query point
the difference $f_M-1$ vanishes through order $m$. The algorithm
therefore receives exactly the same answers, including when points
and derivative orders are chosen adaptively. Its output and bound
are unchanged.

On the other hand, $1\le f_M\le1+M$, so the exact solution exists
globally and is strictly increasing. Fix any $L>1$. Its travel time
to $L$ is

$$
 \int_0^L\frac{dx}{1+M P(x)^{2k}/(1+P(x)^{2k})}.
 \tag{2}
$$

The integrand is at most 1, and tends to zero with $M$ except at
finitely many points. Hence (2) tends to zero by dominated convergence.
Equivalently, remove neighborhoods of the finitely many zeros of
total length less than $1/2$; on the remaining compact set
$P^{2k}/(1+P^{2k})$ has a positive minimum, so (2) is less than 1 for
sufficiently large $M$.

For those $M$ the true solution at time 1 exceeds $L$. Since $L$
can be arbitrarily large while the algorithm returns the same output
and finite bound, the claimed universal bound cannot hold. $\square$

The assumption concerns the information available to the algorithm;
a known global Lipschitz bound, derivative bounds on an interval,
or a restricted symbolic model class can give substantially more
information. The theorem does not exclude error estimates or
certificates under such hypotheses.

### Explicit RK specialization

For an explicit tableau $A$, take the query points in (1) to be
the row sums $c_i$, and take $h=1$. Inductively, every stage value
is $c_i$ and every stage derivative is 1: this follows directly
from strict lower triangularity and $f_M(c_i)=1$.
Every consistent output weight vector therefore returns 1. Any
number of embedded companion outputs using these same stages all
agree exactly, although the true one-step error is unbounded as
$M$ increases.

This is a general information obstruction, not a claim about how
often large missed errors occur in ordinary applications.
A separate [exact Fehlberg 8(7) scalar decay witness](../erk-accuracy-embedded-adaptive)
shows that zero estimates can occur even on the standard linear
test equation in the absolute-stability region.

## Leading-order obstruction for shared-stage estimates

There is also a simpler, asymptotic obstruction, which concerns
a fixed linear combination of the stage derivatives.

**Proposition.** Fix the stage matrix $A$ of an order-$p$
Runge–Kutta method with weights $\mathbf b$. A stage-weighted
estimate

$$
 \boldsymbol\eta_h\coloneqq h\sum_i d_i\mathbf k_i
 \tag{3}
$$

can equal the signed local defect through grade $p+1$ for every
smooth vector field and initial value if and only if the same
stage matrix admits an output of order at least $p+1$.

**Proof.** The step with output weights $\mathbf b-\mathbf d$
is exactly the original step minus (3). The asserted agreement
of signed defect through grade $p+1$ means precisely that this
corrected output has local order $p+2$, i.e. RK order at least
$p+1$. Conversely, if $\mathbf b^+$ gives an output of order
at least $p+1$, take $\mathbf d=\mathbf b-\mathbf b^+$.
$\square$

The same conclusion holds for any nonzero constant calibration
of (3), by absorbing that constant into $\mathbf d$.
It does not require the method to be explicit. In terms of
the rooted-tree equations the condition is the linear system

$$
 \mathbf d^T\!\boldsymbol\Phi_t(A)=
 \begin{cases}
 0,& |t|\le p,\\
 \mathbf b^T\!\boldsymbol\Phi_t(A)-1/t!,& |t|=p+1.
 \end{cases}
 \tag{4}
$$

When the number of stages is below the requisite ordinary-order
bound, this is impossible for any explicit tableau of that size.
An even simpler obstruction is full rank of all order-through-$p$
Butcher weight vectors: then only $\mathbf d=0$ annihilates the
lower grades.

The latter obstruction applies to every primary output in the
eight published shared-stage pairs from the embedded-adaptive
packet:

|Pair|Higher exact order|Stages|Rank through $p$|Rank through $p+1$|Augmented target rank through $p+1$|
|---|---:|---:|---:|---:|---:|
|Cash–Karp 5(4)|5|6|6|6|7|
|Dormand–Prince 5(4)|5|7|7|7|8|
|Fehlberg 5(4)|5|6|6|6|7|
|DVERK 6(5)|6|8|8|8|9|
|Dormand–Prince 6(5)|6|8|8|8|9|
|Verner 6(5)|6|8|8|8|9|
|Fehlberg 8(7)|8|13|13|13|14|
|Verner 8(7)|8|13|13|13|14|

All ranks are exact over the rationals (and hence over the
reals). In particular none of these fixed stage matrices supports
even a second distinct output of order $p$.

The usual $p(p-1)$ difference is not such an estimator:
it instead approximates the lower-order local defect, as
characterized in the linked experiment. The proposition is
about universal signed leading-defect matching with fixed
stage weights, not a problem-specific or norm-only statistical
effectivity claim.

## Reproduction

The proof above is independent of computation. To verify the
table of ranks, run `python output_ranks.py path/to/tableaux.json`
on the frozen `tableaux.json` from
`erk-accuracy-embedded-adaptive`. The verifier uses only the
Python standard library. Its exact input hash and output
receipt are recorded in `output-ranks.json`. No ODE experiment,
new application census entry or Lean theorem is claimed.
