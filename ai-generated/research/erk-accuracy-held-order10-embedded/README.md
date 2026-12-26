# Embedded feasibility and adaptive error visibility for Zhang10

This extends the December 24 fixed-work held-constructor study on
Zhang's 16-stage, order-10 numerical-search candidate. The decimal
tableau is the author's public
[Zhang10 export](https://raw.githubusercontent.com/dzhang314/rktk/master/methods/Zhang10.txt),
SHA-256 9d0d4d02c123a3b554c5d7bd2fea77e86f7b80b69cb52f514f8a42fa85f64879.
The numerical candidate is not asserted to be an exact order-10
construction.

## Reweighting obstruction

For a specified stage matrix, the order conditions for output
weights are linear. The difference between two output vectors of
order at least nine must annihilate every Butcher weight vector
through order nine.

The integer interval replay `node certify.cjs Zhang10.txt` encloses
all 486 tree vectors for order at most nine and certifies full column
rank 16, even under independent coefficient perturbations of radius
1e-11. If one appends a stage at the computed endpoint (the primary
weights as the new row), the same rank calculation certifies full
column rank 17, including independent perturbations of the primary
weights used in the endpoint row. The smallest pivot bounds are
reported in `certificate.json`. Consequently, **conditional on an
exact order-10 method in the box**, there is no distinct order-nine
companion by merely changing the output weights in either stage
matrix. An endpoint stage is a particular additional stage, not a
general impossibility with one more stage.

At order eight, 15 independent rows yield a near-null direction
with support concentrated on stages 3, 10, 11, 14, 15 (one-based).
The residual on all order-eight-and-below equations for the
unchanged decimal data is less than 2e-71 in the interval replay.
This is numerical structure, not an exact order-eight certificate.

## Conditioning obstruction for one arbitrary appended stage

The endpoint-specific rank test can be replaced by a weaker but
much more general conditioning bound. Keep the original 16 explicit
stages and append any one explicit stage with abscissa $z\in[0,1]$.
The new row is otherwise unrestricted. Let $d\in\mathbb R^{17}$
be any output difference annihilating the Butcher weight vectors for
all trees of order at most nine. Throughout the same independent
$10^{-11}$ coefficient box for the original tableau,

$$
\left|\sum_{i=1}^{17} d_i c_i^9\right|\le2.45\cdot10^{-10}|d_{15}|,
\qquad
\left|\sum_{i=1}^{17} d_i c_i^{10}\right|\le1.27\cdot10^{-9}|d_{15}|
$$

Here $c_{17}=z$.
The primary quadrature error on $y'=t^{10}$ from zero to one
is positive and exceeds $1.42\cdot10^{-6}$ throughout the box.
Therefore any such difference calibrated to that error must have
$\|d\|_1>2230$. This is a lower bound on the worst-case gain
against independent bounded absolute errors in the stage samples,
not a bound on observed roundoff or a proof of embedded-pair
nonexistence. The result includes repeated and fresh clocks.

**Proof.** Define $v_i=(c_i-z)d_i$ for the original 16 stages.
Taking a rooted sum of a tree with the two-vertex tall tree
multiplies its weight vector by the clock. Consequently $v$
annihilates all original weight vectors through order eight:
subtract $z$ times the original through-order-eight equation
from its clock-multiplied equation through order nine. The new
coordinate cancels identically. In particular,
$\sum_i v_i c_i^j=0$ for $0\le j\le7$.

Let $U$ be the 15 selected order-eight-and-below rows in
`one-extra-clock.cjs`, and $J$ the 15 columns other than stage 15.
The exact interval calculation gives a rational matrix $R$ with
$\|I-RU_J\|_\infty<5.264\cdot10^{-5}$, so $U_J$ is invertible.
Thus $v=v_{15}k$, where $k$ spans the kernel of $U$ and $k_{15}=1$.
For the sparse zero-sum rational vector $k_0$ in the next section,

$$
\|k-k_0\|_\infty\le
\frac{\|RU k_0\|_\infty}{1-\|I-RU_J\|_\infty}
<6.625\cdot10^{-6}.
$$

The all-ones row belongs to $U$, so $\sum_i k_i=0$.
For each integer $m>0$, the zero sum of $d$ gives

$$
\sum_{i=1}^{17}d_i c_i^m
=\sum_{i=1}^{16}v_i \sum_{j=0}^{m-1} c_i^{m-1-j}z^j .
$$

No division by a clock difference is needed. For $m=9$, the
polynomial on the right can be replaced by any monic polynomial
$F$ of degree eight, since $v$ annihilates the lower powers.
For $m=10$, it can be replaced by $F(X)(X+s+z)$, where $s$ is
the sum of the eight roots of $F$. The leading two coefficients
agree; all remaining differences have degree at most seven.
Choose the eight rational roots specified in the replay, near
actual distinct clocks. Both $k$ and $k_0$ have zero sum, so
subtracting the value of either test polynomial at the reference
stage-15 clock does not change the read. Bounding this centered
read using $k_0$, the uniform error bound on $k-k_0$, and
$|v_{15}|\le\max(|c_{15}|,|1-c_{15}|)|d_{15}|$ gives the stated
signal bounds. The interval calculation splits the affine $z$
dependence for $m=10$, using $0\le z\le1$ without subdivision.
Finally $\sum_i d_i=0$ implies $\|d\|_1\ge2|d_{15}|$.
The primary degree-ten quadrature interval is positive and the
resulting certified gain lower endpoint is about 2254.78.

In the idealized case where this kernel is exactly supported on
one common clock and sums to zero, the same polynomial identity
shows exact blindness to every pure time monomial, and hence to
arbitrary pure time forcing (group the weights by distinct clock).
This is a structural corollary, not a claim that the original
approximate coefficients satisfy the idealized assumptions.

Replay: `node one-extra-clock.cjs Zhang10.txt`, with exact rational
outward intervals and a checked input hash. The result is in
`one-extra-clock.json`. The arithmetic and tree enumeration are
shared with `certify.cjs` via `interval.cjs`; its original certificate
output was verified byte-identical. Neither result has a new Lean
certificate. The separately exposed forcing-only probe in the
[neighboring study](../erk-accuracy-held-order10-forcing-probe/README.md)
is not subject to homogeneous ninth-order tree constraints. Its
sample gain of 5.45545 is a contrasting architecture, not a
universal estimator with the same requirements.

### Generalization by the number of distinct new abscissae

The one-stage proof does not require exactly one new stage. Suppose
$d$ annihilates all tree weights through order $p$ on an explicit
tableau extended by any number $n$ of additional stages occupying
$m$ distinct abscissae $z_1,\dots,z_m$, with $m<p$. Define

$$
P(X)\coloneqq\prod_{j=1}^{m}(X-z_j),\qquad v_i\coloneqq P(c_i)d_i
$$

on the old stages. The same rooted-sum multiplication shows that
$v$ annihilates all old tree weights through order $p-m$.
Moreover, for every polynomial $f$, divide $f=Pq+r$ with
$\deg r<m$. The quadrature conditions for $d$ imply that its
read of $r$ vanishes, and the new clocks are roots of $P$.
Thus $\sum_i d_i f(c_i)=\sum_{i\text{ old}}v_i q(c_i)$.

In particular, **any number of appended stages sharing one
abscissa in $[0,1]$ obeys exactly the preceding Zhang10 gain
obstruction**, regardless of their taps or output weights.
For two distinct new abscissae a certified rank of at least 14
through order seven restricts $v$ to at most two dimensions.
The following are certified rank *lower* endpoints on the same
coefficient box (`node clock-kernel.cjs Zhang10.txt`):

| Distinct new abscissae $m$ | Old order $9-m$ | Old kernel dimension at most |
|---:|---:|---:|
| 0 | 9 | 0 |
| 1 | 8 | 1 |
| 2 | 7 | 2 |
| 3 | 6 | 4 |
| 4 | 5 | 7 |
| 5 | 4 | 10 |
| 6 | 3 | 12 |

If no old abscissa coincides with a new one, the old output
difference is uniquely recovered from $v$. The new aggregate
weights at each distinct new abscissa are determined by the
first $m$ quadrature equations (an invertible Vandermonde
matrix), leaving at most $n-m$ within-clock degrees of freedom.
If $q$ old coordinates coincide with a new abscissa, add at
most $q$ free old coordinates to this dimension bound. These
are necessary dimension restrictions, not claims that every
kernel vector extends to a valid embedded difference. The
single-clock gain obstruction does not settle the two-distinct-
clock case.

## A negative control for a shared-stage estimator

The five stages have common abscissa except for the 2e-77
rounding discrepancy in stage 15. The adaptive fixture changes
only A[15,1] by -2e-77 to synchronize them exactly. Its estimator
direction is the five rationals with denominator 1e18 and
numerators

    -999722261312325018, 3280604518472961, 6710317840371263,
    -10268661046519206, 1000000000000000000

Their sum is exactly zero. Therefore this estimator is exactly
blind on every pure quadrature problem y'=g(t), for any step
size, whereas the primary formula has a nonzero relative
order-11 bush defect of approximately +1.5721e-5.
The rounded fixture direction has certified order-eight
homogeneous residual below 4.6e-20 and a nonzero order-nine chain
signal of magnitude 1.1164e-5. Neither the fixture nor its
near-null direction is claimed to be an exact embedded pair.

## Actual adaptive execution

We compare the same synchronized primary tableau using:
* the shared-stage direction, evaluated in a cancellation-free
  zero-sum form, with local-error controller exponent 1/9;
* step doubling, estimating the coarse-step error by
  (fine - coarse)/(1 - 2^-10), with exponent 1/11.
  Both controllers advance using the same coarse primary result.

Both start at h=1/8 on [0,1], use safety 0.9, factors restricted
to [0.2,5], and scale each local component by
tol*(1+max(abs(old),abs(candidate))). Actual local errors are
measured against the analytic flow from the actual preceding
numerical state. All accepted and rejected RHS calls are
counted, with first-stage reuse across the two trial paths and
on retries (47 calls per fresh doubled trial rather than 48).

There are 11 test mechanisms/parameter choices: the four scalar
fixtures from the fixed-work study, exponentially forced pure
quadrature, an oscillator, a fast scalar decay, and four
constant-coefficient forced equations y'=lambda*y+t^10 with
lambda = 1e-6, 1e-3, 0.1, 1. The last family probes the transition
from exactly blind quadrature to nonlinear/error-mechanism
visibility; it is one parameterized mechanism, not four
independent ODE families. The forced analytic local flow is
evaluated by its convergent exponential-integral series, avoiding
cancellation of inverse lambda powers.

The 474 runs include 132 configurations independently repeated
at 55 and 80 decimal digits. All 132 matched configurations
agreed in accepted/rejected/false-accept counts, RHS calls and
reported endpoint errors. The denser tolerance sweep uses
80 decimal digits. No binary64 behavior is implied.

The shared estimator accepts exactly three steps and spends
48 RHS calls on both pure quadrature tests, irrespective of
tolerance. Its scaled endpoint error plateaus at 7.45e-9 on
y'=t^10 and 1.28e-15 on y'=exp(t). At tolerance 1e-26 it
accepts all three steps despite oversized true local defects.
Step doubling reduces the endpoint errors to 2.17e-25 and
3.86e-26 respectively. Step doubling had zero true local-error
violations on every sampled accepted step (not a universal
guarantee).

The mixed test is not merely an exact-zero pathology. Maximum
true local error divided by the requested local scale among
accepted shared-estimator steps:

| lambda | max ratio | accepted violations (6 runs) |
|---:|---:|---:|
| 1e-6 | 320,520 | 75 |
| 1e-3 | 340.7 | 21 |
| 0.1 | 11.59 | 2 |
| 1 | 0.629 | 0 |

For the five nonquadrature controls (affine, decay32,
exponential, logistic, oscillator), the shared direction had
no local violations in the tested sweep and was substantially
cheaper at matched achieved endpoint-error thresholds.
For example, to obtain scaled global error at most 1e-16,
the smallest sampled RHS-call counts were:

| Problem | Shared | Step doubling |
|---|---:|---:|
| Affine | 204 | 468 |
| Decay32 | 1,325 | 2,489 |
| Exponential | 144 | 423 |
| Logistic | 110 | 327 |
| Oscillator | 144 | 423 |

These are minimum **sampled** work counts over the tolerance
sweep, not optimized or exactly matched tolerances. A controller
can be conservative without being universally dependable.
There is no contradiction between the fixed-work accuracy of
the primary tableau and the blindness of one nearly embedded
direction. The result distinguishes intrinsic accuracy,
availability of a cheap estimator, and estimator coverage
of the relevant elementary differentials.

Replay: `node certify.cjs Zhang10.txt`; `python adaptive.py`;
`python adaptive.py --extra`; `python summarize.py`.
The last command reads the two replay outputs if present, or
the compressed pinned observations otherwise. Requires mpmath.
No claim about the exact existence of the primary method or
an unrestricted stage lower bound is made.

### Two distinct appended clocks: a quantitative necessary bound

For two in-step clocks the same polynomial argument gives
$v_i=(c_i-z)(c_i-w)d_i$. The order-seven kernel is contained in
the two-dimensional kernel of 14 selected rows, with basis $k,l$
normalized on stages 10 and 15. Hence $v=\alpha k+\beta l$.
The degree-ten read is $\alpha S_1+\beta S_2$, where
$S_j$ is the degree-eight moment of the corresponding basis
vector plus $(z+w)$ times its degree-seven moment.
For any index $i$ with $k_i\ne0$, this equals

$$
a(c_i-z)(c_i-w)d_i + b(c_{15}-z)(c_{15}-w)d_{15},\qquad
 a=S_1/k_i,\quad b=S_2-a l_i.
$$

Because the full difference sums to zero, its read per unit
1-norm is at most half the range of these two coefficients
and zero. Take the smallest such bound for stages 6, 10, 11,
13, 14. The rational interval replay `node two-extra-clock.cjs Zhang10.txt`
uses inverse-residual kernel enclosures and covers the ordered
clock square by 8,256 rectangles (128 intervals per axis).
Moment enclosures use monic degree-seven and degree-eight
polynomials agreeing in their highest required coefficients,
so only the lower moments known to vanish are removed.
It certifies the absolute degree-ten read per unit 1-norm
less than $2.27\cdot10^{-7}$, uniformly including clock collisions.
With the earlier primary defect bound this gives sample-error
gain **greater than 6.25** for a calibrated general ninth-order
difference using at most two distinct in-step appended clocks.
This is weaker than the one-clock bound but still exceeds the
separate forcing-only gain of 5.45545. It is a necessary
condition, not an actual two-stage construction or optimal gain.

**Refinement.** The two-coordinate representations need not use
stage 15 as their second coordinate. Any two rows of the kernel
basis with a determinant bounded away from zero give a dual
representation of the same degree-ten read. The replay finds 37
such pairs. A convex combination of representations still
represents precisely the same linear functional, while its
coefficient range may be smaller. On each clock rectangle we
select the smallest interval range and then mix it with other
certified representations using fixed rational weights. No
optimality of that choice is required for the upper bound.
The refined replay also replaces the kernel-vector uniform error
bound by a componentwise one: if $E=I-RU_J$ and $e$ is the
error of the approximate kernel vector, use
$|e_i|\le |(RU k_0)_i|+\epsilon\sum_j|E_{ij}|$, with the
previous uniform bound $\|e\|_\infty\le\epsilon$.

The exact `--refine` mode on the same 8,256 rectangles certifies
read per unit 1-norm below $1.33\cdot10^{-7}$. Therefore the
calibrated gain is **greater than 10.67** (the printed lower
endpoint is about 10.69416). No existence assumption about the
embedded difference or convergence of the numerical candidate is
needed beyond the stated homogeneous equations. The original
replay output is unchanged; the refined output is retained in
`two-extra-clock-refined.txt`.

### Exact reduction of the two-stage lifting problem

For exactly two appended stages with distinct clocks $z,w$,
fix an output difference $d$ with both new weights nonzero.
It must annihilate the quadrature conditions through order nine.
For each tree $t$ of order at most eight, its two *scalar* new
stage weights $p_t,q_t$ are already uniquely determined:

$$
 d_{17}p_t=\frac{\sum_{i\le16}(c_i-w)d_i\Phi_{t,i}}{w-z},
 \qquad
 d_{18}q_t=\frac{\sum_{i\le16}(z-c_i)d_i\Phi_{t,i}}{w-z}.
$$

These follow by solving the homogeneous equation for $t$ and
for its rooted sum with the two-vertex tall tree. In particular
both leaf values are one. If the new clocks are disjoint from
the old clocks, they may equivalently be computed by dividing
$\sum_i v_i\Phi_{t,i}/(c_i-z)$ by $\sum_i v_i/(c_i-z)$,
and similarly for $w$. The first formula covers clock collisions.

For each nonleaf tree through order eight with children $t_j$,
check $p_t=\prod_j p_{[t_j]}$ and the analogous equation for $q$.
For each tree of order nine with at least two children,
check the homogeneous equation directly using those products:
all its child extensions have order at most eight. These checks
involve no unknown new matrix coefficients.

The remaining conditions are linear in the two new rows,
$a,b$ of lengths 16 and 17. For every tree $t$ through order
seven impose

$$
 a^T\Phi_t=p_{[t]},\qquad
 b_{1:16}^T\Phi_t+b_{17}p_t=q_{[t]}.
$$

For every tree $t$ of order eight impose

$$
 d_{17}a^T\Phi_t+d_{18}(b_{1:16}^T\Phi_t+b_{17}p_t)
 =-\sum_{i\le16}d_i\Phi_{[t],i}.
$$

The leaf equations give the specified row sums. Conversely,
if these linear equations and the product checks hold, induction
on the tree order verifies each new weight through order eight;
the last two types of order-nine checks verify every remaining
homogeneous equation. Thus for fixed clocks and difference this
is a necessary and sufficient lift criterion, not a generic
nonlinear search over 33 new taps. The cases of zero new output
weights reduce to the one-clock obstruction (for the gain bound).

The numerical illustration `python two-clock-lift.py` uses the
approximate order-seven kernel of the published decimal candidate;
it does not assert an exact kernel for those decimal numbers.
At $z=0.01,w=0.03444,\beta=0$ (basis normalized at old stages
10 and 15), the target gain is about 13.97. All product checks
through order eight have residual below $9\cdot10^{-14}$,
and the linear equations have residual below $4\cdot10^{-14}$
with maximum tap about 36.47. But a grade-nine branched condition
has residual $9.83\cdot10^{-6}$; changing the taps cannot remedy
that residual with the fixed difference. These are floating-point
illustrations, not a two-clock infeasibility certificate. The
next search can concentrate on the clocks and the small kernel
rather than the new taps.

### A numerical two-stage companion at source precision

The reduced scalar search reveals a common kernel direction near
$\beta=0.17605926610338306844$, at which the order-nine branch
residuals collapse. Solving one branch equation at 100 decimal
digits fixes this direction at the two clocks 0.01 and 0.03444.
Keeping that direction, the other branched conditions and the
linear lift then work to the precision of the published source,
even for two independent clock pairs. Reconstructing all 18-stage
Butcher weight vectors from the resulting new rows (rather than
substituting the target values) gives the following numerical
results across all 486 through-order-nine tree differences:

| New abscissae | Gain | Largest new tap | Maximum absolute residual |
|---|---:|---:|---:|
| 0.01, 0.03444 | 16.0840 | 46.8783 | 6.01e-77 |
| 0.01, 0.99 | 15.1210 | 163.8552 | 1.36e-77 |
| 0.000166643, 0.648172806 | 26.9458 | 1.6574 | 1.84e-77 |

In every case the difference is normalized to the degree-ten
pure-time primary quadrature error. The approximate rank of the
joint linear system is 29, out of 33 coefficients; a particular
solution is obtained by full-pivot elimination with the other
coordinates set to zero. The observed trade-off between sample
gain and largest new tap suggests testing the third pair in
finite-precision actual ODE solves, rather than selecting the
minimum-gain pair alone. These are **numerical near-order-nine
companions**, not a proof that an exact order-ten primary or an
exact order-nine companion exists. Residuals are consistent with
the source's 77-digit coefficient precision. Both reconstructed
rows and all output differences are preserved in
`two-clock-high-precision.json`; replay with
`python two-clock-high-precision.py` (mpmath, Node).

### Actual adaptive solves with the numerical companions

The three numerical 18-stage companions were executed on the
same original 16-stage primary tableau, with its output always
advanced using the primary weights. The controller uses the
zero-sum stage difference, evaluated relative to the first
sample, and exponent 1/10 (the leading possible difference
order). Step doubling uses exponent 1/11 and the previous
coarse-primary error calibration. Both reuse the first RHS on
retries and use the same tolerance scaling, safety factor 0.9,
and exact local flow evaluated at 90 decimal digits from the
actual preceding numerical state. No separately exposed forcing
is needed for these companions.

The main grid covers all eleven mechanisms/parameter choices
from the earlier study, four precisions 12, 16, 30, 55 decimal
digits and two tolerances per precision (352 runs). Every run
completed. The three companions respectively had 0, 0, and 2
accepted local-tolerance violations; doubling had none. Both
violations occurred for the third companion on $y'=y+t^{10}$
at tolerance $10^{-10}$, at 12 and 16 digits, with local error
approximately 1.02066 times the requested scale. Thus the
numerical embedded difference is not a universal guarantee.

| Mode | Full RHS evaluations | Violations | Median work at matched sampled endpoint errors relative to doubling |
|---|---:|---:|---:|
| Companion 0 | 56,205 | 0 | 0.489 |
| Companion 1 | 58,739 | 0 | 0.504 |
| Companion 2 | 53,419 | 2 | 0.477 |
| Step doubling | 97,073 | 0 | 1 |

The respective companions were cheaper in 83/85, 87/87, and
83/84 jointly feasible endpoint-target comparisons. Targets
are taken from the doubling observations and work is the minimum
measured on the discrete tolerance grid at each target, not the
continuous optimum. The third companion's smaller new taps do
not guarantee stronger error detection. An additional 112 low
precision runs (8 and 12 decimal digits, seven cases) completed
with no violations in any arm, costing 2,959 / 3,122 / 2,888 /
7,088 full RHS evaluations. This is a bounded finite test set;
there is no extrapolation to every ODE or all precisions.

Replays: `python two-clock-adaptive.py`, `python two-clock-adaptive.py --low`,
`python two-clock-adaptive-summary.py`. The separate 96-run pilot
was byte-for-byte identical to the corresponding main-grid
observations and is not separately stored or counted.

### Row-norm optimization is not sufficient for estimator efficiency

With abscissae and output difference fixed, the linear lift leaves
four numerical free coefficients. Minimize the maximum absolute
row sum of the two appended rows over this affine space, using
linear programming. The numerical LP chooses free parameters;
the resulting rows are reconstructed in 100-digit arithmetic and
all 486 tree differences are recomputed. Six clock pairs were
checked, including three additional pairs selected by a preliminary
row-size search. These are approximate LP minimizers, not certified
global minima over clocks or exact order conditions.

| Variant | Gain | Maximum new-row 1-norm | Maximum absolute tree residual |
|---|---:|---:|---:|
| Small 0 | 16.0840 | 94.7772 | 6.01e-77 |
| Small 1 | 15.1210 | 810.2255 | 1.36e-77 |
| Small 2 | 26.9458 | 8.1921 | 1.84e-77 |
| Small 3 | 18.0000 | 36.7252 | 5.04e-77 |
| Small 4 | 21.9965 | 5.9594 | 2.10e-77 |
| Small 5 | 27.5361 | 5.4172 | 1.82e-77 |

Variants 0–2 use the same clocks and difference weights as the
previous three companions. Their original maximum row 1-norms
were 126.2707, 810.5189, and 9.0775. This reduces stage sensitivity
without changing the independent-sample gain. However, free taps
also change the higher-order estimator weights. For example the
order-ten tall-tree elementary-weight difference for variant 0
changes from $2.72014\cdot10^{-7}$ to $-1.25383\cdot10^{-5}$.
For variant 2 it changes from $-1.59627\cdot10^{-7}$ to
$2.42127\cdot10^{-6}$. These changes are relevant even at high
precision, not merely roundoff changes.

An additional 528 actual adaptive runs apply the same 88 main-grid
configurations to all six variants. No accepted local error exceeded
tolerance, but two runs reached the 1200-attempt cap (small 0 and
small 3, decay32, 55 digits, tolerance $10^{-26}$). On those runs
the controller was conservative, not numerically unstable.

| Variant | Full RHS calls (including capped runs) | Cheaper matched targets | Median matched-work ratio vs doubling |
|---|---:|---:|---:|
| Small 0 | 69,152 | 82/85 | 0.528 |
| Small 1 | 60,805 | 83/84 | 0.504 |
| Small 2 | 62,717 | 85/85 | 0.489 |
| Small 3 | 69,116 | 84/85 | 0.532 |
| Small 4 | 55,530 | 81/84 | 0.488 |
| Small 5 | 62,647 | 85/85 | 0.489 |

Hence small 4 looks like a useful compromise in this grid, but
a smaller row norm alone does not imply better adaptive efficiency.
Joint objectives should include the signed leading estimator-defect
spectrum as well as roundoff amplification. Replays:
`python two-clock-high-precision.py --small-taps`,
`python two-clock-adaptive.py --small`,
`python two-clock-adaptive-summary.py`. Original companion replay
remains unchanged.

### Joint calibration and row conditioning

For fixed abscissae and difference, grade-ten branched tree
differences are affine functions of the new taps: at most one
child extension can have grade nine. The unary grade-ten
difference can additionally involve the last new row's tap on
stage 17 multiplied by a grade-nine weight of stage 17. Holding
this tap fixed makes the entire grade-ten spectrum affine.
This permits convex constraints on selected elementary weights
or on their norm, in addition to row-norm constraints.

As a first experiment, fix the tap from stage 18 on stage 17
at its particular-lift value, and constrain the grade-ten tall
tree difference to the primary grade-eleven tall-tree defect
$-6.18298196345\cdot10^{-8}$ (unit linear test parameter).
Minimize the maximum new-row 1-norm under this constraint.
The floating-point LP selects free parameters which are projected
back onto the two equality constraints at 100 decimal digits.
All six candidates have through-order-nine residuals below
$7\cdot10^{-77}$. Their gain is unchanged. In another 528 runs
on the same grid all completed, with total RHS evaluations
51,273 / 50,285 / 51,552 / 51,326 / 51,483 / 49,848 and
median matched-endpoint work ratios 0.477 / 0.477 / 0.477 /
0.477 / 0.477 / 0.473 versus doubling. But there were 7 / 2 /
0 / 8 / 7 / 1 accepted local-tolerance violations, all on the
fast linear decay case (worst ratio 3.675). Matching just the
leading linear coefficient is therefore inadequate. Variant 2
is promising in this test grid; a better objective must account
for the entire difference stability polynomial and the actual
primary local error along the negative real axis, not a single
Taylor coefficient. Replays: `python two-clock-high-precision.py
--calibrate-chain`, `python two-clock-adaptive.py --calibrate-chain`.

### Negative-axis estimator coverage

The complete scalar difference polynomial, rather than only its
tall-tree coefficient of degree ten, can be optimized at fixed last
coupling. For a stored tableau write \(D(z)=z d^T(I-zA)^{-1}1\)
and let \(R(z)\) denote the primary stability polynomial.
For an ideal exact pair define its negative-axis estimator coverage
as the largest \(r\) such that
\[
  |D(-u)| \ge |R(-u)-e^{-u}| \qquad (0\le u\le r).
\]
This is an estimator-specific quantity, not a stability measure of
the primary method. For the stored decimal approximations we certify
the interval only above \(10^{-6}\), using an explicit bound on lower
order residuals. The LP uses the degree-ten-normalized projected
polynomials and a sampled 5% excess plus \(10^{-9}\) margin.
The subsequent exact verification is independent of the LP: use
rational Bernstein subdivision for both signed inequalities with
a degree-40 Taylor enclosure of the exponential.

For fixture 4, both radii 1 and 2 yield maximum new-row 1-norm
6.07325 (maximum tap 2.16830); each exact inequality is positive on
the entire interval after the lower-order error allowance. Through
order nine the numerical homogeneous residual is below \(2.1\cdot10^{-77}\).
For radii 3 and 4.7 the sampled solutions instead have row norm
289,495 and fail the exact enclosure. In fact at the rational point
\(u=2.6723\), the normalized difference minus exact local error is
strictly negative, with an exact rational upper bound below
\(-1.35\cdot10^{-8}\). Sampling alone cannot certify coverage,
even on a grid with spacing 0.001. This is a failure of these
particular LP outputs, not an impossibility result.

Replay `python two-clock-envelope-check.py` from the stored sweep.
To regenerate a candidate, use e.g.
`RK_ENVELOPE_RADIUS=2 RK_ENVELOPE_FIXTURE=4 python two-clock-high-precision.py --envelope`.

### Coverage as a diagnostic rather than another fitted score

The execution code centers the difference weights at the first
stage. Recompute that coefficient exactly, then bracket the first
failure of dominance on the negative real axis using the same
Taylor/Bernstein proof as above. An exact rational test point
beyond each certified lower endpoint supplies the upper endpoint.
The scan is only used to propose a bracket, not to certify it.
Every interval length is 0.0001, and the lower endpoint of the
certified ray is \(10^{-6}\) in each case.

| Fixture | Original | Small taps | Chain calibrated |
|---|---:|---:|---:|
| 0 | 2.5227 | 2.6705 | 0.6125 |
| 1 | 2.6395 | 2.6537 | 0.0956 |
| 2 | 2.3012 | 2.6606 | 0.0523 |
| 3 | | 2.6709 | 0.5852 |
| 4 | | 1.9637 | 0.5810 |
| 5 | | 2.6605 | 0.1552 |

Entries are the exact certified lower radii; add 0.0001 for an
exact upper witness. The change in coverage is substantial:
all six small-tap estimators dominate throughout almost two or
more units of the negative ray, whereas all six chain-calibrated
estimators lose dominance below 0.613. This explains why
matching a single leading Taylor coefficient is not a credible
guarantee on fast decay. All 25 calibrated false accepts in the
earlier test were on decay32, whereas none of the small-tap
runs had a false accept. This is not a universal prediction:
calibrated fixture 2 has the shortest ray but no false accepts,
because actual accepted steps need not explore the failing
portion of the ray; and the original fixture 2 failures were
on nonautonomous forcing. Coverage is an exact property of the
given linear test and difference polynomial, not a general
error-estimator quality score. Replay with python two-clock-coverage.py.

### Independent published pairs

The same exact negative-axis test applies to embedded pairs with
arbitrary primary and companion orders. Reuse the eight rational
published pairs from the separate embedded-adaptive study,
normalize by the smaller of the two first nonzero linear defect
grades, and remove any exact factors of the ray parameter from the
two signed inequalities before Bernstein subdivision. No
near-origin exclusion is needed for these exact coefficients.

| Pair | Primary negative-real reach | Dominance reach |
|---|---:|---:|
| Cash–Karp 5(4) | 3.7343 | 2.6572 |
| DVERK 6(5) | 4.0647 | infinity |
| Dormand–Prince 5(4) | 3.3065 | 3.0865 |
| Dormand–Prince 6(5) | 3.9541 | 2.0765 |
| Fehlberg 5(4) | 3.6777 | infinity |
| Fehlberg 8(7) | 5.0075 | 3.7857 |
| Verner 6(5) | 3.9541 | 1.8322 |
| Verner 8(7) | 5.0767 | 7.0844 |

Finite lower endpoints shown are each certified to within
0.0001, with exact upper witnesses. For DVERK and Fehlberg 5(4),
the full interval through 10 is certified with Bernstein
coefficients and the exponential remainder as above.
Beyond 10 both polynomials
\[
  sD(-u)\pm R(-u)-1
\]
(with \(s\) selected as the sign of the first nonzero coefficient of
the negative-axis difference) have nonnegative coefficients
in powers of \(u-10\), with positive constants. Hence the signed
difference strictly exceeds \(|R(-u)|+1\), and consequently the
true linear local error for all \(u\ge10\). The exact rational
shifted coefficients are recorded. This tail argument proves
unbounded dominance reach for both pairs, not unbounded
absolute stability. Verner 8(7) also covers its entire contiguous
negative-real stability region. The other five pairs have
a strict failure before the primary leaves its stable ray.
Dominance is neither necessary for successful adaptive control
nor sufficient for efficient error control, since it ignores
overestimation and other ODEs. Replay with
python published-pair-coverage.py.

### Does greater dominance coverage imply better adaptive efficiency?

Not on the archived smooth-ODE sample. For each of the seven
same-order method pairs in the published-pair panel, compare
their centered-estimator runs at the same ODE and precision.
Use each observed endpoint error level attained by either
method as a target, and compare the minimum observed RHS work
meeting that target when both can meet it. This yields 2,208
comparisons from the existing 3,072 trajectories, not new
independent ODEs or independent method pairs. Define coverage
fraction as the dominance reach divided by the negative-real
stability reach, clipped at one.

Greater coverage predicted less RHS work in only 410 out of
1,847 nontied comparisons (22.2%); the held-out ODEs give
210 out of 946 (22.2%). Median work ratio for the higher
coverage pair member is about 1.26. This is evidence that
coverage is a safety diagnostic, not an efficiency score:
an overly conservative estimator can have an excellent
coverage fraction. The comparisons do not show that smaller
coverage is universally preferable.

As a no-fit control, compare the five intrinsic
fixed-work proxies \(s_{\rm eff}\|\varepsilon\|^{1/p}\) for the
primary method, using the archived conventional and unscaled
principal defects. Their concordances among nontied matched
comparisons are:

| Proxy | All | Held-out ODEs |
|---|---:|---:|
| Conventional L1 | 68.9% | 68.6% |
| Conventional L2 | 68.9% | 68.6% |
| Conventional L-infinity | 70.0% | 69.9% |
| Unscaled L2 | 67.2% | 67.2% |
| Unscaled L-infinity | 79.9% | 80.1% |

The order-specific and precision-specific coverage breakdowns,
and equally weighted pair and ODE concordances, are recorded
in the output. These small method-family results should not
be interpreted as independent votes or as a proof that a
normalization is canonical. Replay with
python published-coverage-empirical.py.

### Dissipative linear systems

The negative-axis result admits a stronger, fully analytic
extension for DVERK 6(5): its embedded difference bounds its
primary local error for every constant Euclidean-dissipative
linear system, including nonnormal matrices. The sufficient
polynomial family, proof and two exact damped-rotation
counterexamples for Fehlberg 5(4) and Verner 8(7) are in
[DISSIPATIVE-COVERAGE.md](DISSIPATIVE-COVERAGE.md).
