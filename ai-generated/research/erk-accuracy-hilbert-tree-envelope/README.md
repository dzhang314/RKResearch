# A computable Hilbert-space lower bound for principal truncation error

Let the principal coefficients at grade \(n=p+1\) be
\(e_t=(\mathbf b^T\!\boldsymbol\Phi_t(A)-1/t!)/\sigma(t)\).
Consider the [Euclidean minimax error norm](../erk-accuracy-euclidean-minimax/README.md)
\(\mathcal E_n\), i.e. the supremum of the principal error norm
over finite-dimensional Euclidean spaces and vector fields with
all pointwise derivative operator norms up to degree \(n-1\) at most one.

Write \(d_v\) for the number of children of vertex \(v\), and
\(d(t)\) for the number of children of the root. Define
\[
 \theta_t\coloneqq\frac{\sigma(t)}{\prod_{v\in t} d_v!},
 \qquad
 H_n(\mathbf e)\coloneqq
 \sum_{k=1}^{n-1}
 \left(\sum_{|t|=n,\ d(t)=k}\theta_t e_t^2\right)^{1/2}.
\]
Then for \(n\ge2\),
\[
                         H_n(\mathbf e)\le\mathcal E_n(\mathbf e)
                         \le\sum_{|t|=n}|e_t|.
\]
The new lower bound is a norm on the coefficient vector with a
simple, intrinsic tree-combinatorial weighting. It need not equal
the full signed minimax norm. It does not assume a probability
distribution, and it is not an upper bound for actual errors.

## Proof

Construct a Euclidean space with an orthonormal basis
\(\mathbf a_t\) indexed by all trees of grade below \(n\), and
one additional unit vector \(\mathbf z\). Set
\(f(0)=\mathbf a_\bullet\). Equip the symmetric tensor powers
with the inner product inherited from the ordinary Hilbert tensor
power. If a tuple of basis vectors has multiplicities \(m_i\),
its symmetrization (the average over permutations) has squared
norm \(\prod_i m_i!/k!\), where \(k\) is the tuple length.
The normalized symmetrizations for distinct unordered tuples
are mutually orthogonal.

For each \(k\), define a linear map from the symmetric kth tensor
power to the original Euclidean space. On a normalized
symmetrization of tree basis vectors whose parent tree \(t\)
has grade below \(n\), send it to \(\mathbf a_t\).
On the orthogonal span of tuples whose parent has grade exactly
\(n\), use the linear functional with coefficient on parent \(t\)
proportional to \(e_t\sqrt{\theta_t}\), normalized to have
Euclidean norm one, and multiply its output by \(\mathbf z\).
If that coefficient vector is zero, use the zero functional.
Send every other basis vector to zero.

These two nonzero blocks have orthogonal input spaces and
orthogonal output spaces. Each is a contraction, hence the entire
linear map is a contraction. Composing it with symmetric tensor
multiplication gives a symmetric multilinear contraction:
orthogonal symmetrization does not increase the norm of an
elementary product. Choose it as \(D^kf(0)\); all these jets are
simultaneously realized by a polynomial vector field.

Induction on grade now gives
\(F_t(0)=\sqrt{\theta_t}\mathbf a_t\) for every tree below
grade \(n\). Indeed the parent multiplies the child factors by
\(\sqrt{\prod_i m_i!/k!}\), and the tree symmetry factor satisfies
exactly this recursion relative to the product of arity factorials.
For grade \(n\), the combined contribution of the trees having
root arity \(k\) is therefore
\[
             \left(\sum_{d(t)=k}\theta_t e_t^2\right)^{1/2}
             \mathbf z.
\]
All root arities have independent derivative tensors and their
outputs have the same direction. This realizes the lower bound
exactly on the constructed jet. The upper bound follows by
the triangle inequality and contraction of every elementary
differential. This is a written proof.

## Independent constructor comparison at order ten

On the existing three independent constructor panel (Zhang,
Stepanov and Hairer), compute the grade-eleven coefficients
at 90 decimal digits, independently reproducing previous
conventional L2 scores. No fitting is used. Reuse the prior
high-precision, equal-model-weight pairwise endpoint log-ratio
comparison. As before omit the linear cascade for which higher
chain grades dominate the nearly zero principal term.

| Score | Equal steps | 4080 RHS calls | 8160 RHS calls |
|---|---:|---:|---:|
| Hilbert lower bound | .3853 | .6549 | .5948 |
| Conventional L2 | .3054 | .6104 | .5704 |
| Conventional L1 | -.0272 | .3577 | .3551 |
| Relative L2 | .1761 | .5290 | .5109 |

These are no-fit SSE skills against the zero log-ratio predictor,
not explained PCA variance. The Hilbert lower bound modestly
improves the magnitude predictions over conventional L2 and
has the same pairwise sign concordance (.8103/.8667/.8111).
There are only three independent method constructors, so this
does not establish a universal ranking. It motivates reuse
on broader independent families before selecting the score.
No new ODE trajectories or Lean claims are included. Reproduce
using check.py and the existing sibling constructor packet.

## Broader order-five validation

The same norm, without changing any weighting or adding fitted
parameters, was tested on the existing broad panel of 74 ODE
formulations and ten published order-five methods. Exact rational
elementary-weight coefficients reproduce the six established
normalizations/norms; the implementation asserts agreement with
their previous weighted comparative skills to 10^-10.

| Score | No-fit log-ratio skill | Rank concordance |
|---|---:|---:|
| Hilbert lower bound | .78471 | .88542 |
| Conventional L1 | .71791 | .88542 |
| Conventional L2 | .77716 | .88542 |
| Conventional max | .78832 | .89810 |
| Relative L1 | .76601 | .88542 |
| Relative L2 | .80905 | .89810 |
| Relative max | .80634 | .90911 |

The Hilbert witness gives a small magnitude improvement over
conventional L2 but does not outperform the best conventional
max or factorial-relative scores on this panel. Leave-one-constructor-
family sensitivity for the Hilbert skill ranges .62403–.83071,
versus .67172–.84254 for relative L2. Thus the promising
order-ten result does not establish dominance across orders.
Its intrinsic rigorous meaning is unchanged. This is a reanalysis,
not 74 new ODEs or new trajectories. The full per-source results
and exact-support checks are in broad-p5-result.json. Run broad-p5.py
with the sibling research directory (or an alternate root containing
the original Earth, spatial, atlas, and published-tableau inputs).
Both panels share tree_norm.py.

## Independent order-six through order-nine families

A further frozen comparison reuses the exact external tableau
study and its geometric/continuum holdout, with no change in
score definition. It covers 29 output tableaux (19 newly
transcribed outputs and 10 prior comparators) and five structurally
different model mechanisms; repeated states and steps are not
independent model counts. Rational coefficients are evaluated
exactly, and the quadratic radicals at orders 6–9 using 90-digit
decimal arithmetic. Independent elementary-weight recursion
reproduces all six archived scalar norms within relative 10^-10.
All archived no-fit skill and concordance baselines for both
panels are reproduced to absolute 10^-10. The scoring uses the
archived conventional/relative values to preserve floating-point
tie handling, after verifying them independently.

Different-pedigree pairs containing at least one new output:

| Order | Matched pairs | Hilbert | Conventional L2 | Relative L2 | Relative max |
|---:|---:|---:|---:|---:|---:|
| 6 | 5940 | .6723 / .8642 | .6548 / .7979 | .7049 / .8385 | .7544 / .8502 |
| 7 | 1080 | .6395 / .7772 | .6132 / .8142 | .6426 / .7772 | .6404 / .8142 |
| 8 | 2250 | .7191 / .8150 | .6422 / .8150 | .8159 / .9046 | .8354 / .8743 |
| 9 | 90 | -1.6555 / .4111 | -2.3448 / .4111 | -2.1812 / .4111 | -3.2860 / .4111 |

Cells report log-ratio skill / rank concordance, weighted
equally by model, pedigree pair, formula pair and nested
state/step. The Hilbert norm consistently improves magnitude
skill over conventional L2, but relative norms generally
remain preferable for orders 6–8. At order 9 every unsigned
norm fails even the equal-error predictor, and the two
method constructors are insufficient for a general ranking.
The earlier signed two-grade contraction reaches .9961 skill
on this order-nine pair. This remains evidence for the
importance of contextual signed error, not a universal
intrinsic scalar improvement. The new-only panel in the JSON
gives the same broad conclusion, with Hilbert outperforming
both relative L2 and relative max at order 7 only in that
smaller panel.

Reproduce using external-high-orders.py with the two existing
sibling research packets (or paths to their extracted data).
No new trajectories, new ODEs, or exact-real norm certificates
for irrational methods are claimed.

## Exact signed minimax on the linear-word subspace

The [caterpillar theorem](caterpillar-exact.md) identifies a
subspace on which the stump-Gram program is exact at every
grade. Its value on the caterpillar projection of an arbitrary
coefficient vector also bounds the full minimax from below.
The proof realizes any feasible Gram family by grade-shifting
contractions, extends their slices to symmetric derivative
tensors, and uses the grade filtration to prevent nonlinear
trees from contaminating the witness.

The same theorem also admits exact reduction to the suffixes of
the nonzero coefficient support. A polynomial-time signed
equivalence test decides L1 saturation without solving any SDP.
For full support at grade \(n\), writing \(N=n-1\), exactly
\(2^{N(N+1)/2-N+1}\) of the \(2^{2^{N-1}}\) sign patterns
saturate L1. The proof identifies the successful signs with
path products of signs on the complete acyclic graph of grades.
Exhaustive sign enumeration at grades 2–6 independently
reproduces this count; at grade six it is 2048 of 65536.

The [all-tree classification](all-tree-saturation.md) gives
an exact nonlinear full-support analogue: at every grade
\(n\ge5\) precisely \(2^{2n-3}\) full-support sign patterns
attain the conventional L1 bound, regardless of magnitudes.
Two explicit planar families realize them all. The direct
test agrees with every older grade-five sign classification;
exact family enumeration through grade nine reproduces the
formula. This result is distinct from the caterpillar theorem:
for sparse nonlinear profiles the families are sufficient
witnesses only.

## Pointwise derivative budgets versus neighborhood budgets

A sharp pointwise principal-error constant need not remain sharp when
the same derivative bounds hold throughout a neighborhood. In fact,
any grade-\(n\) principal profile, \(n\ge3\), containing nonzero
coefficients at both the tall tree and the unary prolongation of
the three-vertex bush, has a uniform gap below conventional L1
on a ball with the three derivative bounds described below.

Keep the pointwise unit derivative bounds in the definition of
\(\mathcal E_n\), and additionally require
\(\|Df(x)\|,\|D^2f(x)\|,\|D^3f(x)\|\le1\) for \(\|x\|\le R\).
With \(m\) the smaller absolute coefficient of these two trees,
every qualifying vector field has principal-error norm at most
\[
 \|\mathbf e\|_1-
 m\frac{h(1-3h)}{2+2h},\qquad h=\min(R,3/20).
\]
The radius \(R>0\) is in the same dimensionless state coordinates
as the derivative bounds. This is not a change to the intrinsic
pointwise norm nor a bound on finite-step error.

**Proof.** Write \(\mathbf v=f(0)\), \(J=Df(0)\),
\(B=D^2f(0)\), \(\mathbf w=J\mathbf v\), and
\(\mathbf u=J\mathbf w\). The two elementary differentials are
\(J^{n-3}\mathbf u\) and \(J^{n-3}B(\mathbf v,\mathbf v)\).
For any vector \(\mathbf x\) and unit-bounded \(\mathbf z\), put
\(\Delta(\mathbf x)=\|\mathbf x\|^2-\|J\mathbf x\|^2\ge0\).
The function \(g(t)=\|Df(t\mathbf z)\mathbf x\|^2\) satisfies
\(g(t)\le\|\mathbf x\|^2\) and \(|g''(t)|\le4\|\mathbf x\|^2\).
Taylor's formula at \(h\) and \(-h\) therefore gives
\[
 |\langle J\mathbf x,B(\mathbf z,\mathbf x)\rangle|
 \le\frac{\Delta(\mathbf x)}{2h}+h\|\mathbf x\|^2 .
 \tag{1}
\]
Continuity permits taking \(h=R\) by a limit on an open ball.

Extract coefficient mass \(m\) at each tree. Let the norm of
the sum of just the two signed elementary differentials be
\(2-\delta\). It suffices to establish the claimed gap for
this equal-mass pair; the remaining coefficients use the
triangle inequality. If \(\delta\ge1\) the bound is immediate.
Otherwise the projection onto the direction of their sum
gives \(\|\mathbf u\|\ge1-\delta\). Also
\(\|\mathbf u\pm B(\mathbf v,\mathbf v)\|\ge2-\delta\)
for an appropriate sign, by contractivity of \(J^{n-3}\).
Expanding the square yields
\[
 |\langle\mathbf u,B(\mathbf v,\mathbf v)\rangle|
 \ge1-2\delta.
 \tag{2}
\]
The two successive chain deficits telescope:
\[
 \Delta(\mathbf v)+\Delta(\mathbf w)
 =\|\mathbf v\|^2-\|\mathbf u\|^2\le2\delta .
\]
Apply (1) with \(\mathbf z=\mathbf v\) and
\(\mathbf x=\mathbf v\pm\mathbf w\), and polarize the two
quadratic forms. The parallelogram identity gives
\[
 |\langle J\mathbf w,B(\mathbf v,\mathbf v)\rangle
   +\langle J\mathbf v,B(\mathbf v,\mathbf w)\rangle|
 \le\delta/h+2h .
\]
Apply (1) once more with \(\mathbf z=\mathbf w\),
\(\mathbf x=\mathbf v\); the second inner product is bounded
in absolute value by \(\delta/h+h\). Thus the left side of (2)
is at most \(2\delta/h+3h\). Rearrangement gives the asserted
\(\delta\ge h(1-3h)/(2+2h)\). The proof is independent of
dimension and of the signs of the two coefficients.

**Classical RK4.** The [exact pointwise result](../erk-accuracy-stump-gram-relaxation/grade5-saturation.md#consequences-for-classical-methods)
is \(101/2880\); the two relevant coefficients are
\(-1/120\) and \(1/480\). The neighborhood bound at \(R\ge3/20\)
is consequently
\[
    \frac{101}{2880}-\frac{11}{147200}
       <\frac{101}{2880}.
\]
This is a strict separation of problem classes, not a revised
ranking of tableaux. A finite-step certificate would also need
a remainder estimate and a guarantee that the requisite
trajectory and stage points stay in the bounded neighborhood.

### The radius dependence is sharp to first order

For every fixed-grade profile the neighborhood principal minimax
converges to its pointwise counterpart with loss at most
\((n-1)R\|\mathbf e\|_1\), for \(0\le R\le1\).
If the pointwise minimax equals L1 and the two coefficients
above are nonzero, its loss is therefore \(\Theta(R)\) as
\(R\downarrow0\).

Indeed, let \(T_0,\ldots,T_{n-1}\) be a maximizing pointwise jet,
which exists by the [finite-dimensional attainment theorem](../erk-accuracy-euclidean-minimax/README.md).
Define the polynomial field
\[
 f_R(x)\coloneqq T_0+
  \sum_{k=1}^{n-1}\frac{\lambda_k(R)}{k!}T_k(x,\ldots,x),
 \quad
 \lambda_k(R)\coloneqq\sum_{j=0}^{n-1-k}\frac{(-R)^j}{j!}.
\]
Every multiplier is between \(1-R\) and \(1\), by the alternating
series estimate. On \(\|x\|\le R\), for \(1\le k<n\),
\[
 \|D^kf_R(x)\|
 \le\sum_{j=0}^{n-1-k}\frac{R^j}{j!}\lambda_{k+j}(R)=1.
\]
The last equality follows by collecting powers of \(R\) and
using the binomial theorem. Higher derivatives vanish.
The field value at the center is unchanged. Each elementary
differential is multiplied by the product of the corresponding
\(\lambda_k\) over its internal vertices. This product lies
between \(1-(n-1)R\) and \(1\), giving the claimed error bound
by the triangle inequality applied to the change from the
maximizing jet. This construction satisfies all derivative
budgets on the ball, not only the first three.

For classical RK4 the maximizing jet already aligns all signed
contributions. Writing
\(a=1-R+R^2/2-R^3/6\), \(b=1-R+R^2/2\), \(c=1-R\),
the value of this polynomial witness is exactly
\[
 \frac{a^4}{120}+\frac{a^2b}{48}+
 \frac{ac}{288}+\frac{b^2}{480}+\frac1{2880}.
\]
It equals \(101/2880\) at \(R=0\) and has derivative
\(-77/720\) there. Together with the upper bound above,
this places the liminf and limsup of the loss divided by
\(R\) between \(1/960\) and \(77/720\). The constants
are not claimed sharp; the order in radius is sharp.

## Matched-work endpoint order-twelve comparison

The [existing order-twelve study](../erk12-current-upper20-accuracy-stability/README.md)
already compares the exact 20-stage construction with external formulas
at equal local step size. Here we instead hold total RHS calls fixed
and reuse five analytic-reference problems from the frozen
[high-order trajectory panel](../erk-accuracy-measures-high-order-trajectory/problems.py).
The constructors are the published Feagin RK12(10) high output
(25 stages), the Ono high output (25 stages), and the certified internal
20-stage method. Feagin and Ono have the same aggregate output quadrature
up to source precision; they are distinct stage constructions, not
independent quadrature pedigrees. Ono's embedded pair costs 29 stages
when the low output is required; this test uses only its 25-stage high output.

| Principal measure | Feagin | Ono | Internal 20 |
|---|---:|---:|---:|
| Conventional L2 | 1.36711e-7 | 3.15257e-8 | 1.78873e-3 |
| Hilbert lower bound | 9.15662e-8 | 1.89684e-8 | 1.32730e-3 |
| Relative L2 | 11.83969 | 17.51152 | 8359.22068 |
| Relative maximum | 6.59356 | 15.49612 | 5803.68938 |
| Signed tall defect | +1.05886e-9 | -2.48853e-9 | +6.07709e-9 |

All 7,813 lower conditions and 12,486 principal coefficients were
recomputed using fixed-point arithmetic at 75 and 90 decimal places.
The maximum lower-grade raw residuals at 90 places are respectively
1.88e-59, 5.00e-83 and 7.25e-85. These are numerical audits,
not proofs of order for the published decimal coefficients.
The internal formula uses midpoints of the existing certified
coefficient intervals, not a new claimed exact construction.

At matched work of 1,600, 3,200 and 6,400 RHS calls, the internal formula
wins the high-precision compartment cascade and stiff
Prothero–Robinson controls at **all three** work levels, despite its
much larger overall principal norm. It loses the other nine comparisons.
This refines the earlier same-step result rather than contradicting it:
taking 25% more steps for the same cost can matter at order twelve.
The endpoint winner among the external pair changes at the finest
work level on Kaps and forced Riccati. In the simple direct binary64
implementation the internal formula loses all 15 comparisons to the
better external output, by factors from 10.2 to 6,030 (median 131).
These figures describe the chosen operation ordering, not a certified
rounding analysis.

High-precision endpoint RMS errors for the three formulas at 1,600 RHS calls:

| Frozen mechanism, horizon | Feagin | Ono | Internal 20 |
|---|---:|---:|---:|
| Kaps k=4, 1 | 8.47e-23 | 1.16e-23 | 5.28e-23 |
| Compartment cascade N=12, 1 | 1.93e-25 | 5.19e-26 | 1.59e-26 |
| DETEST A3 phase=0, 2 | 2.44e-26 | 1.91e-27 | 1.50e-26 |
| Forced Riccati, 1 | 8.07e-27 | 2.42e-27 | 3.69e-23 |
| Prothero–Robinson k=32, 1 | 5.14e-15 | 2.34e-15 | 5.66e-17 |

For the Feagin–Ono pair, no-fit pairwise log-ratio skill over the
15 records is .417 conventional L1, .341 conventional L2,
.299 Hilbert, and -.378 relative L2. Conventional and Hilbert
norms rank 12/15 pairs correctly. Adding the internal construction,
even after the work adjustment by step size to the twelfth power,
all tested scalar norms have negative skill; the best conventional
and Hilbert rank is 26/45. This small control does not select a
universal score. It shows why signed, mechanism-sensitive and
higher-grade analyses remain important, as does roundoff.

Reproduce using Node, with these two published inputs:
[Feagin coefficient file](https://raw.githubusercontent.com/ketch/nodepy/master/nodepy/method_coefficients/rk1210.txt)
(SHA256 ed7bb17be7a4db77969300786c8d56484f60dd0d3111c74e25ab7d7ec86d53cf)
and [rklib source](https://raw.githubusercontent.com/jacobwilliams/rklib/master/src/rklib_variable_steps.f90)
(SHA256 7c000c0fc7987175a93b91ddabdc090cb342b7c3d9fdc0c06d4196dcc8b935a7).
The third argument is the existing
[tableau-enclosures.json](../erk12-current-upper20-accuracy-stability/tableau-enclosures.json)
(SHA256 dac5a94ae16c9c8e6fc9ef8d46d6cccc0cb649c9d332797d2ab1bcd2c7655ac6).
Run:

    node order12-matched-work.cjs rk1210.txt rklib_variable_steps.f90 ../erk12-current-upper20-accuracy-stability/tableau-enclosures.json

The 90-place results are archived in order12-matched-work.json.
Repeat with DIGITS=75; all 45 high-precision endpoint errors agree
within 3e-16 relative (the final conversion to binary64).
Binary64 endpoint-error summaries also agree to displayed digits.
There are no new ODE catalogue entries, inferred stage bounds,
or Lean claims here.

### Effect of changing the floating-point evaluation

The preceding binary64 disadvantage is **specific to the direct
evaluation**, not an intrinsic limitation of the 20-stage tableau.
In exact arithmetic one can use the equivalent stage and output sums
\[
 \begin{aligned}
 Y_i&=y+h\left(c_i k_1+\sum_{j<i}a_{ij}(k_j-k_1)\right),\\
 y_{\rm new}&=y+h\left(k_1+\sum_jb_j(k_j-k_1)\right),
 \end{aligned}
\]
where \(k_1=f(t,y)\) is the already computed first slope.
For \(i=1\) the stage increment is zero. This identity uses
\(c_i=\sum_{j<i}a_{ij}\) and \(\sum_j b_j=1\).
Store each intended \(c_i\) directly instead of summing the rounded
signed taps. The RHS call count does not change.

There are two distinct changes. First, in exact arithmetic the
represented binary64 coefficients in this form have first-column
taps \(\widehat c_i-\sum_{j=2}^{i-1}\widehat a_{ij}\) and first
output weight \(1-\sum_{j=2}^s\widehat b_j\), so the row and output
sums are preserved by construction (the first stage is unchanged).
Second, for a smooth ODE the slope differences are \(O(h)\)
as \(h\to0\), reducing common-mode cancellation in large
signed dot products. Neither change guarantees small finite-step
error in every problem.

On exactly the same fifteen model/work cases, all three methods
were evaluated with each of the following implementations. The
ratios compare the 20-stage method to the better of the two
published methods **using the same implementation**.

| Evaluation | Wins / ties / losses | Median error ratio |
|---|---:|---:|
| Direct | 0 / 0 / 15 | 131.15 |
| Intended clocks, otherwise direct | 2 / 0 / 13 | 51.20 |
| Centered | 10 / 1 / 4 | .644 |
| Centered, Neumaier dot sums | 7 / 2 / 6 | 1.000 |
| Centered, Neumaier dots and compensated state update | 1 / 6 / 8 | 1.170 |

Centering alone improved the internal method's own binary64
endpoint errors in all fifteen cases, by a median factor of
473.90. With compensated dots and state updates the median
improvement is 2058.73, but the published methods improve too.
If either published method is allowed to select its best
implementation separately for each problem and work level,
centering alone wins in only one case. That comparison is
an oracle control, not a practical selection rule.
All errors are near the precision floor; the rankings and
last digits may depend on the runtime and accumulation order.

A separate storage-only replay converts the actual binary64 values
to 90-place fixed point and performs the complete integration there.
The difference from the original high-precision trajectory falls
in 14/15 of the internal-method cases with centering, by a median
factor of 15.38. The remaining case (coarsest Prothero–Robinson)
worsens. Thus preserving row sums helps storage error as well as
changing floating-point arithmetic. The centered implementation
may cost additional instructions or memory traffic; this comparison
holds RHS count, not elapsed time, fixed.

Reproduce with the same three input files and
\(\texttt{order12-centered.cjs}\). It shares the earlier runner's
parsers and frozen mechanisms by a module import.
The direct implementation and the high-precision baselines match
the earlier archived outputs exactly, and the refactored runner
reproduces its original JSON byte for byte. The additional observations
are in order12-centered.json. No adaptive solver, intrinsic
score change, or general numerical winner is established.
