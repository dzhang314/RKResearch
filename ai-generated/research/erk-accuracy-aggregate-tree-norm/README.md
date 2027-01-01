# Exact Euclidean principal errors without full rooted-tree enumeration

The unscaled and conventional principal error norms can be computed
exactly using substantially fewer trees than their definitions suggest.
The following is a multiset generating-function reduction, not an
approximation by sampling. It applies to any tableau, explicit or
implicit, and computes all grades through a prescribed order \(N\).
It does not compute the maximum or absolute-sum norm, or recover the
signed error profile.

## Statement and reduction

For a rooted tree \(t\), let \(n=|t|\), \(t!\) be its factorial and
\(\sigma(t)\) its symmetry. Write \(s\) for the number of stages.
Use one of the two following augmented vectors, according to the
normalization of interest:
\[
\mathbf v_t\coloneqq
\begin{cases}
(t!\,\boldsymbol\Phi_t(A),1)^{\mathsf T}
 &\text{unscaled},\\
(\boldsymbol\Phi_t(A)/\sigma(t),1/(t!\sigma(t)))^{\mathsf T}
 &\text{conventional}.
\end{cases}
\tag{1}
\]
Here the displayed pairs mean concatenation of the stage vector
and the scalar exact-flow coefficient. In both cases put
\(B=\operatorname{diag}(A,1)\), and
\(\mathbf w=(\mathbf b,-1)^{\mathsf T}\).
The desired squared grade-\(n\) norm is exactly
\[
\mathbf w^{\mathsf T}G_n\mathbf w,\qquad
G_n\coloneqq\sum_{|t|=n}\mathbf v_t\mathbf v_t^{\mathsf T}.
\tag{2}
\]
No cancellation-prone subtraction of large floating-point
aggregates is required when the coefficients are exact.

The main observation is that a tree consists of a root and a
multiset of branches. If a branch \(u\) appears \(r_u\) times,
the stage-vector recursion, tree factorial and symmetry give
\[
\mathbf v_t=D_n\prod_u^{\odot}(B\mathbf v_u)^{\odot r_u}
\times
\begin{cases}1&\text{unscaled},\\
\prod_u(r_u!)^{-1}&\text{conventional}.
\end{cases}
\tag{3}
\]
Here \(D_n=\operatorname{diag}(nI_s,1)\) in the unscaled
case and \(D_n=\operatorname{diag}(I_s,1/n)\) in the conventional
case. The superscript denotes entrywise multiplication/powers.
The empty multiset gives the all-ones vector.

Fix a pair of coordinates \(i,j\) and let
\(q_u=(B\mathbf v_u)_i(B\mathbf v_u)_j\).
Define the formal power series
\[
F(z)\coloneqq\prod_u H(q_u z^{|u|}),\qquad
H(x)\coloneqq\begin{cases}
(1-x)^{-1}&\text{unscaled},\\
\sum_{r\ge0}x^r/(r!)^2&\text{conventional}.
\end{cases}
\tag{4}
\]
Each coefficient is a finite sum over forests with the multiplicity
weight in (3) squared. If \(F_m=[z^m]F(z)\), then
\((G_n)_{ij}=(D_n)_{ii}(D_n)_{jj}F_{n-1}\). In particular,
all entries of \(G_1\) equal 1.

Compute the scalar coefficients
\(\lambda_k=[x^k]xH'(x)/H(x)\), so \(\lambda_1=1\).
The logarithmic derivative of (4) gives
\[
 mF_m=\sum_{\ell=1}^m F_{m-\ell}L_\ell,\qquad
 L_\ell=\sum_{d\mid\ell}d\lambda_{\ell/d}
                 \sum_{|u|=d}q_u^{\ell/d}.
\tag{5}
\]
In particular the entire contribution of the divisor \(d=\ell\)
is \(\ell(BG_\ell B^{\mathsf T})_{ij}\).
All remaining divisors satisfy \(d\le\ell/2\).
To compute \(G_N\) we need only \(L_1,\ldots,L_{N-1}\);
hence explicit branch enumeration is needed only through
\(\lfloor(N-1)/2\rfloor\).

Precompute those repeated-branch contributions to \(L_\ell\)
by streaming the small trees. Then process \(n=1,\ldots,N\)
in sequence: obtain \(G_n\) from the already calculated forest
coefficient, add \(nBG_nB^{\mathsf T}\) to the precomputed
contribution for \(L_n\), and advance (5). These operations apply
to the matrices entrywise except for the ordinary product
\(BG_nB^{\mathsf T}\). No circular dependence occurs. Equations
(1)–(5) prove the exact identity over any characteristic-zero
field; over the reals the nonnegative square root gives
the norm. Rational tableaus use exact rational arithmetic in
the replay.

This use of the multiset logarithmic derivative is standard
combinatorial generating-function machinery (compare the Pólya
tree generating function in [Bartholdi and
Diaconis](https://www.cambridge.org/core/journals/forum-of-mathematics-sigma/article/an-algorithm-for-uniform-generation-of-unlabeled-polya-trees/9D942C456A07CC42344DBDF0E78A57B8)).
The stage-pair weighting and residual Gram contraction are the
RK-specific reduction; no claim of priority for either is made.

## Computational cost

There are only \(O(Ns^2)\) stored aggregate scalar entries.
Tree enumeration uses the tall-first Beyer–Hedetniemi level
sequence and a recursive evaluation of the current tree's
feature vector. No list of all branches is retained in the
aggregate routine. The replay's separate direct validation
does deliberately retain the small audit-grade trees.
With dense matrix multiplication, the aggregate stage costs
\(O(Ns^3+N^2s^2)\) field operations, in addition to the
small-tree feature evaluations and power accumulations.
For a tree of size \(d\) those cost
\(O(ds^2+(N/d)s^2)\) field operations.
Exact scalar bit sizes and arithmetic costs depend on the
tableau; these are not bit-complexity bounds.

At order 21 (the principal grade of an order-20 method), there
are 35,221,832 trees. This method visits only the 1,205 trees
of grades 1–10 in the repeated-branch pass. In contrast to
explicitly enumerating grade 21, it stores a polynomial number
of aggregate entries, and the exponential part of its work
has essentially half the grade in its exponent. This does
not recover each individual residual, compute an infinity norm,
or solve the optimization problem over a tableau variety.

## Exact replay

Run `python aggregate.py` with NumPy and Python's Fraction.
The archived rational published tableaux come from the
already verified [external catalogue](../erk-accuracy-external-exact-high-orders/external-tables.json);
no coefficient data is duplicated. The small audit grades
use a separate multiset-recursive enumeration rather than
the BH generator. Tests verify the BH tree sets through
order 12, exact equality to direct evaluation of both squared
norms through grade 10, all required zero norms through
each published tableau's order, and a strictly positive
principal norm. The grade-21 examples are high-grade
evaluation controls, not methods of order 20.

The recorded replay covers 14 rational tableaux, both
normalizations, 280 grade-by-grade exact comparisons to the
independent explicit summation, and 346 aggregate squared
norms in total. The Euler unscaled result also agrees with
the independent Pólya counting recurrence through grade 21.
For Euler, classical RK4 and the 12-stage Shanks order-eight
tableau, both norms were computed through grade 21. The latter
takes about six seconds per normalization on the test computer,
including the direct grade-ten audit. This is an illustrative
timing rather than a hardware-independent performance claim.
The [exact squared values](replay.json) are stored as fractions.
No Lean formalization or new stage-count bound is claimed.

## Restriction to polynomial state degree

The same computation gives exact squared norms on the tree
classes visible to an entire class of differential equations.
For autonomous polynomial vector fields of degree at most
\(d\), omit any tree with more than \(d\) children at any vertex.
For \(\dot{\mathbf y}=P(t,\mathbf y)\), polynomial of degree at
most \(d\) in the state but with arbitrary smooth time
coefficients, instead count only **nonleaf** children.
In the autonomized field \((1,P)\), every elementary differential
of order greater than one has zero time component, so any vertex
with more than \(d\) nonleaf children vanishes identically.
Both masks are recursively imposed at every vertex.

These are sharp universal support statements, not claims that
every permitted tree is nonzero on a particular vector field.
For an allowed nonautonomous tree, give each internal vertex
\(v\) its own state coordinate, let \(\ell_v\) count its leaf
children, and set the corresponding component of \(P\) to
\(t^{\ell_v}\prod_{u}y_u\), where \(u\) ranges over its nonleaf
children. At \((0,\mathbf0)\), the elementary differential of
the target tree has a nonzero root component, whereas a different
tree has zero there. Indeed the leaf differential is purely the
time direction, and differentiation at each vertex requires
exactly its prescribed set of internal-child coordinates and
time arguments. Induction establishes the assertion from
the terminal internal vertices. In the autonomous case, give
*all* vertices their own coordinates, put the component at a
leaf equal to 1, and use the product of all children's state
coordinates at every other vertex. The same derivative argument
works. The nonautonomous one-vertex tree is isolated separately
by a constant nonzero field at grade one. Thus no additional
tree can be omitted uniformly from either mask.

To apply (4) with a cap, introduce a second formal variable
\(x\) and replace each factor by
\[
H(q_u z^{|u|}x^{a(u)}),
\]
where \(a(u)=1\) for all branches in the autonomous case, and
\(a(u)=1\) only for nonleaf branches in the nonautonomous case.
Include only already admitted branches, and compute the series
modulo \(x^{d+1}\). The coefficient of
\(x^jz^{n-1}\) records forests with exactly \(j\) charged branches
at the new root. Summing over \(j\le d\) gives the masked Gram
matrix. In (5), the divisor \(d'\) and multiplicity
\(k=\ell/d'\) contribute in degree \(ka(u)\) of \(x\).
The \(k=1\) contribution still uses the matrix product
\(\ell BG_\ell B^{\mathsf T}\), placed at degree
\(a(u)\) (which depends only on \(\ell\)).
Thus the explicit enumeration cutoff does not increase.
Storage grows by a factor \(d+1\); the simple convolution
in the replay costs at most a factor \((d+1)^2\).

The difference of consecutive cumulative squared norms gives the
exclusive polynomial-degree contribution. The nonautonomous cap
zero corresponds to bushy trees (including the singleton).
Cap one contains tall, palm and caterpillar trees in addition.
Their exclusive scores can be recovered by subtracting the
bushy, tall and palm contributions; palm trees have a unary
stem terminating in a bush. This is a classification, not a
universal best-score prescription.

At grade 21, the quadratic autonomous mask contains 1,563,372
trees, while the state-quadratic nonautonomous mask contains
23,282,901, versus 35,221,832 unrestricted. These are exact
counts (Euler's unscaled squared residual norm), computed
without grade-21 enumeration.

### Why even the correct tree class cannot replace signed errors

Consider the same constant nilpotent matrix for both problems,
with zero initial data on the unit interval:
\[
\dot y_3=t^2,\qquad
\dot y_2=y_3+\beta t^3,\qquad
\dot y_1=y_2.
\]
The exact solution is
\((t^5(1/60+\beta/20),t^4(1/12+\beta/4),t^3/3)\).
Classical RK4 and the 3/8 rule have identical stability
polynomials; here their only endpoint error is in the first
coordinate. By integrating the polynomial forcing along the
nilpotent chain, the only two grade-five local error
coefficients are
\[
\mathbf b^{\mathsf T}\!A^2C^2\mathbf1-1/60,
\qquad
\mathbf b^{\mathsf T}\!AC^3\mathbf1-1/20.
\]
They equal \((1/240,-1/120)\) for classical RK4 and
\((-1/360,-1/270)\) for 3/8. Translating the time origin
changes only lower-order terms, which are exact by order four.
For a step of size \(h\), the local first-coordinate error
is \(h^5\) times the linear combination of these two
coefficients with weights 1 and \(\beta\). Since the homogeneous step does not alter an error
confined to the first coordinate, these defects add through
\(N=1/h\) steps. The signed endpoint errors are therefore
\[
h^4(1/240-\beta/120),\qquad
h^4(-1/360-\beta/270).
\]

At \(\beta=1/2\), classical RK4 is exact and 3/8 errs by
\(-h^4/216\). At \(\beta=-3/4\), 3/8 is exact and RK4 errs
by \(+h^4/96\). Both grade-five trees are in the exclusive
palm class. Their squared unscaled norms are \(13/144\)
for classical RK4 and \(97/2916\) for 3/8; the latter is
smaller. They also share a common conversion factor of 120
from unscaled to conventional coefficients, so even the
correct class-restricted conventional norm prefers 3/8 in
both cases. Only the signed contraction distinguishes the
two forcing mixes. No stiffness, arithmetic noise or change
of spectrum enters the example.

The [mask replay](masks.py) checks both normalizations in 480 grade-by-grade comparisons against
independent direct summation and reproduces the 24 exact
rational affine integrations. These are diagnostic controls,
not additional independent benchmark model counts or claims
that a masked score improves universal prediction.

The shared `class_energies` function computes those exclusive
squared norms using the same aggregation, including the
bushy, tall, palm, caterpillar and successive degree classes.
For RK4 and 3/8, both normalizations and the six classes
through cubic agree in 240 further exact grade-by-grade
comparisons against an independent direct tree classifier.
The complete [mask replay results](masks-replay.json) retain
the cumulative masked energies and signed affine endpoint errors.

## Integer-only recurrence for rational tableaux

The rational implementation uses a stronger exact normalization:
all matrix recurrences are over integers, with rational division
only when reporting the squared norm. Let \(D\) be a positive
common denominator of all entries of \(A,\mathbf b\), let
\(\widehat B=DB\), and use \(D\mathbf w\) as the integral output
vector. In the unscaled case replace \(\mathbf v_t\) by
\(D^{n-1}\mathbf v_t\). In the conventional case replace it by
\(D^{n-1}n!\mathbf v_t\).

To see that both are integral, observe that at a root with
children of sizes \(d_u\) and multiplicities \(r_u\), the
conventional normalization brings in the integer
\[
\frac{(n-1)!}{\prod_u(d_u!)^{r_u}\prod_u r_u!}.
\tag{6}
\]
It counts partitions of the \(n-1\) distinct nonroot labels
into unordered blocks of the indicated sizes and branch
types (blocks of different types are distinguished).
The other root factor is the same diagonal
\(\operatorname{diag}(nI_s,1)\) as in the unscaled case.
The scaled leaf is still the all-ones vector.

For each coordinate pair, let
\(\widehat F_m=D^{2m}F_m\) and
\(\widehat L_m=D^{2m}L_m\) in the unscaled case.
In the conventional case multiply both additionally by
\((m!)^2\). The new Gram matrix is obtained from
\(\widehat F_{n-1}\) by the two copies of the common
root diagonal. The denominator-free form of the forest
recursion is then
\[
m\widehat F_m=\sum_{\ell=1}^m
\binom m\ell^{2\epsilon}
\widehat F_{m-\ell}\widehat L_\ell,
\tag{7}
\]
where \(\epsilon=0\) for unscaled and 1 for conventional.
Division by \(m\) is exact in the integers by the forest
partition interpretation. It is also checked by the replay.

For a repeated branch of size \(d\) and multiplicity \(k\)
in the conventional case, the integral log coefficient is
\[
d\big((k!)^2\lambda_k\big)
\left(\frac{(dk)!}{(d!)^k k!}\right)^2.
\tag{8}
\]
Both factors in parentheses are integers: one follows from
the recurrence for \(xH'/H\) after multiplying by \((k!)^2\),
the other is the number of partitions into \(k\) blocks
of size \(d\). The corresponding outer product is formed
from the integral stage features. For unscaled weights the
repeated-branch coefficient is simply \(d\).
These formulas are valid with the state-degree masks unchanged.

Finally, the squared norm is the integral Gram contraction
against \(D\mathbf w\), divided by \(D^{2n}\) in the
unscaled case and by \(D^{2n}(n!)^2\) in the conventional
case. Sparse row products avoid spending arithmetic operations
on zero entries of the tableau.

**Order verification.** Although this does not recover every
individual residual, it *does* verify every order condition
simultaneously over the rationals or reals: an exact squared
norm of zero is equivalent to every residual in that grade
being zero. This is a consequence of positivity, not valid
over arbitrary fields where nonzero squares can sum to zero.
Thus the algorithm is useful not only for principal error
calculation but also for certifying order with exact arithmetic.
For order verification alone, the repository already contains a
stronger formally verified approach: [CoordinateRootedTreeGram](../../lean/RKCert/ReviewedNative/CoordinateRootedTreeGram.lean)
uses the binary-attachment presentation of rooted trees with
positive multiplicities, integer-coordinate squares, and a
polynomial-size covariance recurrence. It does not assign
each unlabeled tree weight one in the two accuracy norms here.
The multiset recurrence is needed for those exact norms, not
for a new faster order-only checker. A Lean proof of the
unlabeled aggregate recurrence remains outstanding; an exact
numerical replay is not a Lean certificate.

The integer-path refactoring preserves the preceding two replay
files byte-for-byte (all 280 unmasked, 480 masked and 240
exclusive comparisons). For an actual high-order control,
[extrapolation.py](extrapolation.py) combines Euler trajectories
with \(k=1,\ldots,p\) substeps, using their Lagrange weights
\(k^{p-1}/\prod_{j\ne k}(k-j)\), and merges all first stages.
These are genuine order-\(p\) tableaux of width
\(1+p(p-1)/2\); they are not proposed as optimal or well-conditioned.
At p=12 and p=16, the 67- and 121-stage tableaux have exact zero
squared errors through their nominal orders and positive
principal squared errors for both normalizations. Their
repeated-branch passes visit only 37 and 200 trees.
The [p=12](extrapolation-12.json) and [p=16](extrapolation-16.json)
results record exact fractions. No new stage-count upper bound
is claimed.
The same verification succeeds for the 191-stage order-20
Euler-extrapolation tableau: the [exact principal squared norms](extrapolation-20.json)
are nonzero in grade 21 and both entire preceding grade
sequences vanish. The full computation takes roughly 78 and
76 seconds for the unscaled and conventional normalizations,
respectively, on the test machine. This directly tests the
35,221,832-tree principal grade on an actual order-20 method,
rather than on a low-order tableau evaluated at high grade.

## Globally optimal output weights for a fixed stage matrix

The aggregate matrices are useful beyond evaluating individual
tableaux. Fix \(A\) and allow the output vector \(\mathbf b\)
to vary while requiring order \(p\). Let \(G_n\) be the
augmented Gram matrix in (2), and use the unscaled or
conventional normalization. For any positive numbers
\(a_1,\ldots,a_p\), put
\[
P\coloneqq\sum_{n=1}^p a_nG_n.
\tag{9}
\]
Because these are sums of outer products, the order conditions
are equivalent to
\[
P\begin{pmatrix}\mathbf b\\-1\end{pmatrix}=0.
\tag{10}
\]
This equivalence holds over the reals; rational input permits
exact rational linear algebra. It follows directly by evaluating
the quadratic form of (9), which is a sum of nonnegative squares.
The positive factors \(a_n\) can be the integral normalizations
above, so no large rational matrix need be formed.

If the system is consistent, write its solutions as
\(\mathbf b=\mathbf b_0+N\mathbf z\), where the columns of \(N\)
form a basis of its homogeneous solution space. Partition
\[
G_{p+1}=\begin{pmatrix}H&\mathbf v\\
\mathbf v^{\mathsf T}&c\end{pmatrix}.
\]
The globally minimizing squared principal norm over these
weights is the solution of the elementary linear system
\[
N^{\mathsf T}HN\mathbf z
=N^{\mathsf T}(\mathbf v-H\mathbf b_0).
\tag{11}
\]
Indeed the quadratic objective is convex, being a sum of
squares. Equivalently (11) is the normal equation for the
least-squares problem on the principal residual vector.
It is always consistent, even if the minimizer is not
unique. Every solution minimizes the objective globally;
there is no nonlinear optimization or branch and bound.
For rational \(A\) a rational minimizer exists.
Among nonunique minimizers the implementation optionally
chooses the unique one of smallest Euclidean output norm
by a second exact least-squares calculation on the nullspace.
This tie-breaker is not asserted to optimize roundoff.

The [optimizer](optimize_output.py) exposes the shared integral
Gram recurrence, uses a fraction-free integer nullspace and
solves (11) exactly. It also compares the unrestricted output
with the best affine blend of parent output vectors, using the
same formula on their affine span. Independent stage blocks
are merged at the shared origin. The input stage matrix
is held fixed throughout: this is not global optimization
over the full RK method variety.

| Fixed matrix | Stages | Feasible output dimension | Optimal L2 / best parent, unscaled | Conventional |
|---|---:|---:|---:|---:|
| RK4 and 3/8 | 7 | 1 | 0.9893 | 0.9820 |
| Three published order-six parents | 22 | 5 | 0.4966 | 0.7084 |
| Four order-four parents | 13 | 5 | 0.9773 | 0.9356 |
| Shanks order-eight | 12 | 0 | 1 | 1 |

The order-six case has a three-dimensional flat minimizer
surface for either normalization, and the minimum is already
attained by affine blending. The four-parent order-four case
has a unique minimizer, and unrestricted output improves
on the best blend, but at substantial cost: its output L1
norm is about 127.3 (unscaled optimum) or 77.8 (conventional),
versus 1 for each parent. This cautions against minimizing
a single error norm, particularly without a cancellation
constraint. The optional order-12 Euler-extrapolation
replay (`python optimize_output.py --extrap12`) has no
output freedom at all, by the unscaled order Gram.
Its [kernel result](output-unique-p12.json) applies to both
normalizations because the order equations are identical.

All displayed optimizers through order eight were checked by
independent direct principal-tree summation, and satisfy the
lower-order conditions by the exact kernel criterion.
The [exact optimizer records](output-optimization.json)
preserve the rational weights and squared norms.

A small [exact-flow one-step probe](output_probe.py) uses eight
analytic controls and two dyadic step sizes at 90 decimal
digits, holding the combined stages fixed. The order-six
unscaled optimum beats the best parent on 4 of 16 comparisons
(and loses 12); the conventional optimum wins 5 and loses 11.
The four-parent order-four optima win none, tie six and lose ten.
The RK4/3/8 blends win none either. The unchanged Shanks
output ties every comparison. These are local truncation
comparisons against the *best* parent on each problem, not
equal-RHS-cost comparisons or additional independent ODE
census entries. They reinforce the exact Palm cancellation
counterexample: global minimization of a mathematically natural
unsigned norm is not the same as minimizing application error.
The [records](output-probe.json) retain individual errors.

## Exact cancellation-constrained Pareto frontier

The preceding 13-stage order-four example admits an exact full
two-objective frontier. Minimize the squared principal norm and
the output L1 norm together, using the same fixed stage matrix.
For either normalization, divide the squared principal norm by
the best parent's squared norm (a positive scale that does not
change the Pareto set). For each \(\lambda\ge0\) solve
\[
\min_{\mathbf b\text{ of order }4}
\tfrac12\,\mathbf w^{\mathsf T}G_5\mathbf w+
\lambda\|\mathbf b\|_1.
\tag{12}
\]
The Gram is understood to have the above positive scale.
In this example \(N^{\mathsf T}HN\) is positive definite,
so every penalized optimum is unique.

On a face with a fixed set of zero coefficients and fixed signs
of the others, the stationarity equations are linear in the
output coordinates, the multipliers on the zero coefficients,
and \(\lambda\). Thus the optimum is affine in \(\lambda\)
until a sign or subgradient inequality becomes tight. At a
zero coefficient the subgradient contribution must lie in
\([-\lambda,\lambda]\); at nonzero coefficients it is
\(\lambda\operatorname{sign}(b_i)\). These conditions suffice
for global optimality by convexity. The replay projects the
small rational multiplier polyhedron onto the parameter by
Fourier–Motzkin elimination, allowing dependent zero-coordinate
constraints. Floating-point optimization only proposes faces;
all accepted intervals have rational certificates. The affine
stationarity and sign inequalities checked at the endpoints
therefore establish optimality everywhere on each interval.

The [full certificate](pareto-output.json) has 20 intervals for
unscaled and 16 for conventional normalization, covering the
entire nonnegative parameter ray. The final interval in each
case is constant with nonnegative output weights and L1 norm 1.
The Pareto frontier is obtained from these affine outputs:
L1 is affine within each face and squared truncation error
quadratic. Convexity gives all nondominated points by supporting
weighted sums, including the nonnegative endpoint. Reproduce
the search with `python pareto_output.py`, or check the stored
exact certificates without any floating-point face search
using `python pareto_output.py --verify`.

| Output L1 budget | Unscaled squared norm / best parent | Conventional |
|---:|---:|---:|
| 1 | 0.978206 | 0.936256 |
| 2 | 0.964059 | 0.878126 |
| 4 | 0.959717 | 0.876161 |
| Unconstrained | 0.955194 | 0.875295 |

With budget 4, about 90% of the potential unscaled *squared*
norm reduction and 99% of the conventional reduction survive,
without increasing the output L1 norm to 127 or 78. This is
a fixed-matrix optimization statement, not a global frontier
over all stage matrices or a guarantee on ODE error.

The [precision probe](pareto_probe.py) compares four budgets
on eight exact-flow examples at a single dyadic step size,
with dyadic initial states and nearest-even stored rational
coefficients. It separates coefficient-only, arithmetic-only
and combined error relative to a 256-bit reference execution.
At 24-bit significand precision, median combined deviation
for the unscaled optimum is 1.30e-7 unconstrained versus
2.31e-9 at budget 4; the conventional figures are 7.91e-8
versus 4.70e-9. These 192 one-step comparisons are deliberately
small controlled probes, not universal rankings or additional
ODE census credit. See [exact budget points and numerical
records](pareto-probe.json). Both the analytic frontier and
precision data favor controlling cancellation separately,
rather than optimizing a single principal norm in isolation.

### Lean optimality interface

The [fixed-stage least-squares module](../../lean/RKCert/ReviewedNative/FixedStageLeastSquares.lean)
formalizes the generic optimality argument without assuming a field:
the scalar absolute-value supporting-functional inequality, exact
quadratic difference, penalized gap with its nonnegative squared
remainder, budget optimality, uniqueness on a residual-injective
direction, and affine sign certificates on intervals and rays all
hold over a linearly ordered commutative ring. It also defines the
linear map of weighted Butcher elementary weights at fixed stage
matrix and proves that two order-p outputs differ in the kernel
of all lower-order normalized weight rows. Consequently
`rk_budget_optimal` accepts a concrete certificate comprising
lower-order row multipliers, scaled output subgradients and the
order hypotheses, then proves global error minimality against
every other order-p output with no larger output L1 norm.
No enumeration is required by that theorem itself.
The [audit](../../lean/AuditFixedStageLeastSquares.lean) lists
14 principal proof entry points, including
`rat_rk_budget_optimal`, which transports exact rational certificates
to arbitrary ordered fields.

The [budget-four module](../../lean/RKCert/ReviewedNative/ParetoBudgetFour.lean)
instantiates this interface for both normalizations of the fixed
13-stage matrix. It checks fourth order for each output using the
full finite order checker, verifies the cancellation norm is exactly
four, and checks each stationarity and subgradient identity by kernel
reduction of rational expressions. Its optimality theorems apply to
all order-four real (indeed ordered-field) output vectors on the same
matrix with cancellation norm at most four. The objective uses the
explicit nine order-five tree representatives and the literal
normalization factors, as generated by `generate-pareto-lean.py`.
The independent recursive multiset enumeration identifies these
as the nine unlabeled rooted trees of order five; that enumeration
and normalization identification are not separate Lean theorems.
The [budget-four audit](../../lean/AuditParetoBudgetFour.lean)
covers each final optimum and the underlying rational checks.
Both modules pass Lean 4.34.1, 4.36.0 and 4.37.1 with standard
foundational axioms only. The full 36-interval frontier and
unlabeled multiset recurrence remain exact-arithmetic results,
not full Lean certificates.

### Lean forest recurrence

The [forest moment recurrence](../../lean/RKCert/ReviewedNative/ForestMomentRecurrence.lean)
formalizes the generating-function argument at finite truncation over
an arbitrary commutative ring. For the Euler derivative
\(E(f)=Xf'\), a local certificate is the divisibility
\(X^N\mid E(f)-f\ell\). The product rule adds logarithmic
derivatives without division; substitution of \(qX^d\) multiplies
the log derivative by \(d\) and the certified cutoff by \(d\).
Thus no formal inverse-series library, characteristic-zero assumption,
or infinite-product construction is needed.

The module proves:

- the exact multiset interpretation of the finite forest product
  (one multiplicity for each distinct branch);
- the local coefficient recurrence for the truncated logarithmic
  series with constant term one, and the global forest convolution;
- the explicit sparse weighted log coefficient
  \(\sum_k [n=dk]d\lambda_k q^k\);
- the half-grade cutoff: for \(0<n<2d\), only \(k=1\)
  can contribute. Thus higher multiplicities require branch
  grades at most half the target grade.

These results hold for either branch multiplicity sequence, including
the geometric and inverse-squared-factorial choices when those
coefficients exist. The [audit](../../lean/AuditForestMomentRecurrence.lean)
lists 21 proof entry points. The remaining link from the abstract
finite branch set to the recursive unlabeled rooted-tree Gram matrices,
including the normalization-specific integer scaling and the executable
Python implementation, is still established by the written argument
and exact arithmetic checks above, not by Lean.

### Fixed-stage feasibility via the shared witness basis

The output optimizer now uses the existing
[division-free augmented-span recurrence](../erk-signed-reverse/AUGMENTED-SPANS.md)
instead of recovering lower-order feasibility from the sum of Gram
matrices. The recurrence retains original rooted trees alongside their
vectors and reduces the resulting equations across all grades. At most
\(s+1\) actual tree equations determine the output-weight affine space
for a given stage matrix; an inconsistent system has a witness linear
combination of these equations. The optimization still uses the
principal Gram matrix, which retains the multiset magnitudes necessary
for the Euclidean objective. No assumption that the stage matrix itself
is known independently of the existence problem is removed.

The four previous optimization cases in both normalizations reproduce
the same JSON output byte-for-byte. The independent
`python span_probe.py` replay checks complete direct row spaces, an
inconsistent order-two control, and the signed reverse 26-stage
order-twelve construction. The latter needs 1,024 candidate products
through order twelve (1,572 through order thirteen), with 26 actual
tree equations in the combined order-twelve basis. Every retained
feature was independently evaluated. The grade-thirteen tall tree
has relative defect -3550. This is a compact feasibility certificate,
not a new stage-count bound or principal-norm algorithm.

## High-order constructor controls: orders 12, 16 and 20

`compare_high_order.py` adds even modified-midpoint extrapolation
(endpoint smoothing, polynomial extrapolation in reciprocal squared
substep counts) and selected signed-reverse existence tableaux to the
Euler-extrapolation norm controls. The two extrapolation families
are mathematically distinct; the three orders within each family
are not independent constructors. All eight norm-panel tableaux
pass the actual-tree span feasibility checker. Their exact principal
norms use the multiset recurrence (including 35,221,832 grade-21
trees without enumerating them). The extreme 70-stage order-20
signed-reverse example was included only in the guarded matched-work
experiment, not the exact-norm panel.

| Order | Construction | Stages | Output L1 | Maximum stage row L1 | Relative principal L2 | Conventional principal L2 |
|---:|---|---:|---:|---:|---:|---:|
| 12 | Euler extrapolation | 67 | 4.13e5 | 0.917 | 1.186 | 5.04e-10 |
| 12 | Modified midpoint | 43 | 25.1 | 1 | 0.580 | 9.36e-9 |
| 12 | Signed reverse | 25 | 56.0 | 8.74e13 | 7.68e27 | 5.56e21 |
| 16 | Euler extrapolation | 121 | 6.15e7 | 0.938 | 1.212 | 3.45e-14 |
| 16 | Modified midpoint | 73 | 115 | 1 | 0.653 | 1.34e-11 |
| 16 | Signed reverse | 45 | 6.02e4 | 1.05e152 | 4.82e290 | 1.22e282 |
| 20 | Euler extrapolation | 191 | 9.33e9 | 0.95 | 1.231 | 3.51e-18 |
| 20 | Modified midpoint | 111 | 536 | 1 | 0.731 | 2.05e-14 |

There are 384 one-step probes (eight ODE mechanisms, two step sizes,
three significand precisions). Reference paths were independently
recomputed at doubled precision, with discrepancies checked against
the truncation errors; the extreme signed-reverse order-16 case
required enhanced precision. Stored coefficients are rounded to
binary significand precision, with unbounded exponents.

`high_order_matched_work.py` contains a separate 216-solve matched
evaluation-budget control, running the same eight ODE mechanisms up
to time 1/8. Each order uses a budget of four Euler-extrapolation
steps, taking as many whole steps of each other method as fit.
Native and high-precision paths are stopped when an intermediate stage
or state exceeds 10^100 in magnitude. This guard is a declared
experimental stopping rule, not a proof of divergence. Intended
reference paths were checked at 512 and 1024 bits.

Modified midpoint achieved smaller total error than Euler extrapolation
in all 72 matched comparisons (24, 53 and 113 significand bits at
each of the three orders). The binary53 median errors were respectively
2.11e-13 versus 5.22e-17, 8.84e-11 versus 1.61e-16, and 4.94e-9
versus 1.80e-15. The conventional principal L2 norm consistently
ranks Euler ahead of midpoint, whereas the relative L2 norm and
output L1 favor midpoint. This comparison shows why the conventional
coefficient magnitude alone should not be used as an overall accuracy
score. The small signed-reverse stage counts do not imply usable
numerical methods: at orders 16 and 20 every matched trajectory hit
the numerical guard at every tested precision.

These are controlled constructor comparisons, not an unbiased
application census, a universal ranking, or new order barriers.
The full exact fractions, checked reference gaps and individual
diagnostics are in the six deterministic gzip JSON outputs.
