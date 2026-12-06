# Consistency-preserving binary rounding of RK output weights

**Question.** Can the exact first order condition be preserved when storing
an otherwise exact real RK tableau in a finite binary format, without
substantially perturbing the coefficients? This is a coefficient-storage
construction, not an extra intrinsic accuracy score. It removes one source
of error but cannot remove arithmetic roundoff or guarantee a more accurate
numerical step.

## 1. Exact optimization problem

Fix an intended consistent tableau \((A,\mathbf b)\), and a binary format
with \(q\) significand bits and unbounded exponents (no over/underflow in
the experiments). Put \(u=2^{-q}\). Keep \(A\) rounded to nearest as before.
Among binary representable output weights \(\widehat{\mathbf b}\) with
\(\sum_i\widehat b_i=1\) **as an exact rational identity**, and
\(\widehat b_i=0\) for every \(b_i=0\), minimize the dimensionless cost

\[
 \max_{i:b_i\ne0}\frac{|\widehat b_i-b_i|}{u|b_i|}.
\]

This is one precise way of limiting storage perturbations, not a claim that
this norm minimizes the local flow error. For ties at the certified optimum
upper cost, minimize the number of weights changed from independent
round-to-nearest (RNE); the remaining tie is deterministic. For rational
input coefficients the objective is exact. For isolated algebraic
coefficients it is certified in an interval, and the tie-break applies at
the feasible upper threshold, not to an unproved exact algebraic tie.

### Adjacent binary values: exact carry optimization

For each nonzero intended coefficient, take the lower and upper directed
binary roundings. Equal endpoints give a singleton. For an isolated real
coefficient, directed rounding of both ends of its enclosure must agree
for each direction; this certifies the actual bracket. For each candidate
\(y\) at a coefficient with sign-definite enclosure \([l,h]\), the
cost bounds follow from the extrema of \(|y/x-1|/u\) on \([l,h]\):
the maximum occurs at an endpoint; the minimum is zero if \(y\in[l,h]\)
and otherwise occurs at an endpoint. All costs in the implementation
use exact rational arithmetic. Adjacent binary values differ by a
power of two and have true relative cost at most \(2u\) before division
by \(u\).

At a proposed cost threshold, discard candidates exceeding that threshold.
For each remaining coefficient subtract its smallest allowed value.
For a two-choice coefficient the remaining possible increments are
\(0\) and \(2^k\), for an integer \(k\). Group these pairs by exponent.
If the required residual is not a nonnegative integer multiple of the
smallest increment, no choice is possible. Otherwise express the residual
in units of this increment and process groups from smallest to largest
exponent. For a group containing \(n\) such choices, select some
\(m\in\{0,\ldots,n\}\) of them, where each state has remaining integer
residual \(r\). Require \(m\le r\) and \(m\equiv r\pmod2\); the next
residual is \((r-m)/2\). Gaps have the empty group. The procedure accepts
exactly when the final residual can be zero. Indeed, each step is exactly
division of the remaining sum constraint by the next power of two.
For fixed \(m\) take the \(m\) cheapest changes in flip count; dynamic
programming retains the cheapest path to each remaining residual.
Monotonic feasibility permits binary search of the finite list of
candidate costs.

### General binary values: a global certificate

Adjacent choices need not suffice. Enumerate binary successors and
predecessors of RNE up to normalized cost \(B\) (include a candidate
when its rigorous cost lower bound is at most \(B\)). Monotonicity outside
the coefficient enclosure proves completeness. The budgets used in the
experiment are \(2,4,8,16,32,64\). The actual formats are \(q=11,24,53\);
these radii preserve sign and exclude a change to zero for nonzero
coefficients. Tests at smaller \(q\) use appropriately small budgets.

For an arbitrary finite allowed set, subtract its smallest value and
factor the finest power of two dividing all differences in the set.
The normalized differences are a finite set of nonnegative integers.
For each exponent group compute every attainable integer sum (a
multiple-choice subset-sum); the same parity/carry recursion applies
with these sums instead of all \(m\) between zero and \(n\). Bitsets
compute feasibility, and a second exact pass minimizes the flip count.

Using all lower-bound costs gives a lower bound on the true optimum.
Using upper-bound costs gives a feasible assignment and upper bound.
As every feasible candidate within the radius is enumerated, whenever
the upper optimum lies within \(B\) these bounds enclose the **global**
minimax over all binary representables, not just adjacent values.
If the optimistic search finds no solution up to \(64u\), there is no
solution within that relative radius; we make no assertion of global
infeasibility.

The search is over exact dyadic data and does not depend on numerical
optimizer tolerances. The independent exhaustive replays cover 160
random signed-weight fixtures, 50 further multichoice fixtures, and
57 small catalog instances at each format.

## 2. Obstructions and an explicit optimal RK4 repair

Adjacent rounding cannot always realize consistency. For example, let
\(M=3\cdot2^{q-1}\). The two signed weights \(M+1/2,-M+1/2\) sum to one
but both brackets consist of even integers: their sum can never be one.

Even positive weights need not admit an arbitrarily small relative
repair. Let \(\mathbf b=(1-\epsilon,\epsilon)^{\mathsf T}\), where
\(\epsilon>0\). Positive binary coefficients with exact sum one must
have the smaller coefficient at least \(u\), as the largest representable
number below one is \(1-u\). Thus no repair within relative radius
\(Bu<1\) exists when \(\epsilon(1+Bu)<u\). This proves that consistency
preservation at a uniformly small relative coefficient cost cannot hold
for every tableau. Exact fixtures with \(\epsilon=2^{-3q}\) verify this
obstruction at each of the three formats.

The classical four-stage fourth-order tableau, by contrast, has a simple
optimal repair. For \(q\ge4\), define \(t=\operatorname{RN}_q(1/6)\) and
\(e=t-1/6\). The binary spacing around \(1/6\) is \(u/4\), with fractional
phase \(1/3\) or \(2/3\), so \(e=\pm u/12\). Independent rounding gives
\((t,2t,2t,t)^{\mathsf T}\) with sum \(1+6e\). Choose instead

\[
 \widehat{\mathbf b}=(t,2t,1-4t,t)^{\mathsf T}.
\]

The third coefficient differs from \(2t\) by the single binary spacing
\(-6e\). Its relative perturbation is exactly \(u\) and the other
relative perturbations are \(u/2\). Any change from independent RNE
must use a non-nearest value of \(1/6\) or \(1/3\); the nearest alternative
already has relative cost \(u\). Thus the construction is globally
minimax with normalized cost one and exactly one changed weight.
Interchanging the two middle weights gives another optimum.

The unchanged classical stage matrix has
\(\mathbf c=(0,1/2,1/2,1)^{\mathsf T}\). Symmetric end weights and exact
sum imply \(\widehat{\mathbf b}^{\mathsf T}\mathbf c=1/2\).
Both order-two conditions therefore hold exactly; order three cannot
hold for a dyadic tableau (its chain weight would have to be \(1/6\)).
For the displayed third-weight repair,

\[
 \widehat{\mathbf b}^{\mathsf T}\mathbf c^{\odot2}-1/3=e/2,
 \qquad
 \widehat{\mathbf b}^{\mathsf T}\! A\mathbf c-1/6=-e/2.
\]

For a fixed sufficiently smooth IVP the coefficient perturbation of
the mathematical RK increment now starts at order three in \(h\),
instead of order one. This is a statement about the stored coefficient
map (not arithmetic or actual total error). The proof and identities were
also checked exactly for every \(q=4,\ldots,113\).

## 3. Exact catalog result

Use the previously sealed catalog of orders 2–12, 67 distinct literal
tableaux. The QD4 synonym for classical RK4 is listed but counted once.
All 201 binary weight-bracket sets were certified complete. The stage
matrix is never modified by this optimization.

| Significand bits | RNE inconsistent | Adjacent repair | Global minimax repair found | Median cost | Repairs within \(2u\) |
|---:|---:|---:|---:|---:|---:|
| 11 | 60 | 42 | 58 | 1.0441 | 51 |
| 24 | 61 | 45 | 59 | 1.0000 | 49 |
| 53 | 58 | 37 | 58 | 1.2683 | 46 |

The largest certified normalized cost among the repairs is 16,16,32,
respectively. At 11 and 24 bits the two unresolved global instances are
Euler extrapolation orders seven and eight, for which no solution exists
within the tested \(64u\) radius. Every inconsistent named construction
has a repair. At 53 bits the largest width of the rigorous optimum-cost
interval is below \(1.23\times10^{-118}\).

Replaying all rooted-tree conditions through the intended order on the
rounded stage matrix and repaired weights confirms that the first
defective grade becomes exactly two, **except classical RK4 and Kutta3,
where it becomes exactly three**, in every tested format. This conclusion
uses the certified leakage bounds, not a numerical zero threshold. The
median repaired/old ratio for the maximum absolute relative residual
through the intended order is one at each format; at 53 bits it becomes
strictly smaller in 22 instances and strictly larger in 24, with range
0.4242–2.1755. Enforcing the first condition does not simultaneously
minimize all higher-condition residuals.

## 4. Independent-error-channel intervention

This is a paired intervention on the five already registered geometric
and continuum holdout models: continuous QR for a nonnormal matrix flow,
symmetric positive-definite geodesic flow, logarithmic LP central path,
smooth shallow-water semidiscretization in primitive variables, and a
stellar Vlasov–Poisson phase-grid semidiscretization. It adds **zero**
independent ODE formulations and reuses their archived reference flows.

The selection is frozen by the existence of both an inconsistent RNE
weight vector and certified repair at a given format, and an archived
matched comparison for the method. There are 62 literal methods, 172
method/format variants, six states and three step sizes per model.
15,480 cells were planned, 15,479 observed. One archived missing-format
record (ERK11-weighted23, logarithmic central path, state 1, coarsest
step, 11 bits) was excluded. Invalid mathematical stage channels are
also omitted, not assigned artificial errors; at 11 bits there are
5095 valid coefficient channels and 5044 valid arithmetic channels.
At 24 and 53 bits every observed cell's channels are valid.

For each pair the stage coefficients, states, RHS program, stage
computations and arithmetic operation order are identical; only the
output weights change. The same reference, weight-normalized RMS norm,
and binary significand rounding operations as the archived study are
used (MPFR RNE, separate operations, wide exponent range; not native
IEEE hardware, not fused multiply-add). Define the exact intended-map
increment and mathematical stored-map increment at the same initial
state using high-precision evaluation. The pure coefficient error is
their difference at the unrounded initial state. The arithmetic error
compares the finite-precision increment with the mathematical
stored-map increment at the same rounded state. Combined rounding at
stored input compares the finite-precision increment with the intended
map there. Total increment error compares the computed increment with
the true flow increment from the original state; stored total error
instead compares the final rounded state with the true endpoint.
These channels are norms of distinct errors, not independent random
variables, and should not be added in quadrature.

Each independently rounded baseline is tested against the previous
archived coefficient, arithmetic, total-increment and stored-state
measurements (relative tolerance \(5\times10^{-11}\), absolute
\(10^{-78}\)). The pure coefficient comparison uses 320-bit
arithmetic; 1715 paired rechecks at 384 bits have maximum difference
\(1.83\times10^{-93}\). The previously certified tiny unresolved
stage-matrix entry in the 17-stage order-eleven construction is treated
by interval increment replay (270 checks, maximum discrepancy bound
\(4.13\times10^{-96}\)); the archived finite-precision operation-margin
certificate is unaffected because the stage matrix and output support
do not change. These are scoped high-precision/interval checks, not
a formal forward error certificate for every floating-point norm.

Statistics weight construction families equally, then methods within
family equally, models within method equally, and valid matched
state/step cells equally within model. The named-only subset excludes
extrapolation and internal exact constructions. A material change is a
ratio below .99 or above 1.01. Ratios use repaired/RNE error.

| Bits | Pure coefficient median ratio | Strictly better | Arithmetic median ratio | Combined median ratio | Stored total median ratio |
|---:|---:|---:|---:|---:|---:|
| 11 | .02330 | 94.86% | .99889 | .99877 | 1 |
| 24 | .03991 | 94.58% | 1.00004 | 1 | 1 |
| 53 | .02724 | 95.52% | 1.00060 | 1 | 1 |

For the 53-bit named subset (3960 valid cells), the pure coefficient
median ratio is .02448 and the weighted strict improvement rate is
98.10%. For all 53-bit methods, the median improvement persists on
excluding each whole constructor family (median ratio .02398–.03085)
and each whole model (.02567–.02866). These are robustness checks on a
fixed panel, not confidence intervals or claims of independent observations.

At the three successively quartered step sizes the 53-bit all-method
pure coefficient median ratios are .09647, .02498 and .006264; strict
improvement rates are 92.78%,95.85%,97.93%. These observations agree
with a higher leading power of \(h\); they do not assert that all errors
have the same slope or that the all-grade residual norm is smaller.

The actual step shows the limitation. At 53 bits the weighted material
change rates for *combined* rounding error are 38.79% better, 29.23%
worse, and a median ratio of one. For total increment error they are
20.50% better and 16.28% worse. For final stored total error they are
3.89% better, 2.84% worse; 83.55% are exact ties as recorded in this
comparison. The named subset shows similarly little total-step benefit.
This is not a long-time adaptive solver experiment.

For the classical RK4 repair the 53-bit median pure coefficient ratio
is \(4.31\times10^{-5}\) with improvement in every valid matched cell.
The attempted repair therefore makes the mathematical stored tableau
much more faithful to the intended map; it does not necessarily make
the actual finite-precision solution more accurate.

## 5. Conclusion and replay

Consistency-preserving weight rounding is often cheap and removes the
dominant low-order coefficient-storage defect. It is not universally
cheap, does not restore high order, and does not generally improve
the arithmetic error or total stored step. **No new default intrinsic
score or implementation recommendation is inferred.** Precision-specific
actual leakage profiles, signed principal defects, and actual
arithmetic conditioning remain distinct quantities.

The compressed results contain exact candidate/cost certificates,
all-grade leakage bounds, all matched channel magnitudes, and the
full model/family/order summaries. Input hashes record the reused
catalog and prior experiments rather than duplicating their bytes.
The replay uses Python, gmpy2 and python-flint; from this directory run

    ./reproduce.sh /path/to/ai-generated/research

A second argument can point at a separately staged tree-conditioning
packet. There are no network dependencies during replay. The replay
recreates the derived result files and checks REPRODUCE.sha256, while
SHA256SUMS checks the complete sealed packet. The empirical cache is
not published; a fresh replay computes all comparisons.
