# Prescribed square-zero common diagonal: exact minima through order eight

Let \(R\) be any nonzero commutative unital ring and fix
\(\gamma\ne0\) with \(\gamma^2=0\). For \(p\le8\), assuming
\(p!\in R^\times\), the exact minimum number of stages of an
RK tableau of order at least \(p\) with lower triangular \(A\)
and every diagonal entry equal to \(\gamma\) is

| Order | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Minimum | 1 | 2 | 3 | 4 | 6 | 7 | 9 | 11 |

Each witness also has exact order \(p\) after every allowed base
change. The assumption on \(p!\) is necessary by the tall-tree
condition. This strengthens the earlier rational-algebra statement
to all factorial-admissible rings. The result is a written proof
with exact arithmetic replay, not yet a Lean certificate for the
lifted tableaux. It concerns a prescribed **nonunit** diagonal
only, not strict SDIRK over a field or a unit-diagonal bound.
It does not contradict the [full-series conversion](../moenius-nonreduced-sdirk/README.md)
or its [sharpness](../canonical-rk-realization/INTEGRAL-DOMAIN-BOUNDARY.md):
only the order conditions through a fixed \(p\) are preserved.

## Proof

**Lower bound.** Reduction modulo a maximal ideal kills
\(\gamma\), preserving the order conditions and number of stages.
The [known ERK ring lower bounds](../../CURRENT.md#exact-explicit-minima-over-nonzero-commutative-rings)
through eight apply to the residue field, also in positive
characteristic when \(p!\) is a unit.

**Upper bound.** Let \((A,\mathbf b)\) be a rational ERK tableau
whose coefficients are in \(\mathbb Z[1/p!]\). For a lower
triangular matrix \(D\) with diagonal 1 and vector \(\mathbf e\),
define
\[
 A'\coloneqq A+\gamma D,\qquad
 \mathbf b'\coloneqq \mathbf b+\gamma\mathbf e.
\]
Every rooted-tree elementary weight is a polynomial in the
tableau coefficients. Because \(\gamma^2=0\), the coefficient
of \(\gamma\) in this substitution is exactly its directional
derivative in \((D,\mathbf e)\). Thus the required order
conditions reduce to a linear system over \(\mathbb Z[1/p!]\)
in the strict entries of \(D\) and the output correction.

The existing factorial-admissible explicit seeds at orders five
through eight have rational solutions of the derivative system.
The additional primes in some of these rational solutions can
be removed by local elimination. For any prime \(q>p\) dividing
the denominator, solve with pivots of smallest \(q\)-adic valuation
in each remaining coefficient block; the recorded solutions have
denominators prime to \(q\). Combine the solutions as follows.
If \(\mathbf x,\mathbf y\) are solutions whose unpaid denominator
LCMs are \(d,e\), put \(g=\gcd(d,e)\), and choose integers
\(u,v\) with \(ud+ve=g\). Then
\[
 \frac{ud\mathbf x+ve\mathbf y}{g}
\]
is another solution with unpaid denominator LCM dividing \(g\).
This removes the chosen prime without introducing any new unpaid
prime. All four larger tableaux are resolved by finite exact
elimination and verified by the independent integer checker.

| Order | Rational derivative rank | Order conditions | Common paid denominator \(H\) |
|---:|---:|---:|---:|
| 5 | 15 | 17 | 145800 |
| 6 | 24 | 37 | 691200 |
| 7 | 38 | 85 | 192116111040000 |
| 8 | 57 | 200 | 1613103206400 |

The source seeds are [order five](../erk-five-ring-witness/README.md),
[order six](../../lean/RKCert/ReviewedNative/ERK6FactorialSeven.lean),
[order seven](../../lean/RKCert/ReviewedNative/ERK7FactorialNine.lean),
and [order eight](../../lean/RKCert/ReviewedNative/ERK8FactorialEleven.lean).

**Exact order after base change.** The independent verifier
also checks that the greatest common divisor of the cleared
base residual numerators at grade \(p+1\), all with denominator
\(H^{p+1}\), has only paid prime factors. Their ideal over
\(\mathbb Z[1/p!]\) is therefore the unit ideal. In any maximal
residue field of \(R\), the correction vanishes, so these
residuals cannot all vanish. Thus every lifted tableau has exact
order \(p\), even in allowed positive characteristics. This
step is necessary: at orders seven and eight the next tall-tree
residual alone has an unpaid numerator factor.

For a small example at order four, use the classical 3/8 method
and
\[
 D=\begin{pmatrix}
 1&0&0&0\\
 -2&1&0&0\\
 0&0&1&0\\
 4&0&-6&1
 \end{pmatrix},\qquad \mathbf e=\mathbf 0.
\]
All eight order conditions hold over the square-zero algebra.
The order-five bush cleared residual has constant part \(1/54\),
which is a unit whenever \(4!\) is a unit.

## Reproduction

Run `node solve-paid.cjs` to generate the corrections for the
four larger seeds, including the local elimination and Bézout
steps. Run `node verify-paid.cjs` for the independent scaled
integer verification of all eight embedded witnesses. This
checks both coefficients in \(\mathbb Z[\gamma]/(\gamma^2)\)
and the next-grade residual gcd, with one common paid
denominator per tableau. It enumerates the rooted trees
independently through order nine; no dependencies are required.

The earlier rational-only witnesses, including alternative
classical methods through order six, are retained in
`solve.cjs` and `replay.cjs`. They are independently
verified but not all their denominators are paid; they are not
needed for the stronger theorem.

## Extension: arbitrary independently prescribed nilpotent diagonals through order five

Let $R$ be a nonzero commutative unital ring with $p!$ invertible.
For $1\le p\le5$, the explicit minima $1,2,3,4,6$ are also the
exact minima when the diagonal entries are prescribed nilpotents,
independently at each stage. In particular, a prescribed common nilpotent
may have arbitrary nilpotence index. The same residue-field lower bound
applies. This is a written proof with exact arithmetic verification.

**Lifting lemma.** Let $I$ be the ideal generated by the finitely many
prescribed diagonal entries. It is nilpotent: if the generators
$\gamma_i$ satisfy $\gamma_i^{d_i}=0$, then
$I^{1+\sum_i(d_i-1)}=0$. Let $F$ be the vector of the ordinary order
condition residuals, written as elementary weights minus their exact
values. These are polynomials over $\mathbb Z[1/p!]$. Suppose an
explicit seed satisfies $F=0$ and its derivative in the free strict
entries and weights has a right inverse over $\mathbb Z[1/p!]$.
Install the prescribed diagonal. The residual is now in $I$. At any
iteration where $F(x)\in I^k$, choose a free-coordinate correction
$\Delta=-J_0^+ F(x)\in I^k$, using the fixed right inverse of the
seed derivative. The derivative at $x$ agrees with $J_0$ modulo $I$,
so the polynomial expansion gives $F(x+\Delta)\in I^{k+1}$;
terms of degree at least two in $\Delta$ belong to $I^{2k}$.
This argument uses neither division by a nilpotent nor a complete ring.
After finitely many steps the residual is zero, with the prescribed
diagonal unchanged. If the next-grade defects of the explicit seed
generate the unit ideal, reduction modulo a maximal ideal of $R$
also proves exact order $p$.

**Seeds.** The first four rows of the following table use the classical
Euler, Heun, Kutta third-order and 3/8 tableaux. At order five,
use the explicit tableau whose strict rows and output weights are

| Row | Strict entries |
|---|---|
| 1 | empty |
| 2 | $1/3$ |
| 3 | $1/8,3/8$ |
| 4 | $1/2,-3/2,2$ |
| 5 | $11/54,-1/18,2/9,-1/27$ |
| 6 | $25/128,-15/64,7/32,-9/256,27/256$ |

$$
\mathbf b^\top=(-1/30,0,22/15,2/15,-27/10,32/15).
$$

This is a specialization of the separate stage-order-three construction
in Hairer, Nørsett and Wanner, *Solving Ordinary Differential Equations I*,
§II.5. All coefficients have paid denominators. Enumerate strict entries
row by row, then weights, with zero-based indices. In the fixed tree order
of the replay, the following square derivative minors suffice.

| $p$ | Columns | Determinant |
|---|---|---|
| 1 | 0 | $1$ |
| 2 | 0,1 | $-1/2$ |
| 3 | 0–3 | $1/108$ |
| 4 | 0–6,8 | $-1/35831808$ |
| 5 | 0–10,12–16,17 | $49/H$ |
| 5 | 0–10,12–16,18 | $302/H$ |

Here $H=2^{19}3^{15}5^{10}=73466403840000000000$.
In order five replace the last direction by 37 times direction 17
minus 6 times direction 18. Its minor has determinant
$(37\cdot49-6\cdot302)/H=1/H$. Thus all five seeds have a
split-surjective derivative over their factorial localization. The
next-grade cleared residual numerators have gcd one in each case.

Run `node verify-nilpotent.cjs`. This computes the elementary
weights and directional derivatives by exact scaled-integer rooted-tree
evaluation and checks the displayed minors by rational elimination,
as well as the next-grade residual gcd. The earlier square-zero
witnesses at orders six through eight are unaffected; arbitrary
nilpotent diagonals at those orders are not claimed here.

### Why the D(1) seed family cannot provide a surjective derivative

For a tree $t$, write $[t]$ for its extension and $t\#[\bullet]$
for its rooted sum with the two-vertex tree. For every $|t|\le p-1$,
the order conditions imply
$$
\bigl(\mathbf b^\top A-\mathbf b^\top+\mathbf b^\top C\bigr)
\boldsymbol\Phi_t(A)=0.
$$
Indeed, if $|t|=n$, then $[t]!=(n+1)t!$ and
$(t\#[\bullet])!=(n+1)t!/n$; the three exact weights cancel.
These linear combinations of the raw order equations are independent
over the factorial localization: in descending order of $|t|$,
the extension $[t]$ is the distinct unary-root term, whereas the
rooted sum has a nonunary root unless $t=\bullet$; for the leaf
the common coefficient is 2, a unit. At a D(1) seed the row in
parentheses is zero. Differentiating these independent combinations
then factors through differentiating that single row of length $s$.
Over a field the derivative therefore loses at least
$\max(0,\#\{t:|t|\le p-1\}-s)$ ranks. In particular, at order
five with six stages it has rank at most $17-(8-6)=15$.
This rules out the surjective-derivative lifting strategy for the
entire D(1) chart, not nonlinear lifting by other means.

## Order six: repair just the first diagonal

For a prescribed common nilpotent $\gamma$ over a nonzero
commutative unital ring with $6!$ invertible, a method of exact order
six exists with $r+6$ stages whenever $\gamma^r=0$ and $3\le r\le17$.
In particular, the construction gives nine stages for a cube-zero
diagonal; the sharper eight-stage construction is given below (seven
is already attained if $\gamma^2=0$).
The lower bound remains the residue-field ERK lower bound. This is an
exact-arithmetic construction, not a Lean certificate; the exponent
cutoff here records how far the construction has been verified.
The earlier square-zero results are unchanged.

**The local obstruction.** Consider order-six seven-stage tableaux over
$\mathbb Q[z]/(z^3)$ whose reduction modulo $z$ is either the
[factorial-admissible explicit seed](../../lean/RKCert/ReviewedNative/ERK6FactorialSeven.lean)
or the classical seven-stage order-six tableau in
[Butcher (1964)](https://doi.org/10.1017/S1446788700023387).
Prescribe the seven diagonal entries to be $d_1z,\ldots,d_7z$.
For either fixed seed, the necessary and sufficient condition for
lifting through the ordinary order-six equations is $d_1=0$.

Indeed, the Jacobian in the 28 strict entries and weights has rank 24
and all seven diagonal directions admit a first correction. Express
the general first correction as a linear combination of seven
particular solutions and four kernel directions. The compatibility
conditions for the second correction are homogeneous quadratic forms
in these eleven parameters. Row reduction of the second-order
right-hand side yields just two nonzero forms:
\[
\begin{array}{c|cc}
 & \text{first residual} & \text{second residual}\\
\text{factorial seed} & -49d_1^2/36 & -49d_1^2/72\\
\text{Butcher seed} & d_1^2/36 & d_1^2/72
\end{array}
\]
Evaluating the forms on all eleven coordinate vectors and all 55
pairwise sums determines their coefficients exactly. The other
diagonal directions, and the four free tangent directions, have zero
coefficients. The residuals here are those of the reduced linear
system, not individual rooted-tree order defects. This characterization
does not exclude different seven-stage base tableaux.

**Construction.** Leave the first diagonal zero and set the remaining
six equal to $z$. Solve the order equations of the factorial-admissible
seed as simultaneous jets in $\mathbb Z[1/30][z]/(z^{17})$.
At each degree the new strict entries and weights solve the same
first-derivative system. When elimination introduces the unpaid
prime 19, 19-local elimination and the Bézout combination described
above remove it. All 37 equations are verified through degree 16,
so substitution $z=\gamma$ is valid whenever $\gamma^{17}=0$.

To obtain a literal common diagonal, replace only the first physical
stage by $r$ copies (with $\gamma^r=0$). Within those copies use the
common diagonal $\gamma$ and one predecessor coefficient $-\gamma$.
Route every later coefficient and weight of the original first stage
to its last copy. This implements the original zero first row on all
rooted trees: the leaf weight is 1 on every copy, and the weight of
every nonleaf tree on copy $j$ is divisible by $\gamma^j$.
For the latter assertion, the first copy introduces a factor $\gamma$;
each subsequent copy acts on child weights by the difference of
consecutive copies multiplied by $\gamma$. For a leaf child the
difference is zero; for a nonleaf child the two weights are divisible
by $\gamma^{j-1}$ by induction. Thus all nonleaf weights on the last
copy vanish. All other stages already have diagonal $\gamma$ and
are unchanged apart from the redirected first-stage reads. This is
the [stage-copy identity](../moenius-nonreduced-sdirk/README.md)
applied to a single stage rather than to the whole tableau.

The independent replay also checks that the constant term of the
cleared order-seven tall defect is $-10/3$, a unit in the stated
coefficient domain. Reduction modulo any maximal ideal therefore
establishes exact order six.

**Reproduction.** Run `node six-first-diagonal.cjs --obstruction`
for the two seed-specific compatibility calculations. Run
`node six-first-diagonal.cjs | node verify-six-first-diagonal.cjs`
to generate the paid jets and independently check the precursor and
each expanded tableau for $r=2,\ldots,17$. The latter uses a separate
scaled-integer evaluator with its own rooted-tree enumeration; the
generated literal coefficients need not be stored twice. The two
calculations share the same derivative engine. The expanded
$r=2$ witness is not needed for the already sharp seven-stage
square-zero result.

### Cube-zero improvement: eight stages

The order-six upper bound for a prescribed cube-zero common diagonal
can be reduced from nine to eight over every nonzero commutative
unital ring with $6!$ invertible. The unrestricted interval for
$\gamma^3=0$, $\gamma^2\ne0$ is now **7–8**. The square-zero
minimum seven is unaffected.

Duplicate only the first explicit stage of the paid seven-stage
order-six seed. At degree zero redistribute every original tap
into that stage, and its output weight, between the duplicate stages
in proportions $(2,-1)$. The two base stage weight vectors agree.
Prescribe the first-order tap from the second copy into the first
to be $+1$. The first-order linear system is consistent with this
constraint and paid denominators after the 19-local correction.

Redistributing the first-order taps of physical stage four between
the two copies does not change the first-order equations. Under that
one-dimensional redistribution, the full second-order compatibility
vector starts in a single direction. In the fixed elimination order
of the replay, the component tagged `(((()))()())` starts at
$192083/4500$ and has slope $9/50$. Moving by $-192083/810$ annihilates
all the compatibility residuals. The second-order equations then
have a paid solution. A second witness uses the base proportions
$(2/3,1/3)$, the first-order tap $-1$, and the analogous
redistribution $569689/7290$.

Run `node generate-eight-stage-cube-zero.cjs` to construct both
three-coefficient tableaux and `node verify-eight-stage-cube-zero.cjs`
to verify the two literal witnesses independently. The generated
and stored coefficient lists agree exactly. All 37 order equations
hold over $\mathbb Z[1/30][z]/(z^3)$, all eight diagonals are $z$,
and the next cleared tall defect has constant term $-10/3$.
Substituting $z=\gamma$ proves the assertion, including over allowed
positive characteristics. These are exact-arithmetic certificates,
not Lean certificates. The chosen second corrections do not lift
through the next jet degree; this is not an obstruction to other
eight-stage tableaux over fourth-power-zero rings. The seven-stage
problem remains open, and the $r+6$ construction for $4\le r\le17$
is unchanged.
