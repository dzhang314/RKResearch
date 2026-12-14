# Stage lower bounds from time-dependent linear equations

The [zero-stage bound](DIRK-ZERO-STAGE-ANCHOR.md) needs only the order
conditions for the bushy, tall, palm, and caterpillar trees. In
particular, a lower triangular Runge–Kutta tableau of order at least
256 on the time-dependent homogeneous linear systems described below
requires at least 874 stages. The same conditions also recover the
exact real minimum of 13 stages at order 11. Neither lower bound
uses a nonlinear order condition.

More generally, let $p\ge28$, and suppose that the tableau satisfies
the denominator-cleared conditions through order $p$ for those four
classes. Over any nonzero commutative unital ring,
$$
 s\ge W_0(p)+14,\qquad
 W_0(p)\coloneqq\sum_{\substack{k\ge1\\8k^2-2\le p}}(p+4-8k^2).
 \tag{1}
$$
The [Lean theorem](../lean/RKCert/ReviewedNative/DIRKAnchoredWindowStageBound.lean)
certifies this inequality under word order alone. The existing
full-order declarations are direct specializations of that theorem.
The [replay](AC-WORD-DIRK-874-REPLAY.json) records the word-only typed
bounds at orders 28, 30, and 256, with the earlier 871 and 874 audits
unchanged on Lean 4.34.1 and 4.36.0.

## Proof

The tall condition makes $p!$ a unit. Reduce modulo a maximal
ideal and work over the resulting field, where every integer from
1 to $p$ is invertible. We count independent columns from the stage
equations and independent rows annihilating those columns.

**Forward count.** Put $C\coloneqq\operatorname{diag}(A\mathbf1)$.
Generate pairs from $(\mathbf1,1)$ by applying either $A$ to
the vector and formal integration $J$ from zero to the polynomial,
or $C$ to the vector and multiplication by $x$ to the polynomial.
The grade of a word is its length. Let $V_j$ be the vector
projection of the span of pairs of grade at most $j$, and $D_j$
the vectors paired with the zero polynomial in that span. The word
conditions say that on every such pair $(\mathbf v,f)$ through
grade $p-1$, $\mathbf b^{\mathsf T}\!\mathbf v=\int_0^1 f(x)\,dx$.

If $A$ has a zero row, the corresponding coordinate of every
vector in a pair is $f(0)$. If a polynomial $f$ of degree at most
$d$ has $f(C)\mathbf1\in D_j$, then $f(0)=0$ and $(\mathbf0,f)$
belongs to the span at grade $max(j,d)$. For $d>0$, write
$f(x)=xg(x)$. Multiplying by $x^i$ for $0\le i<d$ gives a
square shifted Cauchy system for the coefficients of $g$, with
entries $1/(i+\ell+2)$. The conditions $j+d\le p$ and $2d\le p$
pay for those moments and make the system invertible. For $d=0$,
$f(0)=0$ already suffices.

Apply the
[chronological rank argument](moenius-asymptotic-lower-refinement/README.md#proof)
to these word profiles. Its matrix estimate on $d+1$ independent
evaluation columns is
$d+1\le(2g+3)(2g+1)$, where $g\coloneqq\dim D_{j+1}-\dim D_j$.
The multiplication and integration errors lie in the next defect
space, because the paired words extend by one letter; this argument
only needs $d\le j+1$. With $d_k\coloneqq4k^2-1$, we get
$g\ge k$ whenever $d_k-1\le j\le p-d_k$ and $2d_k\le p$.

Stop at grade $H\coloneqq p-14$. As in the
[zero-stage layer count](DIRK-ZERO-STAGE-ANCHOR.md#2-count-the-forward-and-backward-directions),
the first layer loses 12 steps, the higher layers lose none, and
all contributing steps start at $j\ge2$. Thus
$\dim D_H\ge\dim D_2+W_0(p)-12$. Degree-14 polynomials supply
another 15 independent columns modulo $D_H$, within $V_H$.

**Backward count.** For $k\ge0$, use the column vectors
$$
 \mathbf r_k\coloneqq(k+1)A^{\mathsf T}(I-C)^k\mathbf b
                       -(I-C)^{k+1}\mathbf b.
 \tag{2}
$$
A paired word of grade at most $j$ satisfies
$$
 \mathbf r_k^{\mathsf T}\!\mathbf v
 = (k+1)\int_0^1(1-x)^k Jf(x)\,dx
   -\int_0^1(1-x)^{k+1} f(x)\,dx
 =0\qquad (j+k+2\le p).
 \tag{3}
$$
The last equality is formal integration by parts; $Jf(0)=0$
and the factor $(1-x)^{k+1}$ vanishes at 1. Define the increasing
sequence of subspaces by
$$
 \begin{aligned}
 R_0&\coloneqq\operatorname{span}\{\mathbf r_0\},\\
 R_{n+1}&\coloneqq R_n+A^{\mathsf T}R_n+(I-C)R_n
             +\operatorname{span}\{\mathbf r_0,\ldots,\mathbf r_{n+1}\}.
 \end{aligned}
 \tag{4}
$$
Since $A$ and $I-C$ send $V_j$ into $V_{j+1}$, $3$ gives
$R_n\subseteq V_j^\perp$ whenever $j+n+2\le p$.

For $n\ge1$, if $R_n=R_{n+1}$, then $R_n$ is invariant under
both operations in $4$ and contains $\mathbf r_1,\mathbf r_2$.
The [two-seed matrix lemma](../lean/RKCert/ReviewedNative/DIRKSeedReduction.lean)
uses only lower triangularity and this invariance to put
$(I-C)\mathbf b$ in $R_n$. But the first two bush conditions
give $\mathbf b^{\mathsf T}\!(I-C)\mathbf1=1/2$, so this is impossible
whenever $n+2\le p$. Hence $R_{12}$ has dimension at least
$11+\dim R_1$ and annihilates $V_H$. Adding the two counts gives
$$
 s\ge W_0(p)+14+\dim D_2+\dim R_1
 \tag{5}
$$
for a tableau with a zero row.

**Remove the zero-row assumption.** The vector
$2A^2\mathbf1-C^2\mathbf1$ is in $D_2$, since its paired
polynomial is zero. If it vanishes, its first component
$a_{11}^2$ vanishes, so the first row is zero. Otherwise append
an isolated zero stage with zero weight. The word conditions
are unchanged, and the existing nonzero defect direction pays
for the added stage in $5$. Each $\mathbf r_k$ is extended by
zero and its generated space keeps the same dimension. This
proves $1$, including $p=28$, for which the three counts are
$12+15+11=38$.

In either case, equality in $1$ over a field forces $R_1=0$.
Let $t$ be the last index with $b_t\ne0$, and write $c_t$
for the corresponding diagonal entry of $C$. The $t$-th
entries of $\mathbf r_0=\mathbf r_1=0$ give
$a_{tt}=1-c_t$ and $(1-c_t)^2=0$, hence $c_t=1$ and
$a_{tt}=0$. Over rings this terminal conclusion applies to
each residue-field image, with its own last nonzero weight.

## Fewer conditions at the top order

The same stage inequality (1) needs only all the word conditions
through order $p-1$ and the order-$p$ words whose outermost two
letters are $C$. This refinement is a written proof. It keeps
five eighths of the distinct word conditions through order $p$.
The tall condition at order $p-1$ makes $(p-1)!$ invertible,
and the bushy condition at order $p$ makes $p$ invertible.
Thus $p!$ is still a unit before reducing to a residue field.

The forward count uses the same moments. At the cutoff
$H=p-14$, the degree-14 separation uses $\mathbf b^{\mathsf T}\!C^i$
for $i\le13$, so its only order-$p$ moment starts with at least
13 clock letters. At an earlier window $j\le H-1$, an order-$p$
moment must either have $j+d=p$ or $2d=p$. In the first case
$d-1\ge14$, and in the second $d-1\ge13$. The other moments
have order at most $p-1$.

For the reverse count, use
$$
 S_0\coloneqq\{0\},\qquad
 S_{n+1}\coloneqq S_n+A^{\mathsf T}S_n+(I-C)S_n
                        +\operatorname{span}\{\mathbf r_1,\mathbf r_2\}.
 \tag{5a}
$$
A generator of $S_{11}$ pairs with $V_H$ by applying at most ten
operations $A$ or $I-C$ before pairing with a seed. At the
highest possible order, only $\mathbf r_2$ contributes. Expanding
that seed, the only leading scalar expressions start with $C^2A$
or $C^3$, both among the allowed top-order words. All remaining
moments have lower order. Thus integration by parts still gives
$S_{11}\subseteq V_H^\perp$ using the stated smaller family.

If $S_n=S_{n+1}$ at any $n<11$, the space is invariant under
both operations and contains both seeds. The same two-seed lemma
puts $(I-C)\mathbf b$ in it, but its pairing with $\mathbf1\in V_H$
is $1/2$. This contradiction gives $\dim S_{11}\ge11$.
The forward count and isolated-stage refund now give (1).
At $p=28$ the first-layer windows $j=2,\ldots,13$ give 12
increments, the degree-14 window adds 15, and the reverse
count adds 11, giving 38. This reduced proof does not assert
the equality-case conclusion involving $R_1$.

In the distinct word representation the rightmost letter is fixed
to $C$. At order $p$, fixing the two outer letters to $C$ leaves
$2^{p-4}$ conditions. The full set below order $p$ has $2^{p-2}$
conditions, including the leaf, so the retained total is
$2^{p-2}+2^{p-4}$ out of $2^{p-1}$.

## The same word conditions suffice at order 11

The [Lean theorem for word order](../lean/RKCert/ReviewedNative/ACWordDIRKUniform.lean)
proves $s\ge p+\lfloor(p-1)/2\rfloor-3$ for every $p\ge5$ over
any nonzero commutative unital ring. At order 11 this is 13 stages,
and the [full-order 13-stage real construction](../lean/RKCert/ReviewedNative/DIRK11RealMinimum.lean)
also attains the minimum on the linear tests. The new theorem shares
the moment-separation and rank arguments with the
[full-order version](../lean/RKCert/ReviewedNative/DIRKUniform.lean).
See the [replay receipt](AC-WORD-DIRK-UNIFORM-REPLAY.json) for the
exact source and Lean versions checked.

For this proof, work over the same residue field and take
$$
 q\coloneqq\left\lfloor\frac{p-1}{2}\right\rfloor,\qquad
 n\coloneqq p-q-2,\qquad
 \mathbf c\coloneqq A\mathbf1 .
 \tag{6}
$$
The same moment separation, now with the ordinary Hilbert matrix
and no zero row assumption, splits $V_q$ into $D_q$ and the
$q+1$ clock polynomial directions. The moments are paid by
$2q+1\le p$.

The forward defect dimension grows by at least one at every
step $2\le j<q$. Indeed a plateau would make $D_j$ invariant
under both $A$ and $C$ and put both $2A\mathbf c-C\mathbf c$
and $3AC\mathbf c-C^2\mathbf c$ in $D_j$: the first belongs to
$D_2$, the second to $D_3\subseteq D_{j+1}$. The forward
[two-seed lemma](../lean/RKCert/ReviewedNative/DIRKSeedReduction.lean)
would then put $\mathbf c$ in $D_j$, contradicting
$\mathbf b^{\mathsf T}\!\mathbf c=1/2$. This supplies
$\dim D_q\ge q-2+\dim D_2$. The reverse argument above gives
$\dim R_n\ge n-1+\dim R_1$, and $R_n$ annihilates $V_q$.
We need one more dimension than the resulting $2q+n-2$;
either of the initial defect spaces supplies it if nonzero.

If both are zero, the first row is zero, and at the last index
$t$ with $b_t\ne0$ we have $c_t=1$, $a_{tt}=0$ by the
same two terminal equations as above. Every seed in (2) vanishes
at and after $t$; both reverse operations preserve this
support restriction. Thus $R_n$ also annihilates $\mathbf e_t$.
It remains to show that $\mathbf e_t\notin V_q$.

Otherwise choose a paired profile $(\mathbf e_t,f)$ of grade
at most $q$. The first coordinate gives $f(0)=0$, since $c_1=0$
and $t\ne1$. Write $f(x)=xg(x)$. Applying $C^i$ to the vector
and multiplying the polynomial by $x^i$ gives
$\int_0^1x^{i+1}g(x)\,dx=b_t$ for $0\le i\le q$, by
$c_t=1$ and $2q+1\le p$. Subtract the moment at $i+1$ from
the moment at zero, and divide by $i+1$. For $0\le i<q$
this gives
$$
 \sum_{\ell=0}^{q-1}\frac{g_\ell/(\ell+2)}{i+\ell+3}=0,
 \tag{7}
$$
where $g_\ell$ are the coefficients of $g$.
This is the [shifted constant-moment argument](../lean/RKCert/ReviewedNative/EndpointCauchy.lean)
used in the full-order proof. The matrix is invertible with the
same moment budget, so $g=0$, contradicting the nonzero $b_t$.
Adding $\mathbf e_t$ supplies the missing direction and
gives $s\ge2q+n-1=p+q-3$.

## Strict triangularity gives the ERK bound

The same word conditions imply $s\ge\lceil3p/2\rceil-2$ for
an explicit tableau when $p\ge5$, over any nonzero commutative
unital ring. The [five-stage argument](../lower-bounds/erk-weighted-five-stage-barrier.md#linear-test-problems-suffice)
is a more elementary way to get $p+1$ under the same assumptions.

As above, work over a residue field. Strict triangularity gives
a zero first row, so for $q\coloneqq\lfloor p/2\rfloor$, the
anchored separation gives $q+1$ clock directions in $V_q$
modulo $D_q$. Unlike the DIRK proof, a forward plateau
$D_j=D_{j+1}$ at $1\le j<q$ needs only the quadratic
defect in $D_{j+1}$ to force $\mathbf c\in D_j$:
the [one-seed matrix lemma](../lean/RKCert/ReviewedNative/CausalStage.lean)
uses strict triangularity. Thus $\dim D_q\ge q-1$.

For the reverse count, let $S_0\coloneqq\operatorname{span}\{\mathbf r_0\}$
and set
$$
 S_{n+1}\coloneqq S_n+A^{\mathsf T}S_n+(I-C)S_n
                   +\operatorname{span}\{\mathbf r_1\}.
 \tag{8}
$$
The integration-by-parts budget in (3) shows that $S_n$
annihilates $V_j$ when $j+n+2\le p$. A plateau now traps
$\mathbf r_1$ even from level zero. Applying the same one-seed
lemma in reverse stage order forces $(I-C)\mathbf b$ into
$S_n$, impossible on $\mathbf1$. Consequently
$\dim S_n\ge n+\dim S_0$ for $n\le p-2$.

Take $n\coloneqq p-q-2$, so the forward and reverse counts add:
$s\ge2q+n+\dim S_0$. At even order this is $3q-2$, plus
any initial reverse rank. At odd order we need $3q$, so if
$S_0=0$ we need one more direction. The last nonzero weight
again has $c_t=1$, this time immediately from
$\mathbf r_0=0$ and strict triangularity. The reverse
subspace vanishes at and after $t$; the same shifted
constant-moment calculation (7) shows that
$\mathbf e_t\notin V_q$, paying for the final direction.

This uses the same rank argument as the
[full-order Lean theorem](../lean/RKCert/ReviewedNative/ERKUniform.lean),
without assuming the nonlinear order conditions.

## Invertible diagonals give the sharp order-nine SDIRK bound

A lower triangular tableau with every diagonal entry nonzero
over a field needs at least 13 stages from the order-nine word
conditions alone. In particular, the
[existing real 13-stage strict SDIRK tableau](../lean/RKCert/ReviewedNative/SDIRKNineSharp.lean)
attains the minimum even when only these linear tests are imposed.

The lower bound uses the same pairing, but now a single
matrix supplies the independent directions. Set
$$
 K\coloneqq CA-AC-A^2 .
 \tag{9}
$$
It is lower triangular with diagonal entries $-a_{ii}^2$, so
it is invertible. In the scalar model, $xJf-J(xf)-J^2f=0$
by formal integration by parts. Thus $KV_j$ consists of
defects in $D_{j+2}$ and is annihilated by
$\mathbf b^{\mathsf T}\!C^i$ when $i+j+3\le9$.

For $d\le j+2$ and $d+j+3\le9$, the same $d+1$ probes
for $0\le i\le d$ separate the clock columns
$\mathbf1,C\mathbf1,\ldots,C^d\mathbf1$ from $KV_j$:
the matrix is the invertible Hilbert matrix with entries
$1/(i+\ell+1)$. Thus $\dim V_{j+2}\ge\dim V_j+d+1$.
Starting with $\dim V_0=1$, use $d=2,4,2,0$ at
$j=0,2,4,6$, respectively. The total is $1+3+5+3+1=13$.
Over a nonzero commutative unital ring this argument requires
a unit in each diagonal position, so nonzero diagonals survive
the passage to a residue field. The
[Lean word-only lower-bound theorem](../lean/RKCert/ReviewedNative/NonsingularACWordStageFloor.lean)
shares the commutator identity with the full-order proof. It also
gives ten stages at word order eight. The [typed replay](NONSINGULAR-AC-WORD-STAGE-FLOOR-REPLAY.json)
checks these two bounds under unit diagonal entries over nonzero
commutative unital rings; no real upper construction is needed for
the lower-bound theorem.

Linear tests do not always recover the full-order minimum. At
order six, an [exact strict SDIRK tableau](sdirk6-linear-order-witness/README.md)
achieves linear order six in six stages but fails the nonlinear
order-five condition. The linear-test minimum is six; the full
rooted-order minimum is seven.

Adding one degree of nonlinearity gives a different simplification:
[quadratic tests already force eleven ERK stages at order eight](ERK8-QUADRATIC-TEST-BOUND.md).
At ten stages, the shared moment ranks leave no room for quadratic
defects outside the word span, which makes the cubic tests redundant.

## Which ODEs detect the conditions?

For nonnegative integers $a_0,\ldots,a_k$, use the chain
$y_i'=t^{a_i}y_{i+1}$ for $0\le i\le k$, with
$y_{k+1}'=0$, starting at $t=0$ with only $y_{k+1}=1$.
Successive integration gives a single monomial in the first exact
component. The RK stage equations can also be evaluated component
by component, even for an implicit tableau. In the first component,
the coefficient of $h^{k+1+\sum_i a_i}$ is
$\mathbf b^{\mathsf T}\!C^{a_0}A C^{a_1}\cdots A C^{a_k}\mathbf1$.
The exact coefficient is its paired iterated integral. Every word
appears this way, so one-step order at $t=0$ on these systems
gives all the required conditions over the reals.

The [fixed-dimension refinement](RK-LINEAR-TEST-DIMENSION.md)
uses matrix polynomial identities to reduce the test dimension.
Two affine variables suffice through order eight and 79 suffice
through order 256 (80 for homogeneous tests after adjoining a
constant state). This is a written implication between test
classes, not a proof these dimensions are necessary for the
stage bounds.
