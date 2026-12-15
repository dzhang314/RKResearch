# A quadratic number of reads for unit-subdiagonal ERKs over domains

Consider strictly lower triangular matrices $A,B$ of widths $m\ge n\ge1$
over a commutative unital ring. Both first subdiagonals consist of units.
Let $\mathbf b,\mathbf c$ be the output weight vectors. Use zero-based indices and raw elementary
weights. **Over a domain, $m+\binom n2$ comparisons suffice to decide
equality on every rooted tree.** The list can depend on the left output
alone. The same rule works over rings, paying once per strict decrease
of a common annihilator.

The tall-tree vectors are
$$
 \mathbf p_i\coloneqq A^i\mathbf1,\qquad
 \mathbf q_i\coloneqq B^i\mathbf1 .
 \tag{1}
$$
First compare the $m$ tall
reads of grades $0,\ldots,m-1$ (order is grade plus one). For $1\le t<n$
put
$$
 J_t\coloneqq\{x:b_u x=0\text{ for all }t\le u<n\},\qquad J_n\coloneqq R.
 \tag{2}
$$
Only when $J_t\ne J_{t+1}$, compare the following additional reads:
$$
 \mathbf b^T\! A^{t-h}(\mathbf p_i\odot \mathbf p_h)
 \quad\text{against}\quad \mathbf c^T\! B^{t-h}(\mathbf q_i\odot \mathbf q_h),
 \qquad 1\le i\le h\le t .
 \tag{3}
$$
These are rooted sums of two tall trees, followed by unary extensions.
Their orders $1+t+i$ are at most $2n-1$; in particular the diagonal
cases $i=h$ are included. Each paid level costs $\binom{t+1}2$ reads.
In a domain the only possible paid level is the last nonzero common-prefix
index of $b$. Modulo $N\ge2$, pay when $\gcd(N,b_t,\ldots,b_{n-1})$
drops, at most the number of prime factors of $N$ counted with multiplicity.
Without any annihilator decisions, pay every level: the fixed list has
$m+\binom{n+1}3$ reads. Longer extensions of these forks vanish on both
equal-width prefixes by strict triangularity.

The [Lean theorem](../../lean/audit/unit-spine/README.md) certifies
this implication over commutative rings on both supported pins.

## Proof by descending output index

The vector $\mathbf p_h$ vanishes below index $h$, and $\mathbf p_h(h)$ is a unit:
it is the product along the first subdiagonal. The same holds for $\mathbf q_h$.
Thus tall grades $m-1,\ldots,n$ successively force $b_t=0$ for $t\ge n$.
Restrict $A,b$ to their first $n$ rows; triangularity preserves all these
stage profiles.

We prove by descending $t=n-1,\ldots,0$ that
$$
 b_t=c_t,\qquad b_t A_{kj}=b_t B_{kj}\quad(j<k\le t).
 \tag{4}
$$
The weighted matrix equality alone implies
$b_t\boldsymbol{\Phi}_T(A)_k=b_t\boldsymbol{\Phi}_T(B)_k$ for all $k\le t$ and trees $T$.
Indeed, equality after multiplication by a fixed scalar is preserved
by sums and products, moving the scalar between the factors. Induct
using elementary-weight recursion and triangularity. This also shows
that (4) suffices for full agreement.

Consequently all rows $u>t$ already contribute equally and may be
cancelled. The tall grade $t$ leaves
$L=b_t \mathbf p_t(t)=c_t \mathbf q_t(t)$. In (3) rows with index less than $t$ vanish, and at row
$t$ only coordinate $h$ can contribute: coordinates with index less than $h$ are killed by
$\mathbf p_h$ and higher ones cannot travel $t-h$ steps. Hence
$$
 [A^{t-h}(\mathbf p_i\odot \mathbf p_h)]_t=\mathbf p_i(h)[A^{t-h}\mathbf p_h]_t=\mathbf p_i(h)\mathbf p_t(t).
$$
This also holds for $B$. At a paid level we therefore have
$L \mathbf p_i(h)=L \mathbf q_i(h)$, and cancelling the **unit** $\mathbf p_t(t)$ gives
$b_t \mathbf p_i(h)=b_t \mathbf q_i(h)$. At an unpaid level the same differences
belong to $J_{t+1}=J_t$ by induction. The equality is automatic for
$i=0$ and $i>h$, so it holds for every $h\le t$ and every $i$.

Taking $i=h=t$ and using the tall read gives $b_t=c_t$ by cancellation
of $\mathbf q_t(t)$. For each $k\le t$, compare the weighted $(i+1)$st tall
column at row $k$, replacing $b_t \mathbf q_i$ by $b_t \mathbf p_i$ on the prefix:
$$
 \sum_{j<k} b_t(A_{kj}-B_{kj})\mathbf p_i(j)=0 .
$$
Descend through $i=k-1,\ldots,0$. Entries with $j<i$ vanish, entries
with $j>i$ have already been cleared, and $\mathbf p_i(i)$ is a unit.
This proves (4). Conversely, full agreement includes all listed tests.

The [optimal fixed-list theorem](FIXED-SPINE-LISTS.md) gives the exact
number and maximum order for each coefficient ring when the list must
be chosen without seeing the tableau.
A [separate comparison model](LINEAR-COMBINATION-QUERIES.md) counts
one scalar linear combination of elementary weights as one query;
its bounds do not count the trees in that combination.
For a local ring, a [tail-generator test](LOCAL-SPINE-UPPER.md) can
use fewer forks than the annihilator rule. Over prime-power residue
rings it restores the quadratic worst-case test count.

## Exact coordinates and optimality at fixed active width

Set $m=n$, $t=n-1$ and suppose the final output weight is a unit.
Let $\alpha_j=\mathbf b^T\!\mathbf p_j$ for $0\le j\le t$ and let $\beta_{ih}$ be
the left reads in (3) at this single level. They are **free coordinates**
subject only to $\alpha_t$ and every $\beta_{ii}$ being units. Indeed
$\beta_{ih}=\alpha_t \mathbf p_i(h)$ by the row-$t$ identity. Reconstruct the
lower triangular $K=[\mathbf p_0,\ldots,\mathbf p_t]$ by setting its first column to
ones and $K_{hi}=\beta_{ih}/\alpha_t$ for $1\le i\le h\le t$.
With $S$ the subdiagonal shift, necessarily
$$
 A=K S K^{-1},\qquad \mathbf b^T=\boldsymbol\alpha^T K^{-1}.
$$
Conversely $K$ has unit diagonal entries, so these formulas make sense.
The first subdiagonal entries of $A$ are ratios of consecutive diagonal
entries of $K$, and $b_t=\alpha_t/K_{tt}$ is a unit. Since
$A^j\mathbf1=K e_j$, all prescribed reads are realized.

Over $\mathbb R$ or $\mathbb C$, at width $n$ with final weight nonzero,
the minimum size of a **fixed list of scalar tree reads** is therefore
$D=n+\binom n2$. For a lower bound the parameter set is nonempty open
in dimension $D$ over the field. Any separating list must be injective
there, by reconstruction, and is continuous. Restrict to a closed ball
inside the parameter set: compactness makes the restriction an embedding.
With fewer than $D$ entries, pad with zeros and apply to the interior
[invariance of domain, Hatcher,
Theorem 2B.3](https://pi.math.cornell.edu/~hatcher/AT/AT..pdf#page=181)
(realify both sides over $\mathbb C$): an open image cannot lie in a
proper coordinate subspace. For consistent outputs omit the constant
leaf read $\alpha_0=1$; the same argument in that hyperplane gives
exactly $D-1$ reads. This fixed-list optimum concerns the stated
active-width class, not unknown trailing zero weights.

The [exact replay](check_spine_reads.py) checks the fixed and adaptive
tests against (4) on all 1,086,608 ordered pairs modulo four with
$1\le n\le m\le3$, and the coordinate bijection on all 110,592
admissible tuples at width three modulo twelve.
