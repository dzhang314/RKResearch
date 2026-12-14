# Optimal fixed tree tests at every width and coefficient ring

Fix **any nonzero commutative unital ring** $R$. For widths $m\ge n\ge1$
with unit first subdiagonals, the minimum number of individual raw
rooted-tree comparisons, chosen before seeing either tableau, is
$$
 m+\binom n3+\epsilon_R\binom n2,\qquad
 \epsilon_R=\begin{cases}
  1&\text{if some unit differs from one},\\
  0&\text{otherwise}.
 \end{cases}
$$
Subtract one for consistent outputs. Thus the fixed count is
$m+\binom{n+1}3$ over every field except $\mathbb F_2$, including
all finite fields of cardinality greater than two; it is
$m+\binom n3$ over $\mathbb F_2$. This does not lower-bound
data-dependent lists or comparisons of linear combinations.

For the upper bound take all tall reads and every level of the [fork test](UNIT-SPINE-READS.md#proof-by-descending-output-index).
If the only unit is one, $p_h(h)=q_h(h)=1$, so the diagonal
$i=h$ steps of the descending proof require no tests. For consistent
outputs the leaf read is known.

**Witness coordinates.** At width $d$, choose a lower triangular $K$
with first column $\mathbf1$ and unit diagonal entries. Write $v_j=Ke_j$
for $0\le j<d$ and choose any tall reads $\alpha_j$. Use
$A=K S_d K^{-1}$ and $b^T=\alpha^T K^{-1}$, where $S_d$ is the
subdiagonal shift. Thus $A v_j=v_{j+1}$ with $v_d=0$, and
$b^T v_j=\alpha_j$. In each pair below use the prescribed construction
at widths $m,n$ respectively. Setting $\alpha_0=1$ enforces consistency
and affects only the leaf in these examples.

The height of a tree is its longest root-to-leaf edge count, not its
order (vertex count). Fork $(t,h,i)$ in the direct proof has height $t$ and order
$1+t+i$. At a vertex
$v$, let $L(v)$ be the **set** of the child subtree heights plus one:
each child $w$ contributes $1+\operatorname{height}(T_w)$. A tree is
*balanced* if every $L(v)$ has size at most one. Let
$\mathcal D(T)=\{L(v):|L(v)|\ge2\}$.

**Balanced tests.** Start with $v_j=\lambda_j e_j$ for $1\le j<d$,
where every $\lambda_j$ is a unit. Trees of height at least $d$ vanish.
At height $s<d$ an unbalanced tree vanishes, and a balanced one has
profile a monomial in the $\lambda_j$ times $v_s$. Indeed extension
increments the column index; different positive-index columns multiply
to zero, while $v_j^{\odot k}=\lambda_j^{k-1}v_j$ for $k\ge1$.
The leaf has profile $v_0=\mathbf1$. These rules give the exact read
for any balanced tree of height $s<d$:
$$
 \alpha_s\prod_{v\text{ internal}}
       \lambda_{\operatorname{height}(T_v)}^{\,\#\operatorname{children}(v)-1}.
$$
Here $\alpha_s$ is arbitrary, not necessarily a unit. The height
cutoff follows by induction from $A v_{d-1}=0$.

Even when the only unit is one, at least one balanced test per height
$0\le t<m$ is necessary:
set all $\lambda_j=1$ and all reads to zero except $\alpha_t=1$ on
the left. Exactly the balanced height-$t$ trees distinguish these
outputs. This includes $n\le t<m$ since the right output is zero.
For consistency use the same construction for $t>0$ with the leaf
read one on both sides, omitting the $t=0$ requirement.

When $\epsilon_R=1$ and $1\le t<n$, at least **$t+1$** balanced
height-$t$ tests are necessary. Allow $\alpha_t=\rho$ on each side,
with $\rho,\lambda_1,\ldots,\lambda_t$ arbitrary units; all other
reads are zero apart from the common leaf choice.
Only balanced height-$t$ trees can distinguish the two assignments,
and each reads a single monomial in these $t+1$ variables. Fewer than
$t+1$ exponent rows have a nonzero primitive integer null vector $z$
(clear denominators and divide by the gcd). Compare all ones with the
tuple of powers $u^{z_j}$ of any unit $u\ne1$. All selected monomials
agree. Not all powers equal one by Bézout, and the tall grade $t$
and diagonal forks $(t,h,h)$ read $\rho$ and $\rho\lambda_h$, so the
full series differ.

**Unbalanced tests.** For each $1\le i<h\le t<n$ take all
$\lambda_j=1$ and the same tall reads on the common prefix:
$\alpha_t=1$, all others zero except the optional common leaf one.
Replace only the right column $v_i$ by $e_i+e_h$.
All positive-index columns remain idempotent. The only nonzero
product of two distinct such columns is $v_i\odot v_h=v_h$.
Consequently a tree of height $s<n$ on the right evaluates to $v_s$
if $\mathcal D(T)\subseteq\{\{i,h\}\}$, and to zero otherwise:
at each vertex extension increases every child index by one, and a
surviving product returns the column of the largest index. This
includes $i=1$, when one child may be a leaf.
The two outputs therefore differ **exactly** for trees of height $t$
with $\mathcal D(T)=\{\{i,h\}\}$. Fork $(t,h,i)$ in the direct proof is one such
tree. These signatures are disjoint for the $\binom n3$ triples and
disjoint from all balanced tests.

Adding these necessary counts proves the formula, also when $m=n$
or $n=1$. The [finite check](check_spine_lists.py) verifies the
profiles on all 486 literal trees through order nine, at widths one
through five modulo $2,3,4,12$.

## Order and minimum total vertex cost

The listed tests (omitting the leaf for consistency) can be
matched injectively to tests of **the same
height and at least the same order** in any valid fixed list.
At height $t$ a longest path uses $t+1$ vertices. A mismatch
$\{i,h\}$ requires at least $i$ more: if its vertex is on the path,
the shorter branch is off it; if not, the whole vertex and its two
branches are off it. Equality forces exactly fork $(t,h,i)$ from the direct proof.

When $\epsilon_R=1$ and $1\le k\le t<n$, fix $\rho=1$ and vary only
$\lambda_k,\ldots,\lambda_t$. The primitive-null-vector argument now
requires at least $t-k+1$ balanced tests of height $t$ involving a
variable from this range. Each branches at height $h\ge k$, so the
same path argument costs at least $h$ extra vertices. Thus the
$t+1$ largest balanced orders at height $t$, sorted increasingly, dominate
$t+1,t+2,\ldots,2t+1$. Under equality the test of order $t+1+k$
must involve a variable from that range: only $t-k$ tests are larger.
It is therefore exactly fork $(t,k,k)$. The minimum order $t+1$
itself forces the tall tree. For $\epsilon_R=0$ or $t\ge n$ only
this last balanced requirement applies.

Consequently the sharp maximum order is $\max(m,2n-2+\epsilon_R)$
(apart from the empty consistent list at $m=n=1$). The minimum
**sum of orders** is
$$
 \binom{m+1}2+4\binom{n+1}4+3\epsilon_R\binom{n+1}3,
$$
minus one for consistency. Indeed the unequal and equal forks at
height $t$ sum to $4\binom{t+1}3$ and $3\binom{t+1}2$ vertices
respectively. Equality in total cost leaves no extra tests or
slack in the matching, so the minimizing list is unique up to
permuting tests and children.

In this class, affine-in-state tests suffice exactly when $n\le2$ if
$\epsilon_R=1$, or $n\le3$ if $\epsilon_R=0$. At those widths all
required forks contain a leaf branch. Outside them, the respective
sharpness examples require two nonleaf children at a vertex, so they
agree on all affine tree weights at every order.

## How much does adaptivity help?

Over a domain at equal widths, even knowing the left tableau, the
exact adaptive worst case for **individual** tree queries is
$n+\binom{n-1}2+\epsilon_R(n-1)$, minus one for consistency. The
one-level rule in the direct proof gives the upper bound, omitting
diagonal forks when $\epsilon_R=0$. For the lower bound fix the left
coordinates at all $\lambda_j=1$, with $\alpha_{n-1}=1$ and all
lower $\alpha_j=0$ except the leaf in the consistent case. On the
path of equal answers, varying a lower $\alpha_j$ requires one
balanced test at that height. At height $n-1$, the same exponent
and off-diagonal perturbations used above force the full
single-level count. Each perturbation changes only the right
tableau and passes every query on the equal-answer path unless
the required test is present.

## Even a known left tableau can require the cubic count over a finite local ring

At equal widths $n$, the worst case over rings still needs
$N=n+\binom{n+1}3$ queries, or $N-1$ for consistent outputs, even
if the entire left tableau is given and one chooses the next right
tree read from all earlier answers. In fact a query may return any
one ring-linear combination of finitely many right tree weights.

Over $\mathbb F_2$ take the algebra with basis $1,u_1,\ldots,u_{n-1},\sigma$,
products $u_r u_s=\delta_{rs}\sigma$ and $\sigma\mathfrak m=0$ for
$\mathfrak m=\langle u_1,\ldots,u_{n-1},\sigma\rangle$. All triple
products in $\mathfrak m$ vanish, giving associativity. This is local:
elements outside $\mathfrak m$ are units and those inside are nilpotent.

Freeze $A$ to the subdiagonal shift and $b_t=u_t$ for $t>0$, with
$b_0=0$. On the right take $c=b+\sigma z$ and strictly lower $B$ with
$$
 B_{hj}=A_{hj}+\sum_{r=h}^{n-1}x_{rhj}u_r\qquad(0\le j<h<n).
$$
The $z_t,x_{rhj}$ are $N$ independent bits; all subdiagonal units
persist. For consistent outputs set $b_0=1-\sum_{t>0}u_t$ instead
and impose $\sum_t z_t=0$.

Every query difference is $\sigma$ times a binary linear form. Indeed
the stage profiles are polynomial in the matrix entries, and the
weights $b_t$ for $t>0$ kill all terms with two or more perturbations.
Row zero is unchanged, and $\sigma$ kills every perturbation.
Conversely full equality forces $z=0$ and, by the weighted-prefix
criterion, $0=b_r(B_{hj}-A_{hj})=\sigma x_{rhj}$ for every $r\ge h$.

Follow the queries on the identical-tableau input. Fewer than the
stated number leave a nonzero bit vector satisfying all the resulting
homogeneous equations. That unequal input gives the very same answers,
so the strategy cannot decide equality.
