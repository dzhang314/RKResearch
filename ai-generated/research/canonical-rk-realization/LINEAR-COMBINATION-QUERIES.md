# Exact comparison counts for linear combinations of elementary weights

This counts scalar answers, not the number of individual trees in a
linear combination or the work needed to evaluate them. Both
tableaux are strictly lower triangular of width $n\ge2$ over a field
$K$, with nonzero first subdiagonals. The entire left tableau $(A,\mathbf b)$
is known. One query returns one $K$-linear combination of finitely
many **raw** elementary weights $\mathbf c^T\!\boldsymbol{\Phi}_T(B)$ of the right tableau $(B,\mathbf c)$.
The combination may depend on earlier answers. The aim is deterministic
exact equality on all rooted trees. There is **no order or support cap**
on a query; the number of trees used and the work of evaluating them
are not charged.

The exact worst-case number of queries is
$$
 \begin{cases}
 n & K\text{ finite},\\
 n+1 & K\text{ infinite, not algebraically closed},\\
 n+\binom n2 & K\text{ algebraically closed}.
 \end{cases}
$$
Subtract one throughout if both outputs are consistent. At width one
only the leaf matters. These are written deductions, not Lean certificates.

## Upper bounds

Use zero-based indices, $\mathbf p_i=A^i\mathbf1$, $\mathbf q_i=B^i\mathbf1$.
For a zero left output the $n$ tall reads suffice. Otherwise let $t$
be the last nonzero index of $b$. Compare the tall grades $j>t$:
matching forces $c_j=0$ for $j>t$ by descent. If $t=0$ use only
the remaining leaf. For $t>0$ define the stage polynomials
$$
 \mathbf d_{ih}\coloneqq B^{t-h}(\mathbf q_i\odot \mathbf q_h)-\mathbf p_i(h)\mathbf q_t,\qquad 1\le i\le h\le t .
 \tag{1}
$$
They vanish on rows before $t$, and
$\mathbf d_{ih}(t)=\mathbf q_t(t)(\mathbf q_i(h)-\mathbf p_i(h))$ by the [unit-subdiagonal comparison identity](UNIT-SPINE-READS.md#proof-by-descending-output-index).
Here products and powers with an $\odot$ are entrywise. Vanishing of all these last values is equivalent to equality
of the leading Krylov matrices, hence of the leading stage matrices:
each is $K_* S K_*^{-1}$ with its Krylov matrix $K_*$ and shift $S$.
Then tall agreement gives equality of the outputs on the prefix, and
therefore full agreement. Comparing all $n$ tall and at most
$\binom n2$ single fork reads always works: the common grade-$t$
read is nonzero, so $c_t\ne0$.

The key point is that any polynomial in the $\mathbf d_{ih}$, evaluated
**coordinatewise before applying $\mathbf c^T$**, expands into a finite linear
combination of tree profiles. The constant vector is the leaf, and
multiplication joins trees at their root. Nothing here takes products
of separate output queries.

* If $|K|=Q$, replace just the grade-$t$ tall query by the read of
  $\mathbf q_t\odot\prod_{i,h}^{\odot}(\mathbf1-\mathbf d_{ih}^{\odot(Q-1)})$. Once the upper tall
  tests pass, this returns zero if any $\mathbf d_{ih}(t)\ne0$, and the
  right grade-$t$ tall weight otherwise. Matching the nonzero left
  tall value imposes both conditions at once.
* Over an infinite non-algebraically-closed field use all tall reads,
  then one extra read. Homogenize a nonconstant polynomial with no
  root in $K$ to obtain $H(X,Y)$ vanishing on $K^2$ only at $(0,0)$.
  Combine the $\mathbf d_{ih}$ recursively in pairs by $H$, padding with zeros.
  Read this final profile against $c$. Only row $t$ can contribute,
  so a zero answer is equivalent to all required coordinates vanishing.
  The ordered-field construction below uses lower-order trees than
  squaring these vectors directly.

The orders may be large. Grades add under root joining. The finite-field
construction has order at most
$1+t+(Q-1)t(t+1)(2t+1)/3$, since $\mathbf d_{ih}$ has grade at most $t+i$.
For $\deg H=d$, a balanced fold has order at most
$1+2t d^{\lceil\log_2\binom{t+1}2\rceil}$.

## The ordered-field test needs only order \(3n-2\)

After the tall comparisons, replace the folded expression by the
linear combination represented by the stage vector
$$
 \sum_{1\le i\le h\le t}
 B^{t-h}\bigl[\mathbf q_h\odot
       (\mathbf q_i-\mathbf p_i(h)\mathbf1)^{\odot2}\bigr].
 \tag{2}
$$
For each summand, the contribution to the output is
\(c_t\mathbf q_t(t)(\mathbf q_i(h)-\mathbf p_i(h))^2\).
Entries before \(t\) vanish and the output weights after \(t\) are
zero. The common grade-\(t\) tall weight \(c_t\mathbf q_t(t)\)
is nonzero, so positivity detects whether all the differences
vanish. Each summand expands into a tall tree and trees with two
or three branches at the same vertex, then unary extensions.
The largest order is \(1+t+2i\le 3n-2\).

For \(n\ge3\) this order ceiling is sharp **for the scheme that
first compares all tall weights and then one linear combination**.
In the [diagonal Krylov examples](FIXED-SPINE-LISTS.md),
set \(t=n-1\), the tall weight at grade \(t\) to one, and all other
tall weights to zero apart from the consistent leaf, if needed.
Let only \(\lambda_t=x>0\) and \(\lambda_1=y>0\) vary. At height
\(t\) only the root can contribute a factor \(\lambda_t\).
Its second power needs at least three branches of length \(t\),
hence at least \(3t+1\) vertices. Thus below that order the last
query is \(u(y)x+v(y)\) for polynomials \(u,v\). At the given left
pair, either \(u(y)=0\) and \(x\) may vary, or \(y\) may vary slightly
while solving for \(x\), preserving its positivity. The query
cannot distinguish every right tableau. This does not bound the
tree orders in protocols that choose a different initial list.

## Lower bounds on the all-equal path

Fix $A$ to be the shift and $b=e_{n-1}$. By the weighted-prefix criterion
a right tableau agrees on all trees precisely if it equals this pair.
Fix the queries asked when all replies match; any right input producing
those same answers follows the same path.

Write $s=n$ or $n-1$ for the number of free output coordinates, eliminating
$c_0$ in the consistent case. Fewer than $s$ queries cannot isolate $b$
even at $B=A$, since their answers are affine linear in those coordinates.

Over an infinite field, $s$ queries would require the square coefficient
matrix in the output coordinates to be invertible at $A$. Its determinant
is polynomial in $B$. Vary one first subdiagonal entry of $A$ to another
nonzero value avoiding the finitely many determinant roots. Solving the
affine system produces the same answers at a different $B$, impossible.

Over an algebraically closed field the right parameters range over a
principal open subset of affine space of dimension $D=s+\binom n2$,
inverting the product of first subdiagonal entries. Every fixed query
answer is polynomial. If the answer equations isolate the given point,
their ideal in this finite-type localized polynomial ring has radical
equal to that point's maximal ideal by the
[Nullstellensatz](https://stacks.math.columbia.edu/tag/00FV). Its height
is $D$ (the chain fixing coordinates one at a time survives localization).
[Krull's height theorem](https://stacks.math.columbia.edu/tag/0BBZ)
therefore requires at least $D$ equations.
