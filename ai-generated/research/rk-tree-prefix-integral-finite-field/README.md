# Prescribed Runge–Kutta weights over integers and finite fields

At order three the elementary weight of the bush and that of the
two-vertex chain must have the same parity over the integers: their
stage values differ by \(x^2-x\). This is not just an isolated
obstruction. There is a complete finite list of independent congruences
over the integers and over every integer residue ring. Over a finite
field, there is a different complete test: reduce repeated identical
children using \(x^q=x\).

These are extensions of the [tree–stump existence theorem](../rk-tree-stump-existence/README.md).
They concern **prescribed elementary weights**, not ordinary order
barriers. The proofs below are written arguments with exact arithmetic
checks, not Lean certificates.

## 1. The integer congruences

Fix an order cutoff \(p\). Let \(f(t)\) be the prescribed elementary
weight of each rooted tree through order \(p\), extended linearly.
Use rooted sum \(\#\) as multiplication of formal tree combinations,
with the one-vertex tree as unit, and write \([v]\) for the linear
extension of the tree-extension operation. Denote the usual tree
symmetry factor by \(\sigma(t)\). For a tree with \(m_u\) copies of
the child \(u\), define
\[ P_t\coloneqq \mathop{\prod\nolimits^\#}_{u}\mathop{\prod\nolimits^\#}_{j=0}^{m_u-1}([P_u]-j\,\sigma(u)\,\bullet). \tag{1} \]
The empty product is \(\bullet\). Each \(P_t\) is \(t\) plus an integral
combination of smaller trees, so these combinations form an integral
basis of the prefix.

**Theorem.** Over \(R=\mathbb Z\) or \(R=\mathbb Z/m\), a prefix \(f\)
is realized by some RK tableau if and only if
\[ f(P_t)\in \sigma(t)R \qquad (|t|\le p). \tag{2} \]
One fixed integer explicit tableau realizes every admissible prefix by
varying only its output weights (its stage matrix is reduced modulo
\(m\) in the second case). Over \(\mathbb Z/m\), (2) is the usual
divisibility test by \(\gcd(m,\sigma(t))\).

**Necessity.** Over the rationals, the symmetry recursion
\(\sigma(t)=\prod_u m_u!\,\sigma(u)^{m_u}\) gives
\[ B_t\coloneqq P_t/\sigma(t)=\prod\nolimits_u^\#\binom{[B_u]}{m_u}. \tag{3} \]
For an integer tableau, all the \(B_t\) have integer stage values by
induction. An extension applies an integer matrix; each entry of a
binomial polynomial at an integer, including a negative integer, is
integral. This proves (2). A tableau over \(\mathbb Z/m\) lifts
entrywise to an integer tableau, whether its original matrix was
explicit or implicit. Reduce the divisibilities for that lift.

**Sufficiency.** Include one stage per tree, ordered by increasing
order. In the row of a tree \(s\), prescribe the extension value of
each \(B_u\) of smaller order to be the multiplicity of \(u\) among
the children of \(s\). Only strictly smaller-order rows are used.
Their square matrix on the earlier \(B_u\) is unit lower triangular
by induction, so the row coefficients are integers. To see that
triangularity, any extension of a tree of order at least that of
a stage sees only strictly earlier stages, on which the associated
\(B_u\) vanishes. This support statement follows by induction on the
tree order, since \(\binom{0}{k}=0\) for positive \(k\).
Thus the \(B_t\) value at stage \(s\) is the product of the binomial
coefficients \(\binom{n_u}{m_u}\), where \(n_u\) and \(m_u\)
are the child counts of \(s\) and \(t\). It vanishes unless
\(m_u\le n_u\) for all \(u\), and is 1 when \(t=s\). At equal
order, \(m_u\le n_u\) forces equality for every \(u\).
The resulting matrix is unit lower triangular.
Choose \(h_t\in R\) with \(\sigma(t)h_t=f(P_t)\); varying the
output weights prescribes all the \(B_t\) coordinates \(h_t\) by
this unit triangular matrix. Here the \(B_t\) matrix is the
precomputed integer matrix reduced to \(R\), not a division in \(R\).
The \(P_t\)-basis property then recovers the prescribed raw weights.

For the three-vertex bush, \(P_t=t-[\bullet]\) and \(\sigma(t)=2\).
Prime-power tests can see more than the residue-field tests: over
\(\mathbb Z/4\), set the weight of the four-leaf bush to \(2\) and
all other weights through order five to zero. All the proposed weights
vanish modulo 2, but (2) requires the weight of the corresponding
falling-factorial combination to be zero modulo 4, not \(2\).

## 2. How many stages does a fixed matrix need?

**Theorem.** Over \(R=\mathbb Z/\ell^a\) with prime \(\ell\), the
minimum number of stages of a *single* matrix whose output weights
can realize every admissible prefix is
\[ \#\{t: |t|\le p,\ v_\ell(\sigma(t))<a\}. \tag{4} \]
Over \(\mathbb Z/m\), \(m>1\), take the maximum of (4) over the
prime powers dividing \(m\) exactly. These are not minimum stage
counts for individual prefixes.

For the upper bound, omit the stages whose labels do not appear in
(4). A retained tree has all its children retained, since each child
symmetry factor divides its parent's. The smaller unitriangular
matrix construction therefore works as before, restricted to the
retained labels. In the omitted \(P_t\) coordinates, every tableau
already gives zero because \(\sigma(t)=0\) in \(R\).
For the lower bound, the module of admissible prefixes in the basis
(1) is the direct sum of the ideals \(\sigma(t)R\).
For every nonzero such ideal \(J\), \(J/\ell J\) has dimension 1
over \(\mathbb F_\ell\). The varying output of a fixed \(s\)-stage
matrix is a linear map \(R^s\) onto that module. Reducing this
surjection modulo \(\ell\) proves (4); this reduction is of the
module itself, not its image in the ambient residue-field space.
For composite \(m\), project to each prime power for the lower bound.
For the upper bound, pad the smaller explicit matrices with
zero stages, then use the Chinese remainder theorem on their
entries and on the output weights.

## 3. Finite fields: the exact normal forms

Let \(K=\mathbb F_q\). A tree is normalized by first normalizing all
its children, then grouping identical normalized children. Replace
each positive multiplicity \(m\) in a group by
\(1+((m-1)\bmod(q-1))\). The order never increases.

**Theorem.** A prefix is realizable over \(K\) if and only if its
weights are constant on the normalization classes. One fixed
explicit matrix with one stage per normal form suffices, and this
stage count is optimal among matrices with only the output varied.

Necessity holds even for fully implicit tableaux: normalized child
vectors agree by induction, and each coordinate satisfies \(x^q=x\).
For sufficiency use the same growing-row argument as in the
[large-field construction](../rk-tree-stump-existence/README.md#2-finite-assignments-a-universal-explicit-tableau),
but keep only the normalized columns. At a new row the unary
values on all existing normalized columns are free, by their
independence. The normalized trees correspond to distinct
monomials in these variables, with separate degrees at most
\(q-1\). Their evaluation on \(K^d\) is injective by successive
univariate interpolation. Thus new row evaluations span all
columns through the current order, and the previously independent
rows extend to a basis using rows supported only on earlier
stages. Solve for the output in that basis. Optimality follows
from the dimension of the space of compatible assignments.

In particular these normalizations give all universal linear
identities. For a complete compatible assignment, let \(I\)
be the observation ideal in the tree–stump theorem. Replacing a
tree by its normal form is valid inside every one-slot context,
because every tableau gives equal weight vectors. Thus each
difference belongs to \(I\). Every element of the quotient
satisfies \(x^q=x\): the quotient is generated as a commutative
algebra by the trees and each satisfies this identity there, by
repeating it \(q\) times in a rooted sum; Frobenius is additive
and multiplicative. If the pairing has finite rank, its quotient
is therefore finite dimensional and reduced, hence a product
of finite field extensions of \(K\). The equation \(x^q=x\) has
at most \(q\) roots in a field, so all factors are \(K\)
itself. The tree–stump theorem then realizes the complete
assignment. To require ERK, DIRK or SDIRK one still needs the
original canonical matrix criterion.

Finally these finite-prefix realization results hold with any
prescribed common diagonal in place of zero. Shifting \(A\) by
\(\gamma I\) expands each tree weight as the sum over choices of
edges to contract, with \(\gamma\) for each contracted edge. That
grade-triangular transformation has inverse shift \(-\gamma\).
It preserves the set of achievable prefixes, since it acts on
every realizing tableau, not just the constructed one. In (4)
it also preserves the minimum stage count for a fixed diagonal.

## Exact replays

```sh
set -o pipefail
timeout 30s node replay-integer.js | diff -u integer.expected.txt -
timeout 30s node replay-finite-field.js | diff -u finite-field.expected.txt -
timeout 30s node replay-prime-power.js | diff -u prime-power.expected.txt -
```

The integer check uses exact BigInt arithmetic through order eight.
The finite-field check covers orders eight over \(\mathbb F_2\) and
seven over \(\mathbb F_3,\mathbb F_4,\mathbb F_5\), both with zero and
with unit diagonal. The prime-power check tests the restricted
stage matrix at order eight over moduli 2, 4, 8, 9 and 25,
and verifies the literal \(P_t\) identities in the raw tree basis.
The checks test the constructions; the proofs supply the general
quantifiers and the stage optimality.
