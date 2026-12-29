# Sharp fixed-matrix prefix realization by chronological rank compression

This theorem strengthens the earlier finite-stage ERK deletion argument
without duplicating it. It applies to prescribed tree weights, not
only classical order conditions, and to every lower-triangular matrix
over an arbitrary field, including prescribed common nonzero diagonal.

For a fixed cutoff $p$, let $W_i$ be the row consisting of the
Butcher weight at stage $i$ for each tree of order at most $p$.
The dimension $r$ of their span is the rank of the output map
from output coefficients to elementary weights. Then **every
lower-triangular tableau admits a single compressed lower-triangular
stage matrix of exactly $r$ stages**, realizing every elementary-weight
prefix obtainable from the original matrix, and no others. The common
diagonal (if prescribed) is unchanged.

**Proof.** If the rows are dependent, choose a nonzero relation and
take its latest nonzero stage index $i$. Thus $W_i$ is a linear
combination of earlier rows. Delete stage $i$ and in every retained
stage row substitute that linear combination for its contribution.
Triangularity is preserved: the replacement only uses earlier stages,
so it cannot change the diagonal of any retained row. Induction on
the trees proves that all retained stage weights through order $p$
are unchanged; each branch uses only a tree of lower order. Substitute the same relation into the output
coefficients. Every old output is recovered; every new output is a
combination of retained old rows. Repeat until the remaining rows are
independent. Their number is exactly $r$.

In particular, let $U_p$ denote the recursively feasible
prefix module from [finite-prefix recognition](../rk-tree-stump-finite-fields/README.md).
It is finite-dimensional over every field (there are finitely many
tree expressions of bounded order). The universal-matrix theorem
first gives a finite explicit or common-diagonal tableau covering
$U_p$. The compression above reduces its width to
$\dim_K U_p$. Conversely, no fixed matrix with fewer stages
can have an output space of that dimension. Hence

$$
\boxed{s_{\rm universal}(p)=\dim_K U_p}
$$

for unrestricted RK, ERK, DIRK, and each prescribed common diagonal.
The dimension counts independent tree coordinates rather than
ordered syntax representatives. In particular it is the number of
normal trees over finite fields. This second assertion is now
Lean-certified as a recursive signature theorem.

## Finite-field normal signatures

Suppose $K$ has $q$ elements. At a fixed cutoff, assign each tree a
signature consisting of the reduced positive multiplicities of its
children's signatures from the previous cutoff. Replace $m>0$ by
$1+((m-1)\bmod(q-1))$; leave zero multiplicity zero. By induction
two trees have the same signature exactly when their normalized
unordered rooted trees coincide. The code type in Lean also permits
unattained signatures, but the count uses only those attained by
trees through the actual cutoff.

The stage row of a tree is the product of its extension values at
the children. The finite-field power identity shows that only its
signature matters when child values depend only on their signatures.
Conversely, suppose every function of child signatures is feasible
at the previous cutoff. Evaluating the root monomials on the full
field grid spans all functions on the new signatures: the square
tensor Vandermonde matrix on exponents $0,\ldots,q-1$ is invertible.
Thus the recursively feasible prefix space consists of all functions
of the actual signatures, with dimension equal to their count.

The Lean proof shares the existing tensor-grid injectivity theorem
through its transpose. No separate canonical tree enumeration or
new coefficient determinant is needed. The normal form and exact
optimal fixed-matrix width for finite fields now follow from
this single recursion and rank compression.

For an individual classical order-$p$ method, the statement shows
that a stage-minimal lower-triangular tableau must have independent
stage rows through order $p$. That necessary condition is not a
new numerical lower bound on any of the currently studied orders.

## Verification

The Lean proof generalizes the existing
`ERKFiniteTreeRankCompression.lean`, preserving both old public
theorems, and `PrefixRankCompression.lean` proves uniform deletion,
compression to rank, and universal width optimality. `FiniteFieldPrefixCodes.lean` (see companion audit)
proves the finite-field signature criterion, its dimension formula and
sharp universal upper and lower bounds. The exact replay
uses mixed diagonal, explicit and common-diagonal tableaux over
$\mathbb Q,\mathbb F_2,\mathbb F_3,\mathbb F_5$.
It computes chronological independent rows directly and checks all
old and new prefix coordinates; it does not use the Lean proof code.
