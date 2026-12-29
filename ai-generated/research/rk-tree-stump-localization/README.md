# Localization and semilocal universal realizations

These corollaries extend the [recursive feasible-prefix module](../rk-tree-stump-finite-fields/Lean.md).
Write \(U_p(R)\) for the \(R\)-module of finite assignments of elementary
weights through order \(p\) realizable over a commutative unital ring
\(R\). The existing Lean theorem identifies this module by a recursive
root-monomial construction and proves that it is the same for unrestricted,
ERK, DIRK and any prescribed-diagonal SDIRK realizations. The new
corollaries in this note are written proofs, not yet Lean certificates.

## 1. Localization

**Theorem.** Let \(S\subseteq R\) be multiplicatively closed. Under the
natural identification of finite prefix spaces,
\[
  U_p(S^{-1}R)=S^{-1}U_p(R).
  \tag{1}
\]
The right side is identified with its image inside the localized free
module. Consequently, a prescription over \(R\) is feasible if and only
if it is feasible over \(R_{\mathfrak m}\) for every maximal ideal
\(\mathfrak m\).

A direct proof uses homogeneity of whole tableaux, avoiding an induction
on the recursively generated modules. Denote the output series of a
tableau through \(p\) by \(F_p(A,\mathbf b)\). For a rooted tree \(t\), the
elementary weight is homogeneous of degree \(|t|-1\) in the entries of
\(A\), and is linear in \(\mathbf b\). These properties follow immediately
from the tree recursion (and are available in the repository as
`Φ_matrix_smul` and `map_Φ`).

One inclusion holds by applying the coefficient map to the tableau
entries and using the module property. For the other, choose a tableau
over \(S^{-1}R\), and clear the finitely many denominators in \(A\) and
\(\mathbf b\) separately. Thus the tableau can be written as
\((u^{-1}A_0,v^{-1}\mathbf b_0)\), where \(A_0,\mathbf b_0\) are over
\(R\), and \(u,v\in S\). Bars indicating images in the localization
are suppressed. If \(D=p-1\), define
\[
  P(X)\coloneqq\prod_{d=0}^{D}(X-u^d)
     =\sum_{k=0}^{D+1}c_kX^k .
  \tag{2}
\]
For every \(t\) of order at most \(p\), its degree \(d=|t|-1\)
satisfies \(P(u^d)=0\). By homogeneity this gives the single vector
identity
\[
  c_0 F_p(u^{-1}A_0,\mathbf b_0)
   =-\sum_{j=0}^{D}c_{j+1}F_p(u^jA_0,\mathbf b_0).
  \tag{3}
\]
Each tableau on the right is over the original ring. The coefficient
\(c_0=(-1)^{D+1}u^{D(D+1)/2}\) is a unit in the localization,
so (3), followed by multiplication by \(v^{-1}\), proves the desired
inclusion. The argument uses no cancellation of a possible zero
divisor in \(R\).

For the local-to-global assertion, a prescription \(f\) belongs to
\(U_p(R)\) exactly when its class in \(R^{\mathcal T_p}/U_p(R)\) is zero.
Localization is exact. A module element is zero if its image is zero in
every localization at a maximal ideal: otherwise its annihilator is a
proper ideal contained in some maximal ideal, and its image there is
nonzero. Equation (1) now proves the assertion.

Neither conclusion asserts that **minimum stage counts** localize: the
proof uses arbitrarily many stages and the module operations may increase
width.

## 2. Reduction is surjective, but residue tests are insufficient

**Proposition.** For any surjective homomorphism \(R\to T\) of
commutative unital rings, the image of \(U_p(R)\) under the coordinatewise
map is \(U_p(T)\).

Indeed, every tableau over \(T\) can have its entries lifted independently
to \(R\), and then reduction of its stage and output weights gives the
original prescription. The other inclusion follows by mapping the
coefficients of any tableau. For a prescribed common diagonal, one
can independently lift all off-diagonal entries while keeping that
diagonal fixed at its assigned lift. This is an image statement and
does not assert injectivity of the tensor product map.

In particular, reduction to residue fields loses information in
nonreduced rings. Over \(R=\mathbb Z/8\mathbb Z\), let \(B_k\) be the
bushy tree with \(k\) leaves (so \(B_0=\bullet\)). Prescribe through
order five
\[
  f(B_4)=2,\qquad f(t)=0\quad(t\ne B_4).
  \tag{4}
\]
Every element \(x\in R\) satisfies
\(x(x-1)(x-2)(x-3)=0\), as the product of four consecutive integers
is divisible by eight. Thus every tableau, of any sparsity, satisfies
\[
  f(B_4)-6f(B_3)+11f(B_2)-6f(B_1)=0.
  \tag{5}
\]
The prescription violates (5), although it becomes the zero assignment
in the unique residue field \(\mathbb F_2\). Hence tests at all maximal
*localizations* are sufficient, but tests at all residue *fields* are
not.

## 3. Optimal universal width over semilocal rings

**Theorem.** Suppose \(R\) is nonzero, has finitely many maximal ideals,
and each residue field has at least \(p\) elements. There is a single
explicit stage matrix with exactly \(|\mathcal T_p|\) stages that
realizes every possible assignment over \(R\) by varying only its
output vector. This is the minimum width for this universal fixed-matrix
property. The same optimum holds for DIRK and for SDIRK with any
prescribed diagonal.

We prove the result by induction on order, retaining a square
stage-evaluation matrix on all the earlier trees whose determinant is
a unit. Initially the single leaf column is the one-by-one matrix
\((1)\), and the zero stage suffices. Suppose the earlier matrix is
constructed. Over each residue field, the old physical rows remain
independent on the enlarged tree list. The invertible old tree matrix
lets a new explicit row prescribe arbitrary extension values on all the
earlier trees. Distinct root monomials, with individual degrees
at most \(p-1\), are independent as functions on the residue field
grid by the usual univariate interpolation in each coordinate.

In each residue field, choose a list of just enough candidate extension
vectors to complete the old rows to a basis, as in the [field
construction](../rk-tree-stump-existence/README.md#2-finite-assignments-a-universal-explicit-tableau).
The number of additional rows is the same in every residue field.
Apply the Chinese remainder theorem separately to each extension
coordinate of each new row, lifting the choices simultaneously to \(R\).
Solve the resulting extension data against the original unit tree
matrix to obtain new stage coefficients, all depending only on the
earlier stages. The enlarged evaluation matrix is square, and its
determinant is nonzero modulo every maximal ideal, hence a unit in \(R\).
Induction gives the desired explicit tableau.

A smaller fixed matrix would fail after applying any residue map, since
its output space has dimension at most its stage count over the residue
field. As the scalar diagonal shift acts by an invertible linear map
on the complete finite-prefix space, adding any prescribed scalar
diagonal to the same fixed matrix preserves its universal property.
The argument does not claim that this optimal width holds for rings
with infinitely many maximal ideals.

## Exact checks

From this packet's directory:

    python3 -B replay.py | diff -u replay.expected.txt -

The independent replay checks 117,920 denominator-cleared geometric
identities over rings with zero divisors, and 50,084 coordinates of actual
localized tableaux and exact rational coefficients. It reproduces the
counterexample over \(\mathbb Z/8\), and constructs unit-determinant
fixed matrices over \(\mathbb Z/25,\mathbb Z/35,\mathbb Z/49,
\mathbb Z/55,\mathbb Z/125\), including every diagonal translation.
In the two nonlocal cases, the residue-field row choices are deliberately
different to test the CRT lifting. All arithmetic uses exact integers,
prime-field tables, or exact rational arithmetic. The scripts reuse
the unchanged earlier field and ring replay helpers. These checks
illustrate the general proofs rather than certifying them.
