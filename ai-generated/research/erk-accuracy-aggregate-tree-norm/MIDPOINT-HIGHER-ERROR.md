# Higher-grade midpoint extrapolation error profiles

The common scalar principal-error law extends one grade further,
and its failure at the following grade has a precise algebraic form.

For any fixed order \(p=2m\), write
\(x_i=(2j_i)^{-2}\) for the extrapolation nodes, and
\(M_k=\sum_i w_i x_i^k\) for their moments.
The first m moments are paid:
\(M_0=1\), \(M_1=\cdots=M_{m-1}=0\).
Let \(h_r(x_1,\dots,x_m)\) denote the complete homogeneous symmetric
polynomial of degree r, with \(h_0=1\).

**Theorem.** All unpaid moments are given by

\[
 M_{m+r}=-\left(\prod_i(-x_i)\right)h_r(x_1,\ldots,x_m)
 \qquad(r\ge0).
\]

This is valid over any nonzero commutative ring satisfying the paid
moments; it does not require distinct nodes or division.

To prove it, work in the formal power series ring. The generating
function \(\sum_{k\ge0}M_k z^k\) is
\(\sum_i w_i/(1-x_i z)\).
Multiplication by \(D(z)=\prod_i(1-x_i z)\) gives a polynomial
of degree at most m−1. Since the moments agree with the constant
series 1 through degree m−1, that polynomial must be
\(D(z)-[z^m]D(z)\,z^m\).
Divide by D, whose constant term is one. Its reciprocal has
coefficients \(h_r\), proving the identity.

Equivalently, the moments satisfy the recurrence of the monic node
polynomial: if \(F(X)=\prod_i(X-x_i)\), then
\(\sum_{k=0}^m [X^k]F(X)\,M_{n+k}=0\).
This follows directly by evaluating \(F\) at each node. The recurrence
and first two unpaid moments are Lean-certified in
`ExtrapolationPrincipalMoment.lean`.

## Consequence for the full tree profile

For each rooted tree t of order n the normalized elementary weight
of an individual even modified-midpoint branch is a polynomial
\(P_t(X)\) of degree at most \(\lfloor(n-1)/2\rfloor\),
with \(P_t(0)=1\). Therefore the exact normalized defect of the
merged extrapolation tableau is

\[
 t!\,\mathbf b^{\mathsf T}\boldsymbol\Phi_t(A)-1
 =-\left(\prod_i(-x_i)\right)
 \sum_{r=0}^{\lfloor(n-1)/2\rfloor-m}
 [X^{m+r}]P_t(X)\,h_r(x_1,\ldots,x_m).
\]

The sum is empty at orders n≤p. At **both grades p+1 and p+2**,
the entire signed error profile scales by the same nodal product.
At grades p+3 and p+4, there are exactly two possible profile
directions, governed by the product and the sum of the nodes.
At each subsequent pair of grades at most one additional symmetric
polynomial is needed. This is a statement about signed profiles,
not just norms, and it persists under any fixed coordinate
normalization.

The two-invariant formula through grade p+4 for the actual shared-origin
tableau is Lean-certified by `MidpointExtrapolationTableau.next_error`.
The general complete-homogeneous formula above is a written proof.

For r≥0 and nonnegative real nodes, \(h_r\le(\sum_i x_i)^r\),
since in the expansion of the latter every monomial of degree r
occurs with multiplicity at least one. For positive integer grids
the sum of nodes is at most \(\pi^2/24\), uniformly in m.
This controls the moment multipliers, but by itself does not
bound the tree-polynomial coefficients or the convergent-series
remainder for an arbitrary ODE.

## Exact arithmetic replay

`midpoint_higher_error.py` independently computes the normalized
tree weights from the literal sparse tableaux. Across four distinct
grids at each of orders 2, 4, 6 and 8, the first two unpaid grades
have rank one and the next two have rank two in the two coefficient
profiles (constant and nodal-sum coefficient). The rank-two
assertions here are exact finite checks, not a theorem for every p.
The script also verifies 504 higher moment identities using the
complete homogeneous recurrence, independently of the tree calculation.
The audit uncovered and fixed an empty-product coercion in the
single-branch constructor (order two), which otherwise returned
an inexact Python float for the final coefficient on non-dyadic grids.
