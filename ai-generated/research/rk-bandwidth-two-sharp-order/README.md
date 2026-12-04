# Sharp order for explicit methods of lower bandwidth two

An explicit Runge–Kutta tableau has lower bandwidth two if a[i,j] can be nonzero only for i−j = 1 or 2. Over any nonzero commutative unital ring, such a method can satisfy the rooted-tree conditions through order p if and only if p ≤ 9 and p! is a unit. This is an order limit, not a stage minimum.

## A rational tableau with 486 stages

The two subdiagonals are encoded in `bandwidth-two-rank.js`. Enumerate the 486 rooted trees of orders 1–9, and put their stage weight vectors in the columns of a square matrix. Three nonzero residues certify nonsingularity. `bandwidth-two-weights.js` reconstructs the rational output weights and verifies every original condition with integer dot products. Pass `--tableau` to emit the two subdiagonals, a common denominator, and all weight numerators. There are 249 negative weights. No stability or efficiency claim is made.

For a second rational witness, add 3 in every permitted matrix slot and divide the matrix by 10. Before division, the same evaluation matrix has determinant 495 modulo 1009. Scaling multiplies each tree column by a nonzero power of 1/10, so the matrix remains nonsingular over the rationals. The permitted entries are now strictly positive, and the row sums are in [0,1]. Use the corresponding nonsingular linear system to specify the output weights.

## Existence over rings

Put independent indeterminates on the two subdiagonals of a block with 2p−1 stages. Evaluate the Butcher weight vector of each tree at the terminal stage. Any path of a tree of order at most p steps back by at most 2p−2 stages, so no placeholder stage is needed. The resulting polynomials are homogeneous of total degree equal to the order minus one. The coefficient matrices for the different homogeneous degrees can therefore be treated separately.

`bandwidth-two-unit-minors.js` checks ranks 1, 1, 2, 4, 9, 20, 48, 115, 286 by elimination over the integers using only pivots ±1. Each residual row has its greatest monomial at its pivot. On the selected pivot columns, ordering the residual rows and columns by that monomial gives a triangular matrix with diagonal 1; the row operations before reordering are unimodular. Thus each coefficient matrix has a unit minor of full row rank.

Each individual variable has degree at most p−1. Evaluation on a tensor grid with coordinates 0,…,p−1 is an invertible change from coefficients to values when p! is a unit: all differences in the one-variable Vandermonde determinants are then units. The terminal profiles obtained on this grid span the free module of tree profiles. Place one block for each profile used in a linear combination, with no taps across block boundaries, and put the chosen output weights on block terminals. The target profile consists of the inverses of the tree factorials, all of which exist because they divide p!. Conversely the chain condition forces p! to be a unit, and the [two-predecessor row-sparsity obstruction](../rk-row-sparsity-sharp-order-barrier/README.md) excludes order ten and higher.

## Why negative output weights are needed

More generally, over an ordered field, a tableau with at most r nonzero entries per row and nonnegative output weights has order at most 4r, for r ≥ 1. Suppose otherwise. For each k = 1,…,2r the order conditions give a zero weighted sum of squares of the stage defects `A c^(k−1) − c^k/k`, with componentwise powers. To get the identity, expand the square into elementary weights of order 2k+1; their exact values are in the ratio 1 : k : k² before multiplying the coefficients 1, −2/k, 1/k². Hence at every row carrying a nonzero output weight each of those defects is zero.

At such a row with nonzero abscissa, normalize the predecessor abscissae and the row weights by its abscissa. This is a rule for integration on [0,1], exact through degree 2r−1. Group repeated nodes and discard zero pooled weights. Fewer than r nodes are impossible: the square of their nodal polynomial has positive integral but zero quadrature. With exactly r nodes, their monic nodal polynomial P is orthogonal to every polynomial of degree less than r, by exact quadrature. This determines P uniquely and gives the same positive error η = ∫ P² for the degree-2r monomial at every such row. These positivity statements hold over an ordered field: the rational moment matrices for integration on [0,1] have positive leading minors over the reals and hence positive rational pivots over any ordered field.

The order-(2r+3) condition for the output-weighted defect `c · (A c^(2r) − c^(2r+1)/(2r+1))` makes its sum zero. But at every output-active row its value is −η times the abscissa to the power 2r+2, including at zero after the multiplication by c. The scalar moment condition gives the sum −η/(2r+3), a contradiction. For r=2, the positivity restriction therefore lowers the order ceiling to eight; this does not establish that eight is attainable with nonnegative output weights.

## Replay

Run `node bandwidth-two-rank.js`, `node bandwidth-two-unit-minors.js`, and `node bandwidth-two-weights.js`. Compare with `expected.txt`. This is an exact executable certificate and written proof, not a Lean formalization.
