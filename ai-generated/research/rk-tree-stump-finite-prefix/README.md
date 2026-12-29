# A rank-two obstruction with unbounded finite-prefix width

The [complete-series recognition theorem](../rk-tree-stump-existence/README.md) and [canonical minimal realization theorem](../rk-tree-stump-minimal-realization/README.md) are now Lean-certified over every field, including preservation of ERK, DIRK and prescribed-diagonal SDIRK and uniqueness of the minimal tableau up to permutation. See [the formalization and axiom audit](../../lean/AuditTreeStumpMinimal.lean), replayed on Lean 4.34.1, 4.36.0 and 4.37.1 (commit `d7e0f2ac0`). The historical packets are preserved at their original checksums.

Here is a limitation on extending this result to finite prefixes using rank alone. Prescribe elementary weight one for the leaf and two-vertex tree and zero for every larger rooted tree. Its full tree–stump matrix has rank two, but it has no finite RK realization (Lean: `PrescribedTreeStump.shortSeries_rank_two` and `shortSeries_not_realizable`). For its restriction to trees of order at most \(p\ge2\), the following stronger finite statements hold.

**Theorem.** Over an infinite field the minimum number of stages realizing this restriction is \(p\) for ERK and \(p-1\) for DIRK and unrestricted RK. Strict SDIRK requires at least \(p\) stages for \(p\ge3\). Over a finite field of size \(q\), the prefix is realizable by ERK precisely when \(p\le q\), with minimum width \(p\); for unrestricted RK and DIRK the minimum is \(p-1\) if \(p-1\) distinct nonzero elements have reciprocals summing to one, and otherwise \(p\) (when \(p\le q\)). The strict SDIRK lower bound holds over every field. These are statements about prescribed elementary weights, not classical order of accuracy.

## Proof

**Lower bounds from bushes.** Write \(\mathbf c=A\mathbf1\). The bush conditions prescribe the moments
\[
\mathbf b^{\mathsf T}\mathbf1=\mathbf b^{\mathsf T}\mathbf c=1,
\qquad
\mathbf b^{\mathsf T}\mathbf c^{\odot k}=0\quad(2\le k\le p-1).
\]
Combine output weights at equal abscissae and discard zero combined weights. Suppose there are \(r\le p-2\) distinct nonzero abscissae with nonzero combined weight. For \(r>0\), the moments of degrees \(2,\ldots,r+1\) give a square Vandermonde system with the weights multiplied by the squares of their abscissae. All these weights must vanish. For \(r=0\), the first moment already vanishes. In either case the first moment cannot equal one. Thus at least \(p-1\) nonzero abscissae are needed, and ERK additionally has its first abscissa zero.

**ERK construction.** Choose \(p\) distinct abscissae, one zero in the first stage. Set \(a_{i1}=c_i\) for every other stage and all remaining entries to zero. Every tree with a nonleaf child of its root has weight vector zero, since such a child's weight vector vanishes at the first stage. The bushes have weight vectors \(\mathbf c^{\odot k}\). Use the cardinal polynomials \(\ell_i\) at the chosen nodes and set the output weights to
\[
b_i\coloneqq\ell_i(0)+\ell_i'(0).
\tag{1}
\]
The quadrature then agrees on polynomials of degree at most \(p-1\) with \(P\mapsto P(0)+P'(0)\), giving exactly the required moments.

**DIRK construction and necessity.** With exactly \(r=p-1\) stages, the lower bound forces all abscissae \(x_i\) to be distinct and nonzero. For the node polynomial \(H(X)=\prod_{i=1}^r(X-x_i)\), the quadrature must vanish on \(H\), so
\[
0=H(0)+H'(0)=H(0)\left(1-\sum_{i=1}^r x_i^{-1}\right).
\]
This proves necessity of the reciprocal condition for *any* RK tableau of this width. Conversely, if it holds, take \(A=\operatorname{diag}(x_i)\) and use (1) for the \(r\) nodes. It gives the required moments through degree \(r-1\); the degree-\(r\) condition follows by subtracting a multiple of \(H\), which both functionals annihilate. Every order-\(k\) tree has weight vector \((x_i^{k-1})_i\), by induction, so the moments suffice. Over an infinite field, choose distinct nonzero reciprocals summing to one: for \(r=1\) choose one, and for \(r\ge2\) avoid the finitely many hyperplanes of zero or repeated coordinates inside the affine hyperplane of sum one. Each excluded set is proper, including when characteristic two and \(r=2\) (the two coordinates cannot coincide).

Over a finite field, if \(p\le q\) one may always use the ERK construction. If \(p>q\), the bush moments of degrees one and \(q\) are inconsistent, since \(x^q=x\). In particular at \(p=q>2\), the sum of all nonzero inverses is zero, so the unrestricted/DIRK minimum is \(q\).

**Strict SDIRK.** Suppose width \(p-1\) were attained for \(p\ge3\). Then all abscissae are distinct and nonzero, with nonzero output weights. Set \(C=\operatorname{diag}(\mathbf c)\). For \(k=0,\ldots,p-3\), the tree with one two-vertex branch and \(k\) leaf branches forces \(\mathbf b^{\mathsf T}C^k A\mathbf c=0\). The same rows annihilate \(\mathbf c^{\odot2}\) by the bush conditions. The rows have rank \(p-2\), by the weighted Vandermonde matrix, hence \(A\mathbf c\) is proportional to \(\mathbf c^{\odot2}\). In the first stage the common diagonal \(\gamma\ne0\) equals \(c_1\), and \((A\mathbf c)_1=\gamma^2\), so the factor of proportionality is one. In the second stage
\[
c_2^2=(A\mathbf c)_2=2\gamma c_2-\gamma^2,
\]
which forces \((c_2-\gamma)^2=0\). This contradicts distinct abscissae in a field. No matching strict SDIRK upper bound is claimed.

## Consequence

Every tree–stump submatrix determined by the prefix has rank at most two (it is a submatrix of the complete rank-two matrix). Nevertheless the minimum stage budget grows without bound over every infinite field. No bound on finite-prefix realizability depending solely on pairing rank, including constant-rank windows of this example, can be sufficient. The split algebra condition in the complete-series theorem is essential.

The finite-prefix claims above are written proofs with exact replay, not yet Lean-native theorems. Run `python3 -B replay.py | diff -u replay.expected.txt -`. The test uses direct recursive evaluation of all trees for each tableau, including the diagonal, and tests the finite-field reciprocal condition by exhaustive subsets for small fields.
