# Recognizing prescribed Runge–Kutta elementary weights

The tree–stump pairing gives an existence criterion for a **complete** assignment of elementary weights. Over a field, a finite tableau exists exactly when the algebra detected by the pairing is a finite product of copies of that field. Finite rank alone does not suffice. There is a separate distinction at finite order: over a field with enough elements, every finite assignment can be realized by an explicit tableau if enough stages are allowed.

The complete-series recognition theorem in §1 and its rank-two counterexample are now Lean-certified over arbitrary fields: [`PrescribedTreeStump.lean`](../../lean/RKCert/ReviewedNative/PrescribedTreeStump.lean), theorems `realizable_iff_split`, `shortSeries_rank_two` and `shortSeries_not_realizable`. The formal statement works directly with the column span: it must admit a linear equivalence with a finite coordinate power preserving the leaf as unit and rooted sum as coordinatewise multiplication. This formulation also applies to the repository's syntactic tree representation without assuming invariance under branch ordering. The finite-prefix universality and descent results in §§2–3 remain written proofs with exact examples. These are not ordinary stage-minimum or novelty claims. They extend the [canonical minimal realization theorem](../rk-tree-stump-minimal-realization/README.md#1-canonical-minimal-stage-realization), which starts from an already realized series. For classical stage reduction, see [Dahlquist and Jeltsch, §2](https://www.sam.math.ethz.ch/sam_reports/reports_final/reports2006/2006-03.pdf) and [Butcher, §4](https://jnaiam.org/wp-content/uploads/2024/02/B-series-and-B-series-Coefficients.pdf).

## 1. Complete assignments: the tree–stump algebra must split

Let \(K\) be a field and let \(f(t)\in K\) be prescribed on every rooted tree. Extend \(f\) linearly to the vector space \(T\) with rooted trees as a basis. Rooted sum \(t\#u\) extends bilinearly to an associative, commutative multiplication, with the one-vertex tree as the unit. Extension \(t\mapsto[t]\) defines a linear operator on \(T\). Use all one-slot contexts formed by composing extensions and rooted sums with fixed trees, including the identity context. Set
\[
 I\coloneqq\{x\in T: f(C[x])=0\text{ for every such context }C\}.
\tag{1}
\]
Precomposing a context by an extension or by a rooted sum with a fixed tree proves that \(I\) is an extension-invariant ideal. The identity context gives \(I\subseteq\ker f\).

**Theorem.** The assignment has a finite RK realization over \(K\) if and only if \(T/I\cong K^s\) as a unital \(K\)-algebra for some finite \(s\). In that case \(s\) is the minimum number of stages. The induced extension and output, written in the coordinate idempotents, are the canonical minimal tableau. This includes the zero series with \(s=0\) by convention.

For necessity, evaluate every tree at a realizing tableau. The span of the resulting weight vectors is a unital subalgebra of a finite power of \(K\); it is itself a product of copies of \(K\), by the block-indicator construction in the minimal realization theorem. The vectors annihilated by all context evaluations form an ideal of that product. Quotienting deletes coordinate factors, yielding exactly \(T/I\). For sufficiency, identify \(T/I\) with \(K^s\). The induced extension becomes the matrix \(A\), and the induced output becomes \(\mathbf b^{\mathsf T}\). The leaf maps to \(\mathbf1\), and rooted sum maps to entrywise multiplication. Recursion therefore gives the prescribed elementary weights. Every realizing tableau bounds the rank of the tree–stump matrix by its stage count, while this construction attains that rank.

For DIRK, the off-diagonal dependency graph of the canonical matrix must be acyclic. A topological stage order then makes the matrix lower triangular. ERK additionally requires zero diagonal; SDIRK requires the specified shared diagonal (nonzero for strict SDIRK). Necessity follows from class preservation in canonical reduction. The graph test is on the canonical matrix and is independent of the coordinate ordering.

**Why rank alone fails.** In \(K[\varepsilon]/(\varepsilon^2)\), let extension send \(1\) to \(\varepsilon\) and \(\varepsilon\) to zero, and let the output send each basis element to one. This prescribes weight one for the leaf and the two-vertex chain, and zero for every other tree. Both basis elements are evaluated by trees. The identity context and rooted sum with the two-vertex chain give the two independent outputs \((1,1)\) and \((1,0)\). Thus \(T/I\) is the dual-number algebra and the pairing has rank two. The nonzero nilpotent excludes all finite RK realizations over any field, irrespective of stage count.

## 2. Finite assignments: a universal explicit tableau

**Theorem.** Given \(p\ge1\) and a field \(K\) with at least \(p\) elements, there is an explicit stage matrix, independent of the prescribed weights, with one stage per rooted tree of order at most \(p\). Varying only its output vector realizes every assignment through order \(p\). No single stage matrix with fewer stages can do so by varying only its output.

Induct on \(p\). For order one the one-stage zero matrix suffices. Suppose the existing stage rows have full column rank on trees through order \(p-1\). To append a stage, choose coefficients from the earlier stages. The resulting values of the extensions of all trees through order \(p-1\) can be prescribed independently, because the old tree columns are independent. Call these values \(z_u\), indexed by the child tree \(u\). The new coordinate of the weight vector of a tree of order at most \(p\) is the monomial with one factor \(z_u\) per child. The monomials are distinct because the multiset of child trees determines the rooted tree. Their degree in every variable is at most \(p-1\).

These monomials are linearly independent as functions on a product grid of \(p\) distinct elements of \(K\): successive univariate interpolation in each variable proves injectivity on polynomials of those separate degrees. So the available new rows span the entire target space. Extend the old independent rows by choosing only enough new rows to get a basis. They may all depend solely on the old stages, so appending them preserves strict lower triangularity. The resulting tree evaluation matrix is square and invertible; solve for the output vector. The optimality assertion for a **fixed** stage matrix follows by dimension.

In particular, over an infinite field every finite prefix of the rank-two dual-number example is realizable by ERK. Its full series is not. The qualification on the field size is sharp for universal prefix realization: over a field of \(q\) elements the bush with \(q\) leaves and the two-vertex chain always have equal elementary weight, since each stage abscissa satisfies \(x^q=x\). Their prescribed values can disagree at order \(q+1\).

## 3. Descent to an integral domain

Let \(R\) be an integral domain with fraction field \(K\). Suppose the prescribed complete series takes values in \(R\) and has a finite realization over \(K\).

**Theorem.** It has a realization over \(R\) if and only if every coefficient of its canonical minimal tableau over \(K\) lies in \(R\). The ERK, DIRK, and prescribed-diagonal SDIRK versions also require the indicated structure of that canonical tableau.

If an \(R\)-tableau exists, compute its canonical reduction over \(K\) using the row-sum refinement and output-reachability algorithm. All new coefficients are sums of old coefficients, or retained coefficients. The interpolation in the proof of correctness is unnecessary in the algorithm. Thus the reduced coefficients lie in \(R\). Conversely use the canonical tableau over \(R\); elementary weights computed there agree in \(K\) and hence in \(R\). The class conditions follow from the same structure preservation as above.

**An exact first-impossible order.** Let \(\ell\) be an odd prime and \(R=\mathbb Z[1/(\ell-1)!]\). Over \(\mathbb Q\) use two explicit stages with \(a_{21}=\ell\) and output weights \(1-1/(2\ell),1/(2\ell)\). The elementary weight of the leaf is one, that of the bush with \(r\ge1\) leaves is \(\ell^{r-1}/2\), and all other trees have weight zero. All these weights belong to \(R\).

There is an \(R\)-tableau matching every weight through order \(\ell\). Use explicit stages with abscissae \(0,1,\ldots,\ell-1\), each non-first stage depending only on the first. Interpolate the bush moments through exponent \(\ell-1\) to obtain the weights. The Vandermonde determinant is a unit in \(R\) since every node difference divides \((\ell-1)!\). All non-bush trees have zero weight for this matrix too. At the next order **no** \(R\)-tableau of any shape or stage count can match: over \(\mathbb F_\ell\), the bush with \(\ell\) leaves and the two-vertex chain have equal weight, whereas the prescribed weights reduce to zero and \(1/2\). For \(\ell=3\), the rational two-stage tableau has \(a_{21}=3\) and weights \(5/6,1/6\); the obstruction is already at order four over \(\mathbb Z[1/2]\).

The explicit interpolatory tableau's weight minus the prescribed weight at order \(\ell+1\) is exactly \(- (\ell-1)!/2\). Indeed, evaluate the difference of the two scalar moment functionals on the monic node polynomial \(\prod_{j=0}^{\ell-1}(x-j)\). The interpolatory functional vanishes there, and the rational two-node functional evaluates to \((\ell-1)!/2\). The lower-degree terms cancel by construction.

## Replay

Run `python3 -B replay.py | diff -u replay.expected.txt -`. The script independently constructs the universal-stage tableaux over \(\mathbb Q\) and several finite fields by exact lower-set evaluations, computes their actual tree weights recursively, and checks invertibility. It also checks the integral-domain example at eight primes. The written proofs supply the quantified results; those finite runs are not exhaustive.
