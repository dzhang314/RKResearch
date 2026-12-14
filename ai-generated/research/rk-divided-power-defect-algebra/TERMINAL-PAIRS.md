# One linear condition on the RK output row

For a fixed stage matrix \(A\), the rooted order conditions specify a
linear functional on the span of its Butcher weight vectors. Putting
each vector and its target weight in a single pair makes the
compatibility test explicit: over a field, either the targets define a
functional, or no choice of output weights can attain the order.

Work over a commutative unital ring in which \(p!\) is invertible.
Use the normalized Butcher weight vector \(N_t=(t!/|t|)\boldsymbol\Phi_t(A)\)
and write \(F_j\) for the span of \(N_t-\mathbf c^{\odot(|t|-1)}\) through
grade \(j\), where grade is order minus one. The
[exact recurrence](README.md#3-normalized-primitive-defects-an-exact-computable-recurrence)
generates this space without enumerating trees. Define
\begin{equation}
 \mathcal M_p\coloneqq(F_{p-1}\times\{0\})+
 \operatorname{span}\{(\mathbf c^{\odot k},(k+1)^{-1}):0\le k<p\}.
\end{equation}
This is exactly the span of the pairs \((N_t,|t|^{-1})\) for
\(|t|\le p\). Indeed, bush trees give the clock pairs, and subtracting
the corresponding bush pair from a tree pair gives its defect with
scalar target zero. Order at least \(p\) is therefore equivalent to
\(\mathbf b^{\mathsf T}\!\mathbf v=\alpha\) for every
\((\mathbf v,\alpha)\in\mathcal M_p\).

Over a field, the projection from \(\mathcal M_p\) to its stage
coordinates has kernel of dimension at most one. A nonzero pair
\((0,\alpha)\) makes the order impossible for this \(A\). Otherwise
the scalar coordinate is a functional on the stage span, which extends
to some output row. For example, at one stage with \(A=0\) and \(p=2\),
the bush pairs \((1,1)\), \((0,1/2)\) already exhibit the obstruction.
Given an actual witness, the projection is injective and one can
check a basis of at most \(s\) pairs, where \(s\) is the number of
stages. This is a count of scalar checks after computing a basis,
not an operation count. Arbitrary-ring specialization may change that
basis; rational verification of literal coefficients in
\(\mathbb Z[1/p!]\) instead proves the cleared equations in the
subring and hence in every admissible target.

## Keep the joint defect space when checking a block

If a suffix has no defects through grade \(r\) and \(p\le2r+2\), every
paid product has at least one factor with zero suffix. Compute that
product on the prefix and append a zero suffix. The primitive and
linear advances still use the **whole** block. Keeping the joint
space matters: requiring the two blocks to vanish separately can
discard valid cancellations.

The [standard-library replay](verify-terminal-pairs.py), run from the
repository root, checks two frozen tableaux without rooted-tree
enumeration:

| Literal | Defect rank at the last paid grade | Separate clock and defect checks | Joint basis checks |
|---|---:|---:|---:|
| 9-stage order 7 | 7 | 14 | 9 |
| 24-stage order 12 | 22 | 34 | 24 |

In both examples the stage projection spans the full stage space,
and the scalar coordinate adds no dimension. The existing signed-reverse
certificates can still use their smaller dual source-and-stump tests;
this reformulation does not replace their checked proofs.

## Over rings, test divisibility as well as relations

Injectivity of the stage projection need not suffice over a ring: a
functional on a submodule of the stage space may not extend to the
whole space. This can happen for an integral explicit stage matrix
even when the output equations are solvable over every admissible
field.

For example, take the strict lower rows to be \((1)\), \((-6,8)\),
and \((-46,49,0)\), giving clocks \(0,1,2,3\). The three bush
conditions through order three determine the first three weights
from the fourth, since their Vandermonde determinant is \(2\).
The weight vector of the remaining order-three tree is
\[
 A\mathbf c=4(\mathbf c^{\odot2}-\mathbf c)+25\mathbf e_4 .
\]
Its required elementary weight is \(1/6\). The bush conditions
give \(4(1/3-1/2)=-2/3\), so the last condition is
\(25b_4=5/6\). It is solvable in every field in which \(6\) is a
unit, but not in \(\mathbb Z/25\mathbb Z\) or \(\mathbb Z[1/6]\).
Over \(\mathbb Z[1/6]\) the four stage vectors are independent
(their determinant is \(50\)), so the obstruction is extension,
not compatibility on the stage span.

Failure can first occur at an arbitrarily deep prime power. For
a prime \(\ell\ge5\) and integers \(k>a\ge1\), use rows \((1)\),
\((2-2D,2D)\), and \((3-6D-\ell^k,6D+\ell^k,0)\), where
\(D=\ell^a-1\). The same calculation gives
\(\ell^k b_4=\ell^a/6\). Every admissible field still works,
whereas \(\mathbb Z/\ell^n\mathbb Z\) works exactly for \(n\le a\).
These examples fix \(A\); they are not stage-count obstructions.

For a literal \(A\) over \(S=\mathbb Z[1/p!]\), the existing
terminal-pair equations give an exact test over every \(S\)-algebra.
Use an \(S\)-generating set of pairs as the rows of a matrix \(M\)
and target column \(\boldsymbol\alpha\). Take a Smith form
\(UMV=D\) over the principal ideal domain \(S\). The same row and
column changes are invertible after specialization. At each
nonzero diagonal pivot \(d_i\) of \(D\) over \(S\), the transformed
target \((U\boldsymbol\alpha)_i\) must belong to \(d_i R\) in the
target ring \(R\); at each remaining row it must vanish. For
\(R=S\), after rational compatibility has been checked, a failed
divisibility with target valuation \(v\) at a non-inverted prime
\(\ell\) is detected modulo \(\ell^{v+1}\). In this test the
generators must span over \(S\), not just over \(\mathbb Q\).
