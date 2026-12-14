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
