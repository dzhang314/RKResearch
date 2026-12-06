# Exact convex-moment criterion for nonnegative-coefficient ERK

This corollary isolates the necessary and sufficient local moment problem underlying the positive-mixture constructions. It concerns ordinary explicit RK with all physical entries \(a_{ij},b_i\ge0\), not a stability notion.

Fix an ordered field \(K\), \(p\ge2\), and strict row-support bound \(k\ge1\). Set
\[
              g\coloneqq p-1,\qquad m\coloneqq\max(1,\lfloor g/2\rfloor).
\tag{1}
\]
Let \(I(X^j)=1/(j+1)\) denote the uniform scalar moment functional.

**Theorem.** The following are equivalent.

1. There is an explicit RK tableau over \(K\) with nonnegative \(A,\mathbf b\), at most \(k\) nonzero entries in each row, and ordinary order at least \(p\).
2. There is such a tableau of exact ordinary order \(p\).
3. There is a finite positive mixture of probability quadratures
   \[
   Q_\nu(f)=\sum_{\alpha=1}^k w_{\nu\alpha} f(x_{\nu\alpha}),
      \qquad w_{\nu\alpha},x_{\nu\alpha}\ge0
   \tag{2}
   \]
   (zero weights allowed), with mixture probabilities \(\theta_\nu\ge0\), satisfying
   \[
   \begin{split}
    &\sum_\nu\theta_\nu=1,\qquad
       Q_\nu(X^j)=\frac1{j+1}\quad(0\le j<m,\ \text{each }\nu),\\
    &\sum_\nu\theta_\nu Q_\nu(X^j)=\frac1{j+1}
                                               \quad(m\le j<g).
   \end{split}
   \tag{3}
   \]
   One may take at most \(g-m+1\) mixture components.

In particular this is a finite, precision-independent semialgebraic feasibility problem with rational constants, involving only \(k,p\) and local quadrature data. It does not require enumerating all rooted-tree order conditions or searching an unbounded number of stages. Over real closed fields, the criterion has the usual real-closed-field interpretation. The bound on mixture components is not a bound on total RK stages.

## Necessity

The implication from exact order to order at least \(p\) is immediate. Assume the latter. Write \(\mathbf c=A\mathbf1\), so \(\mathbf c\ge0\). At every stage \(i\) with \(b_i>0\), the paid square of the primitive stage defect
\[
       \mathbf q_d=dA\mathbf c^{\odot(d-1)}-\mathbf c^{\odot d}
\]
makes its \(i\)th component zero whenever \(2d\le g\). This is the nonnegative-output argument of the positive sparse bounds.

For each such stage with \(c_i>0\), let \(Q_i\) have nodes \(c_j/c_i\) and weights \(a_{ij}/c_i\) over its nonzero predecessors, grouping repeated nodes. It has at most \(k\) nodes, all nonnegative, all weights nonnegative, and mass one. The local defect conditions make its moments exact through degree \(\lfloor g/2\rfloor-1\). Thus all moments through \(m-1\) are exact, including the case \(g=1\) where only the mass condition is used.

The output-supported zero-clock rows have all entries zero, because \(A\ge0\) and their row sum vanishes. For \(0\le j<g\) the ordinary order conditions therefore give
\[
 \sum_{i:c_i>0} b_i c_i^g Q_i(X^j)
       =\mathbf b^T\! C^{g-j-1}A\mathbf c^{\odot j}
       =\frac1{(g+1)(j+1)} .
\tag{4}
\]
Here the expression is the rooted sum of the extension of the \(j\)-leaf bush with \(g-j-1\) further leaves, of grade \(g\). Even when the exponent on \(C\) is zero, the excluded zero-clock rows have zero row and hence no contribution.

The nonnegative masses \(b_i c_i^g\) sum to \(1/(g+1)>0\), by the order-\(p\) bush. Divide them by this sum. This gives the probabilities in (3), with components at the nonzero output-supported clocks. The upper bound on the number of components is addressed below.

## Sufficiency

Every monomial in moment variables \(U_j\) of weight \(j+1\), and total weighted degree at most \(g\), has at most one factor with index \(j\ge m\), because two such factors have weight at least \(2m+2>g\). The lower factors are fixed by the component moment equations in (3). Consequently the average in (3) preserves every such weighted polynomial, at the uniform moment values, not just the linear moments.

Apply the positive predecessor-profile mixture induction to this one fixed local mixture at every grade budget \(0,\ldots,g\). For a prescribed target clock \(x>0\), and for a chosen local rule \(Q_\nu\), append a row with coefficients \(xw_{\nu\alpha}\) to independent predecessor mixtures at clocks \(xx_{\nu\alpha}\), in budget one smaller. If a child target is zero, use the actual origin row, whose leaf weight is one and all higher weights are zero. At budget zero the origin suffices even for a nonzero specified target. There is no restriction that a positive child clock be smaller than its parent: the recursion budget decreases, not the clock.

At a positive-budget root, the row sum is \(x\). In the expansion of a product of child-tree extension factors, all predecessor factors belonging to the same slot collapse to one rooted sum of grade at most the previous budget. The average of that rooted sum is the exact-flow product by induction. Independence across the finitely many predecessor choices allows the successive averages. Thus after averaging predecessors the root weights are a scalar times a weighted moment monomial in \(Q_\nu(X^j)\), of weight at most the present grade. Averaging the local mixture preserves the required monomial, as just established. This produces a finite positive average of actual root profiles equal to \(x^{|t|-1}/F_t\) through the requested budget, where \(F_t=t!/|t|\). All coefficients are nonnegative and every row has at most \(k\) nonzero entries.

As in the preceding construction, choose a positive rational output quadrature exact through degree \(p-1\) but not degree \(p\), using interior positive nodes. Such quadratures exist over the rationals by the small node perturbation and Vandermonde argument. On each node use the profile mixture just constructed through budget \(g\), concatenate disjoint component blocks, and place the product positive weights on their roots. All order conditions through \(p\) hold. Each root clock equals its prescribed output node, so the degree-\(p\) output moment remains the deliberately inexact one: the next bush condition fails. Hence the order is exactly \(p\). This works over the original ordered field, including non-Archimedean ordered fields, because every step after choosing the rational output rule is finite algebra.

## Finite component bound

Only the vector of the \(g-m\) high moments \(Q_\nu(X^j)\), \(m\le j<g\), varies between the local rules. The target high vector lies in their finite convex hull. If more than \(g-m+1\) mixture probabilities are positive, their high vectors augmented by a constant coordinate one are linearly dependent. Perturb the probability vector in that null direction in both signs to its first zero coordinate, as in the earlier support-reduction proof. At least one smaller-support vector still gives the same high target and mass one. Repeat. This produces the bound \(g-m+1\), valid over any ordered field and preserving all local rule constraints. In the degree-zero high space one component suffices.

Thus condition (3) needs at most \(g-m+1\) finite local rule vectors, each with at most \(k\) atoms; unused probabilities or atomic weights can be padded by zeros. The criterion is exact, not merely a necessary bound or a heuristic local quadrature ansatz.

For \(p=1\), the one-stage origin is exact with \(k=0\) as well. For \(p\ge2\), \(k=0\) is impossible by the chain order condition. The theorem is specific to the explicit class with all coefficients nonnegative. For a varying diagonal, additional self-stage correlations enter the local moment polynomial; the stated equivalence is not asserted without accounting for those correlations.
