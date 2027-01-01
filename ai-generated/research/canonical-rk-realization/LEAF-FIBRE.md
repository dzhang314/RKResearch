# The single exceptional grade in a full rooted series

Fix a realizable, nonzero collection of elementary weights on all nonleaf trees over a field. By [tail rigidity](ROOTED-TAIL-RIGIDITY.md), the same collection is determined by any tail of the series. How much does specifying the missing leaf weight affect the minimum number of stages?

**Theorem.** Among unrestricted tableaux, or among lower triangular tableaux, the minimum width as a function of the specified leaf weight is either constant, or has one exceptional value at which the width is one smaller. Among explicit tableaux, whenever the nonleaf data are explicitly realizable, the width is constant. For tableaux with invertible stage matrix (including strict SDIRK over a field), the nonleaf data themselves determine the leaf weight, so there is no free parameter.

## Explicit tableaux

Every nonempty explicit tableau has a zero first row. Changing its first output coefficient changes only the leaf weight, by an arbitrary prescribed scalar. Thus a minimum-width realization for one specified leaf weight gives a realization of the same width for any other. Interchanging the two leaf weights proves equality of their minimum widths. This argument works over arbitrary commutative rings as well.

## Unrestricted and lower triangular tableaux

Use the [canonical minimal realization theorem](PROOF.md), including the fact that a minimal tableau has distinct complete stage profiles and no invisible stage classes. Choose the smallest width $r$ over all possible leaf weights, and a minimal tableau of that width, with leaf weight $\lambda_0$.

If this tableau has a stage whose weight vector coordinate vanishes on every nonleaf tree, changing that stage's output weight realizes every leaf value at width $r$, and the minimum is constant.

Otherwise append one isolated zero row and column with output weight $\lambda-\lambda_0$. This realizes any different leaf value $\lambda$ at width $r+1$ and remains lower triangular if the original was. All its stage profiles are distinct: the added stage is the only one whose nonleaf profile is identically zero. Every old stage remains visible because its old output paths are unchanged. The added stage is visible because its weight is nonzero. The canonical theorem therefore makes this enlarged tableau minimal. Consequently the width is $r+1$ at every $\lambda\ne\lambda_0$.

For example, the one-stage tableau $A=(2)$ with output weight $3$ has nonleaf elementary weights $3\cdot2^{|t|-1}$. At leaf weight $3$ its minimum width is one. For any other leaf weight $\lambda$, the two-by-two rooted-sum context matrix on the leaf and the order-two tree is

$$\begin{pmatrix}\lambda&6\\6&12\end{pmatrix}.$$

Its determinant is $12(\lambda-3)$, certifying a floor of two over the rationals. Adding the isolated zero stage attains it.

## Invertible matrices

Even the tall-tree part of the nonleaf data suffices here. For two tableaux with invertible matrices, form their block direct sum $D$, with output vector $\mathbf w$ obtained by negating the second output. The difference of the tall-tree weights of order $k+1$ is $\mathbf w^T D^k\mathbf1$.

If $D$ has size $m$, its characteristic polynomial has nonzero constant coefficient. By Cayley--Hamilton these differences satisfy its order-$m$ recurrence, and hence $m$ consecutive vanishing differences, at any positive index, force the zeroth difference to vanish by backward induction. That zeroth difference is the difference of leaf weights.

Thus agreement on a sufficiently long block of late tall trees determines leaf agreement, without assumptions on other rooted trees. The argument works over any commutative ring in which both matrices are invertible, since the constant coefficient is then a unit. In particular it applies to lower triangular matrices with unit diagonals. It does not require a common diagonal.

These are written consequences of the existing canonical realization and moment-recurrence arguments. No finite-order stage floor is claimed.
