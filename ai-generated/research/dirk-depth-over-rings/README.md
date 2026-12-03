# The exact sequential layer count for DIRK

Over any nonzero commutative unital ring in which $p!$ is a unit, an exact order-$p$ DIRK tableau needs and admits **$\lceil p/2\rceil$ sequential layers**. The diagonal may vary or contain zeros. The number of physical stages is unrestricted.

An edge $j\to i$ means $j<i$ and $A_{ij}\ne0$. The number of layers is one more than the maximum path length in edges. The lower bound still holds if only paths ending at a stage of nonzero output weight are counted. Order is expressed by the factorial-normalized rooted-tree equations.

## Lower bound: one commutator

Write $C=\operatorname{diag}(A\mathbf1)$ and $R=AC-CA$. Every nonzero entry of $R$ is on a strict dependency edge: entry $ij$ is $A_{ij}(c_j-c_i)$, and the diagonal cancels.

On a Butcher weight vector, $A$ extends its rooted tree and $C$ takes its rooted sum with $[\bullet]$. Consequently $R^m\mathbf1$ is a linear combination of Butcher weight vectors for trees of size $2m+1$. In the exact polynomial model those two operations are integration from zero, $J$, and multiplication by $X$. Their commutator is $-J^2$, since
\[
 J(Xf)(X)-XJf(X)=-\int_0^X (X-t)f(t)\,dt.
\]
The elementary weight is the integral of the model on $[0,1]$. This follows from the rooted recursion: a tree $t$ has model $|t|X^{|t|-1}/t!$. Hence order at least $2m+1$ gives
\[
 (2m+1)!\,\mathbf b^T\!R^m\mathbf1=(-1)^m.
\]
The calculation is rational with all denominators invertible under the stated assumption, so the identity also holds over rings with zero divisors. If there were no path of length $m$ ending at an output stage, the left side would vanish by matrix multiplication. With $m=\lfloor (p-1)/2\rfloor$ this is the required lower bound. For $m=0$, consistency supplies a nonzero output stage.

## Even order: implicit-midpoint extrapolation

For order $2m$, use independent blocks indexed by $n=1,\ldots,m$. Block $n$ composes $n$ implicit-midpoint substeps of step size $h/n$. The diagonal is $1/(2n)$, every strictly earlier coefficient within the block is $1/n$, and every output weight is $1/n$ before extrapolation. Combine the blocks using Lagrange interpolation at zero on the nodes $n^{-2}$. The blocks run in parallel and the longest one has $m$ stages. The total number of physical stages is $m(m+1)/2$.

To justify the order, work first over the rationals with formal power series. The implicit-midpoint step changes to its inverse when $h$ changes sign, so the logarithm of its pullback is $hL_1+h^3L_3+\cdots$, with $L_1$ the derivative along the vector field. Composing $n$ steps of size $h/n$ gives the exponential of $hL_1+h^3n^{-2}L_3+\cdots$. Thus its coefficient at $h^k$ is polynomial in $n^{-2}$ of degree at most $\lfloor(k-1)/2\rfloor$: a product with $j\ge1$ factors of total order $k$ carries degree $(k-j)/2$. Evaluating at zero through order $2m$ gives the exact flow's coefficients. Equivalently, this gives the rooted-tree equations through $2m$: applying the formal identity to the coordinate functions gives the method's series, and the rooted elementary differentials at each order are independent when tested on polynomial vector fields of arbitrary dimension. For example, assign one coordinate per vertex of a given target tree, make its vector-field component the product of the coordinates at its children, and evaluate at the origin; its root component separates that tree from other classes of the same order.

The tableau lies in $\mathbb Z[1/(2m)!]$: interpolation differences factor as $(j-i)(j+i)/(i^2j^2)$ and all nonzero integer factors have magnitude at most $2m$. Therefore the polynomial order equations transfer to every ring inverting $(2m)!$. The lower bound at order $2m+1$ forces the constructed tableau to have exact order $2m$.

## Odd order: scaling and interpolation

The [embedded midpoint construction](../dirk-depth-path-and-odd-embedded/README.md) gives a smaller exact odd-order witness with the same minimum depth and \(m(m+3)/2\) stages.

Let $p=2m-1\ge3$. Since $2m=2\cdot m$, inverting $p!$ also inverts $(2m)!$. Use the even-order construction above as a base. For each $\alpha\in\{2,\ldots,p+1\}$ take an independent copy with both $A$ and $\mathbf b$ multiplied by $\alpha$. Let $\ell_\alpha$ be the Lagrange cardinal polynomial at that node and multiply the copy's output weights by $\ell_\alpha(1)/\alpha$. All these factors are defined over the same ring.

A tree of size $k$ scales by $\alpha^k$. Through $p$, the combined elementary weights are therefore exact by interpolation of $X^{k-1}$ at one. At size $p+1$, the interpolating polynomial for $X^p$ differs from it by minus the monic nodal polynomial; the normalized residual is
\[
 -\prod_{\alpha=2}^{p+1}(1-\alpha)=p!\ne0 .
\]
The copies preserve $m$ sequential layers. For $p=1$, explicit Euler has exact order one and one layer.

## Scope and replay

These bounds concern parallel depth, not the minimum physical stage count. Compare the [fixed-diagonal SDIRK depth theorem](../strict-sdirk-depth-over-rings/README.md), where one cannot in general use different midpoint substep sizes across independent blocks. At order nine, for example, ordinary DIRK needs five layers, whereas strict SDIRK needs eight layers over the reals when the diagonal is chosen optimally.

Parallel-stage lower bounds are studied by [Kiehl](https://doi.org/10.1016/0168-9274(95)00071-2); midpoint extrapolation is classical [Deuflhard](https://doi.org/10.1137/1027140). The proof above records the commutator argument and exact-order attainment under the factorial-unit hypothesis. This is a written proof, not yet a Lean theorem.

Run `node replay.js` for all rooted-tree conditions at orders two through nine over $\mathbb F_{193}$ and $\mathbb Z/121\mathbb Z$. It also checks the next odd-order chain defect and the vanishing commutator power at the constructed depth.
