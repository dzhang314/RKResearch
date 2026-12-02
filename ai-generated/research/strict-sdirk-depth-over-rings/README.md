# Exact strict SDIRK depth over commutative rings

This extends the [fixed-diagonal field theorem](../strict-sdirk-dependency-depth/PROOF.md) to every nonzero commutative unital ring in which $p!$ is invertible, including rings with zero divisors. The stage count is unrestricted. The proof is written; the accompanying finite examples are exact arithmetic checks, not a Lean formalization.

Fix $p\ge2$ and a nonzero common diagonal $\gamma$. Depth counts off-diagonal dependency edges; the number of sequential layers is depth plus one. Define
\[
D_n(X)\coloneqq\sum_{k=0}^n\binom nk\frac{(n+1)!}{(k+1)!}(-X)^{n-k}.
\tag{1}
\]
The least depth of an exact-order-$p$ strict SDIRK tableau is $p-2$ if $D_{p-1}(\gamma)=0$, and $p-1$ otherwise. The same minimum holds when counting only paths ending at a stage with nonzero output weight.

## Lower bound

The size-$p$ chain condition already forces $p!$ to be a unit in any ring admitting order $p$. Write $A=\gamma I+N$, with $N$ strictly lower triangular. The chain conditions through size $n+1$ give
\[
(n+1)!\,\mathbf b^T\! N^n\mathbf 1=D_n(\gamma).
\]
If there is no path of length $n$ ending at a stage with nonzero output weight, the left side vanishes. Coefficient comparison in (1) gives $D_0=1$, $D_1=1-2X$, and
\[
D_n(X)=(1-2nX)D_{n-1}(X)-n(n-1)X^2D_{n-2}(X).
\]
Consecutive values among $D_0(\gamma),\ldots,D_{p-1}(\gamma)$ cannot both vanish. A zero value first shows $\gamma$ is a unit, since $D_n(0)=1$. The recurrence can then be used backwards: the coefficients $n(n-1)\gamma^2$ are units, and descending would force $D_0(\gamma)=0$. Thus depth cannot be less than $p-2$, and depth at most $p-2$ requires the specified zero.

## Construction

To attain depth at most $d$, take one stage for each isomorphism class of rooted trees of order at most $p$ and height at most $d$. Order the stages by tree order. For trees $u,v$ indexing stages, let $N_{uv}$ count the branches of $u$ isomorphic to $v$. Every strict dependency increases height, so no path has length greater than $d$.

The $t,u$ entry of the matrix of Butcher weight vectors for $N$ counts root-preserving maps from $t$ to $u$ that take each child to a child of its parent's image. Such a map factors through its image, an ancestor-closed rooted subtree of $u$. Count the surjections onto each possible image class up to automorphisms of the image, and multiply by the count of injections from that class into $u$. This factors the matrix into a lower triangular matrix with diagonal 1 and an upper triangular one with diagonal the rooted-tree automorphism orders. Indeed, among trees of the same order such surjections and injections are isomorphisms, and the action on surjections is free. The stage set contains every image class that can arise. Each automorphism order divides $(p-1)!$ by its faithful action on the nonroot vertices.

Moving from $N$ to $A=N+\gamma I$ replaces each row by itself plus a linear combination of rows of smaller order: choosing the diagonal term on any nonempty set of edges contracts those edges. Contractions do not increase height and are still in the stage set. The determinant therefore remains a unit. Solving for the output vector enforces the elementary weights independently on the whole stage set.

- **If $D_{p-1}(\gamma)=0$**, take $d=p-2$. The only omitted tree of order at most $p$ is the size-$p$ chain. The smaller chain equations and $N^{p-1}=0$ show that its factorial-normalized residual is $-D_{p-1}(\gamma)$, so it is also satisfied. Order $p+1$ is impossible at this depth: were it satisfied, $(p+1)!$ would be a unit and the lower bound would require depth at least $p-1$.
- **Otherwise**, take $d=p-1$. Include one additional stage, the size-$(p+1)$ bush. The enlarged set stays closed under contractions and images, and the added automorphism order is $p!$, still a unit. Set that bush's elementary weight to zero while prescribing all conditions through order $p$. Its normalized residual is $-1$, so the method has exact order $p$. This construction does not require $\gamma$ to be a unit.

## Order nine

The [13-stage construction](../sdirk-nine-thirteen-real-upper/README.md) has eight successive blocks. If $q$ is its degree-eight parameter, then $\gamma=(7q+2)^{-1}$. The polynomial defining $q$ in the archive is $8!L_8^{(1)}(7q+2)/7$. Thus the tableau attains both the physical stage minimum (13) and the sequential layer minimum (eight) over the reals and over the [fields carrying the verified specializations](../sdirk-nine-thirteen-finite-fields/README.md). The two minima are distinct objectives; the all-order construction above does not minimize the physical stage count.

The Laguerre condition for linear order and parallel-stage lower bounds have prior literature, including [Kiehl](https://doi.org/10.1016/0168-9274(95)00071-2). See the linked field theorem for background and rational-versus-real consequences. The extension here uses the integer recurrence and a single finite tree-indexed matrix to avoid assuming that nonzero elements are invertible.

Run `node replay.js` to reproduce the exact determinant and rooted-tree checks at orders two through seven over prime fields and modulo 121. The final test is a case where the omitted chain is the sole failing order-five condition.
