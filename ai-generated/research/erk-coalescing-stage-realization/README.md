# Four explicit stages can approximate elementary weights that require arbitrarily many stages to match

**Theorem (real coefficients).** There is one fixed collection of elementary weights $w_*(\tau)$, of classical order exactly four, with the following property. For every $m\ge4$, the smallest number of explicit RK stages needed to **match these weights exactly on all rooted trees of order at most $m$ is $m$**. Nevertheless, four-stage fourth-order methods approximate them arbitrarily closely, simultaneously on any finite set of trees. Three stages cannot even approximate them through grade four. No ordinary finite-stage RK tableau, implicit or explicit, matches the whole collection.

Here $m$ means the order through which a **specified target** is reproduced. The target is not the exact ODE flow. In particular this theorem neither asserts that an $m$-stage method can attain classical order $m$ nor changes any minimum-stage bound for classical order. For $m=5$ it already shows that the ordinary attainable fifth-grade weight vectors of four-stage fourth-order tableaux do **not** form a closed subset of $\mathbb R^9$.

The construction comes from trying to minimize the [time-dependent boundary forcing error](../erk-accuracy-measures-dirichlet-order-reduction). We first show the limit exists, then identify the one family of trees that forces the stage count, and finally give matching tableaux. No numerical rank decision or polynomial optimization is needed.

## 1. A four-stage sequence whose elementary weights all converge

Use the family
$$
\begin{array}{c|rrrr}
0&&&&\\
t&t&&&\\
1/2&1/2-1/(8t)&1/(8t)&&\\
1&1/(2t)-1&-1/(2t)&2&\\\hline
&1/6&0&2/3&1/6
\end{array},\qquad t\ne0.\tag{1}
$$
The eight fourth-order conditions hold identically. For instance $\mathbf b^\top\! A^2\mathbf c=1/24$; all eight identities are checked in $\mathbb Q(t)$ by [the construction replay](../erk-accuracy-measures-dirichlet-order-reduction/order4_application.py).

Although entries of (1) diverge as $t\to0$, every elementary weight is a **polynomial** in $t$. To see this, consider the Butcher weight vector $\boldsymbol\Phi_\tau(A)$ of any tree. Its first component is one on the leaf and zero otherwise. Its second component is one on the leaf, $t^k$ on the tree whose root has $k\ge1$ leaf children, and zero on every other tree. Thus component 2 minus component 1 is divisible by $t$. For any such vector $\mathbf x$, the only divisions by $t$ in $A\mathbf x$ occur in
$$
 (A\mathbf x)_3=x_1/2+(x_2-x_1)/(8t),\qquad
 (A\mathbf x)_4=2x_3-x_1-(x_2-x_1)/(2t).\tag{2}
$$
Induction on the tree, using multiplication of child factors at the root, proves the assertion. Define the target by polynomial evaluation:
$$
 w_*(\tau)\coloneqq\left.\mathbf b^\top\boldsymbol\Phi_\tau(A)\right|_{t=0}.\tag{3}
$$
The specialization in (3) is of the **weight**, not the tableau. Already the four-vertex chain has weight $1/24$ for every member and for the target, but zero for every method with fewer than four explicit stages. This proves the two approximation statements in the theorem.

## 2. One sequence of trees gives the lower bound

Take the tree whose root has $k$ leaf children and extend it twice. It has order $k+3$ and elementary weight $\mathbf b^\top\!A^2\mathbf c^{\odot k}$.

![Three examples of the doubly extended trees with one, two and three leaf children; the limiting weights are 1/24, 0, 0.](witness-trees.svg)

In (1), $\mathbf b^\top\!A^2=(1/6-1/(24t),1/(24t),0,0)$. The indicated elementary weight is therefore $t^{k-1}/24$ for $k\ge1$. Its limiting value is
$$
 \begin{cases}
 1/24,&k=1,\\
 0,&k\ge2.
 \end{cases}\tag{4}
$$
At $k=2$ the exact-flow value would be $1/60$, so the target has order four, not five.

Suppose an $s$-stage explicit tableau matches the target through grade $m$. We already know $s\ge4$. Its first abscissa is zero; the last two components of $\mathbf b^\top\!A^2$ are zero by strict lower triangularity. Grouping equal nonzero abscissae therefore gives at most $r\le s-3$ distinct nonzero real numbers $\xi_1,\ldots,\xi_r$ and coefficients $d_j$ such that
$$
 \mathbf b^\top\!A^2\mathbf c^{\odot k}=\sum_{j=1}^r d_j\xi_j^k,\qquad k\ge1.\tag{5}
$$
If $s<m$, the trees for $k=2,\ldots,r+1$ all have grade at most $m$. By (4), their moments are zero. The matrix of these equations is a Vandermonde matrix times $\operatorname{diag}(\xi_1^2,\ldots,\xi_r^2)$, hence invertible. All $d_j$ vanish, contradicting the first moment $1/24$. If $r=0$, that contradiction is immediate. Thus $s\ge m$.

The same argument with **all** $k$ available excludes a single finite-stage implicit tableau as well: for that assertion the weaker bound $r\le s$ suffices. In particular the fifth-grade accumulation point is unattainable with four explicit stages; this is more than divergence of one poorly chosen representation.

## 3. Matching tableaux from polynomial interpolation

Let $n=m-3\ge1$ and choose $n+1$ distinct nodes $\xi_0=0,\xi_1,\ldots,\xi_n$. The derivative at zero of the interpolating polynomial determines weights $d_0,\ldots,d_n$ satisfying
$$
 \sum_{j=0}^n d_j\xi_j^k=\begin{cases}1,&k=1,\\0,&0\le k\le n,\ k\ne1.\end{cases}\tag{6}
$$
First evaluate $\mathbf K_0=f(\mathbf y)$, followed by $\mathbf K_j=f(\mathbf y+h\xi_j\mathbf K_0)$ for $1\le j\le n$. Set
$$
 \mathbf D\coloneqq\sum_{j=0}^n d_j\mathbf K_j,\qquad
 \mathbf K_{n+1}\coloneqq f\bigl(\mathbf y+h(\mathbf K_0/2+\mathbf D/8)\bigr),\qquad
 \mathbf K_{n+2}\coloneqq f\bigl(\mathbf y+h(2\mathbf K_{n+1}-\mathbf K_0-\mathbf D/2)\bigr).\tag{7}
$$
Use output weights $1/6,2/3,1/6$ on $\mathbf K_0,\mathbf K_{n+1},\mathbf K_{n+2}$. Equation (7) is an ordinary explicit tableau with exactly $n+3=m$ evaluations. We use the autonomous notation; the standard time-augmented formulation gives the corresponding abscissae.

Here is why it matches **through $m$**, rather than just through $m-1$. At an Euler sampling stage with abscissa $\xi_j$, a nonleaf tree contributes $\xi_j^k$ if it is a root with $k$ leaf children, and contributes zero otherwise. Thus (6) agrees with the $t\to0$ difference quotient in (2) on every child tree through order $n+1$. Consequently the two final stage weight vectors, and hence the output, agree on every tree through order $n+2$.

At order $n+3$ the only new potential discrepancy is on an extension $[u]$ with child $u$ of order $n+2$: every child of a non-unary tree has order at most $n+1$. Let $\delta$ be the discrepancy in applying (6) to that child. By (7) the two final-stage discrepancies for $[u]$ are $\delta/8$ and $-\delta/2$; the child weight at stage $n+1$ itself already agrees. Their weighted output cancels since $(2/3)/8-(1/6)/2=0$. This proves the upper bound.

For example, take the rational nodes $\xi_j=j/n$. On degree $n+1$ their first omitted moment is $(-1)^{n+1}\prod_{j=1}^n\xi_j\ne0$. The very tree in (4) with $k=n+1$ then distinguishes this constructed tableau at order $m+1$. The exact replay enumerates *every* target tree through grades $4$ to $12$ for the corresponding minimal constructions; the largest comparison checks 7,813 elementary weights exactly. The argument, not this finite enumeration, proves all grades.

## 4. What depends on the coefficient domain?

All target weights belong to $\mathbb Z[1/6]$. Over any field of characteristic other than two or three, the same Vandermonde lower bound holds. Whenever the field has at least $m-2$ elements, (6) can be formed on $m-2$ distinct nodes, giving again **minimum $m$ explicit stages**. This covers every characteristic-zero field, without an order or real closure assumption.

There is a sharp further distinction for a finite field of size $q$. If $q<m-2$, then $c_j^q=c_j$ at every stage, whereas (4) requires distinct values at $k=q$ and $k=1$, both within the requested grades. In this case **no tableau of any finite size, even implicit**, can match the target through $m$. At equality $q=m-2$ the explicit interpolant still works. The replay checks the last feasible grades $7,9,13$ over $\mathbb F_5,\mathbb F_7,\mathbb F_{11}$ respectively. In positive characteristic these are statements about the specified rooted-tree weights, not division by arbitrary tree factorials.

For a nonzero commutative ring with six invertible, reduction modulo a maximal ideal transfers the lower bound. The interpolation construction gives a sufficient upper bound if there exist $m-2$ nodes with pairwise unit differences (in particular if the needed integer denominators are units). We do not claim such nodes exist in every ring. Real coefficientwise convergence in Section 1 and polynomial specialization over other rings are different assertions.

## Interpretation in physical arithmetic

In the original four-stage algorithm, the combination $(\mathbf K_2-\mathbf K_1)/t$ at abscissa $t$ tends to $hDf(\mathbf y)f(\mathbf y)$, or $h(\partial_t f+D_{\mathbf y}f\, f)$ for a time-dependent problem. Replacing $\mathbf D$ in (7) by this exact directional derivative times $h$ gives a regular three-function-evaluation, **two-derivative** scheme. It is not an ordinary finite-stage RK tableau. This interpretation explains why all ordinary tree weights can have well-behaved limits while the implemented divided difference is numerically disastrous. For general background see [Butcher's algebraic theory of integration methods](https://doi.org/10.1090/S0025-5718-1972-0305608-0) and [Seal, Güçlü and Christlieb on multiderivative time integrators](https://arxiv.org/abs/1304.2817). No literature priority claim is made.

An independent implementation tested three analytic reference flows (nonlinear rotation, forced rational decay, quadratic forcing), with two time grids, six clock scales, and MPFR at 11, 24 and 53 significand bits. At 53 bits on the nonlinear rotation, after 64 steps with $t=2^{-56}$ the direct tableau was wrong by $2.49\times10^{-3}$. Rearranging the arithmetic to take a difference first reduced this to $2.84\times10^{-7}$. Supplying the analytic directional derivative gave $2.48\times10^{-9}$, the actual truncation scale, with same-method roundoff below $6.0\times10^{-16}$. At 256 bits the mathematical distance between the finite-$t$ and derivative-assisted answers was just $5.1\times10^{-26}$. These are diagnostic controls, not further independent application populations.

## Replay and verification scope

The proofs above are mathematical arguments; the supplied generic/finite replays use Python exact rational algebra, **not a Lean formalization**. Place beside the shared high-order tableaux. No data from external repositories are required for the controls.
```sh
python -B coalescing.py
python -B finite_fields.py
python -B derivative_control.py
```
The figure source uses the project's compact, bottom-rooted Forest style with no optional factorial labels.
