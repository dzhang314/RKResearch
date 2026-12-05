# A minimax interpretation of the conventional principal error norm

Let a Runge–Kutta method have order $p$, and put $n=p+1$.
Write its conventional principal coefficient at a rooted tree $t$ as

$$
 e_t\coloneqq\frac{\mathbf b^T\!\boldsymbol\Phi_t(A)-1/t!}{\sigma(t)}.
 \tag{1}
$$

Here $\sigma(t)$ is the tree symmetry factor. At a point $x$, its
principal local error vector is $\sum_{|t|=n}e_t F_t(x)$, where $F_t$
is the elementary differential.

**Theorem.** Fix nonnegative derivative bounds $m_0,\ldots,m_{n-1}$.
Over all finite-dimensional real normed spaces and smooth autonomous
vector fields satisfying $\|D^k f(x)\|\le m_k$ at the expansion point,
with induced multilinear operator norms (including $D^0 f=f$), the
exact supremum of the norm of the principal local error vector is

$$
 \sum_{|t|=n}|e_t|\prod_{v\in t}m_{\deg^+(v)}.
 \tag{2}
$$

The upper bound follows by induction on the tree, using the operator
norm bound at each vertex, then the triangle inequality.

For equality, take the finite-dimensional $\ell^1$ space with basis
$\mathbf e_t$ indexed by all rooted trees of order at most $n$. For
$k\ge1$, define symmetric multilinear maps $T_k$ on basis tuples by

$$
 T_k(\mathbf e_{t_1},\ldots,\mathbf e_{t_k})
 \coloneqq
 \begin{cases}
 m_k\mathbf e_{[t_1,\ldots,t_k]},&1+\sum_i|t_i|\le n,\\
 0,&\text{otherwise}.
 \end{cases}
 \tag{3}
$$

Let $T_0=m_0\mathbf e_\bullet$. Each map has induced operator norm at
most $m_k$, since the norm of its value on every basis tuple is at most
$m_k$ and the input norms are $\ell^1$. The polynomial vector field

$$
 f(x)\coloneqq\sum_{k=0}^{n-1}\frac{1}{k!}T_k(x,\ldots,x)
 \tag{4}
$$

has precisely these derivatives at zero. The elementary differential
recursion gives $F_t(0)=\mathbf e_t\prod_{v\in t}m_{\deg^+(v)}$.
The terms of the principal error occupy distinct coordinates, so its
$\ell^1$ norm is exactly (2). This proves attainment, including zero
derivative bounds.

## A scale-based class

If the derivative bounds take the dimensionally natural form
$m_k=F/L^k$, with $F,L>0$, each tree of order $n$ contributes the same
factor $F^n/L^{n-1}$, since the sum of outdegrees is $n-1$. Thus the
conventional principal $\ell^1$ norm, $\sum_t|e_t|$, is exactly the
minimax principal local-error constant after this common scale is
removed.

This conclusion requires the stated pointwise derivative class and
allows arbitrary finite dimension and norm. In particular the sharp
example uses the state $\ell^1$ norm; equality is not asserted for a
fixed Euclidean dimension or for globally uniform derivative bounds.
The theorem is not a finite-step error bound, nor an empirical ranking
of practical systems. It does not establish any unique intrinsic
normalization without choosing a class of vector fields and a norm.
Unlike a coordinate-rescaled manufactured tree ODE, the motivation
here starts with independently interpretable derivative bounds.
