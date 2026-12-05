# An exact test-problem interpretation of relative principal residuals

The factorial-relative residual of an elementary weight has an exact
ODE interpretation, rather than only a relative normalization
convention. Index coordinates by rooted trees, with

$$
 \dot y_u=|u|\prod_{v\text{ a child subtree of }u}y_v,\qquad y_u(0)=0.
$$

The exact solution is $y_u(x)=x^{|u|}$. A Runge–Kutta method of order
$p$ (explicit or implicit), taking $N$ equal steps to time 1, has
terminal error in each grade-$p+1$ coordinate

$$
 y_u^{\mathrm{RK}}(1)-1=N^{-p}
        \bigl(u!\,\mathbf b^T\!\boldsymbol{\Phi}_u(A)-1\bigr).
$$

The relative principal max and L2 scores are therefore exactly the
terminal absolute max and L2 errors of this grade of the manufactured
system, multiplied by $N^p$. Each exact terminal coordinate is 1;
the conventional symmetry-normalized residual corresponds to
explicitly weighting the coordinate by $1/(u!\sigma(u))$.

See [the proof](../erk-accuracy-equal-stability-polynomial-high-orders/canonical-tree-tests.md).
The new high-order equal-stability-polynomial study provides additional
actual ODE evidence in the linked packet. The manufactured triangular
test is a canonical diagnostic, not an independent application
population or a proof that relative max or L2 predicts all practical
errors. The scorecard's existing separation of exact principal defects,
format coefficient leakage and implementation arithmetic is unchanged.

For positive step lengths $h_1,\ldots,h_N$ summing to $T$, the
grade-$p+1$ coordinate error is exactly its factorial-relative residual
times $\sum_i h_i^{p+1}$. Jensen's inequality gives
$\sum_i h_i^{p+1}\ge T^{p+1}/N^p$, with equality precisely for uniform
steps.

This interpretation does not distinguish the normalization intrinsically
among all ODEs. Indeed, scaling each state coordinate by
$1/(u!\sigma(u))$ produces a corresponding manufactured ODE whose
absolute terminal error is proportional to the conventional
symmetry-normalized principal coefficient. Unit exact terminal values
make the unscaled choice a convenient relative-error diagnostic; a
preferred weighting for general applications would require independent
theoretical assumptions or empirical evidence.
