# Exact interpretation of factorial-relative residuals

**Theorem.** For a finite subtree-closed collection of rooted trees,
introduce a scalar coordinate $y_u$ for each tree $u$. Consider the
triangular system

$$
 \dot y_u=|u|\prod_{v\text{ a child subtree of }u}y_v,
 \qquad y_u(0)=0.
 \tag{1}
$$

The product retains child multiplicity. Its exact solution is
$y_u(x)=x^{|u|}$. For any Runge–Kutta tableau $(A,\mathbf b)$, explicit
or implicit, a single step from zero gives

$$
 y_u(h)=h^{|u|}\,u!\,\mathbf b^T\!\boldsymbol{\Phi}_u(A).
 \tag{2}
$$

If the method has order $p$, and $u$ has order $p+1$, then after $N$
equal steps to time 1 the error in coordinate $u$ is exactly

$$
 y_u^{\mathrm{RK}}(1)-1=N^{-p}
       (u!\,\mathbf b^T\!\boldsymbol{\Phi}_u(A)-1).
 \tag{3}
$$

**Proof.** The differential equation for $u$ depends only on smaller
trees, of total order $|u|-1$, so the proposed exact solution satisfies
each equation and the initial data. The stage equations are also
triangular in the coordinate index, independently of the pattern of
$A$.

Starting at zero, induction on tree size gives the vector of stage
values in coordinate $u$ as $h^{|u|}u! A\boldsymbol{\Phi}_u(A)$.
Indeed, each child subtree $v$ contributes stage values
$h^{|v|}v! A\boldsymbol{\Phi}_v(A)$; the componentwise product and the
factor $|u|$ produce $h^{|u|-1}u!\boldsymbol{\Phi}_u(A)$ as the stage
derivative vector. This proves (2).

More generally, start at arbitrary fixed coordinates. The same
induction proves the stage values for $u$ are polynomials in $h$ of
degree at most $|u|$, with the coefficient of $h^{|u|}$ unchanged:
multiplication of child stage polynomials at total degree $|u|-1$
can use only their highest-degree coefficients. The coordinate's
output increment is likewise a polynomial of degree at most $|u|$,
with coefficient of $h^{|u|}$ given by
$u!\mathbf b^T\!\boldsymbol{\Phi}_u(A)$. The exact flow coordinate is
a polynomial in $h$ of degree at most $|u|$ from every fixed initial
state, with top coefficient 1, by induction and integration of (1).

By order $p$, the coefficients of the step defect through degree
$p$ vanish. Thus in coordinates of order at most $p$, the numerical
map equals the exact flow; in coordinates of order $p+1$, its
difference from that flow is precisely

$$
 h^{p+1}(u!\,\mathbf b^T\!\boldsymbol{\Phi}_u(A)-1).
 $$

This defect does not depend on the starting coordinates. Every step
preserves exactness of the lower coordinates. The update of a
coordinate of order $p+1$ is a translation in its own initial value,
depending only on the lower coordinates, so its one-step errors add
with no propagation factor. Equation (3) follows by summing $N$
steps of size $1/N$. $\square$

Taking the collection to consist of all trees through grade $p+1$
makes the vector of terminal errors on grade $p+1$ exactly $N^{-p}$
times the vector of factorial-relative principal residuals. Its
maximum absolute coordinate and Euclidean norm are precisely
the relative max and relative L2 scores multiplied by $N^{-p}$.
At the final time every exact coordinate equals 1.

Conventional B-series coefficient norms can be recovered by explicitly
weighting those coordinates by $1/(u!\sigma(u))$. This gives a natural
test-problem interpretation of the normalization distinction.

These are manufactured diagnostics, not independent application
problems or a justification for equal weighting of tree directions in
ordinary applications. The proof uses the ordinary order theorem over
the reals. No new application data or Lean claims are made here.
