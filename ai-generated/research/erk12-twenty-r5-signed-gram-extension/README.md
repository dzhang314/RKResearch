# Sign-independent two-coordinate Gram for the seven-interior receiver argument

This strengthens the Gram step of the
[live-cubic](../erk12-twenty-r5-positive-live-cubic-veto) and
[dead-cubic](../erk12-twenty-r5-dead-cubic-full-H-veto) arguments.
Their scope extends from positive interior quadrature to any seven
distinct, live nonendpoint labels in an exact degree-eleven rule
with the additional origin, all other forward/old-bank/physical
hypotheses unchanged. No scalar mass sign or interior bound is
needed for the stronger Gram step. It does not close the separate
dead-cubic, three-dimensional forward/lower-quartic-rank chart.

## Original scalar masses and the fixed moment space

Let the seven nonendpoint nodes be distinct real \(y_i\), all
different from \(0,1\), with nonzero actual scalar masses
\(\lambda_i\). Retain exact degree-eleven scalar quadrature,
including its other actual node at \(0\). Put
\[
 \mu_i=\lambda_i y_i^2(1-y_i),\qquad
 Q(Y)=\prod_i(Y-y_i),\qquad
 \nu_i=\frac1{\mu_i(Q'(y_i))^2}.
\]
Some \(\mu_i\) or \(\nu_i\) may be negative. On actual seven-node
vectors use the nondegenerate diagonal bilinear form
\(\langle v,w\rangle_\mu=\sum_i\mu_i v_iw_i\).
Let \(U\) be the rank-five evaluation space of polynomials
of degree at most four. For \(p,q\) in that polynomial space
the **actual quadrature** gives
\[
 \langle p(y),q(y)\rangle_\mu
     =\int_0^1 Y^2(1-Y)p(Y)q(Y)\,dY .
\]
The origin contributes zero. The degree is at most \(3+4+4=11\),
so no unearned degree-twelve integration is invoked.
This fixed integral is positive definite over the reals. It is
not asserted that the actual full seven-node diagonal form
is positive definite. In the degree-four monomial basis the
exact integral matrix has entries
\[
           H_{ij}=\frac1{(i+j+3)(i+j+4)},\qquad 0\le i,j\le4 .
\]
Its determinant is \((2^{15}3^9 5^5 7^5 11^2)^{-1}\), checked
without floating point by the supplied replay.

Since \(U\) is nondegenerate, its two-dimensional orthogonal
complement in the full invertible diagonal form is itself
nondegenerate. For any affine polynomial \(p(Y)\), the vector
\[
             w_p(i)=p(y_i)/(\mu_i Q'(y_i))
\]
lies in that complement: its pairing with \(q(y)\) is
\(\sum_i(pq)(y_i)/Q'(y_i)=0\) for \(\deg q\le4\)
by the distinct-node degree-five barycentric identity.
The two independent affine polynomials give the entire
complement by dimension. Its form on \(w_p,w_q\) is exactly
\(\sum_i\nu_i p(y_i)q(y_i)\). Hence the small affine Gram form
used by the original adjoint argument is nondegenerate, independent
of the signs or exterior positions of the original masses/nodes.

## Consequences and limitations

In the live-cubic proof the two original paired trees make the
actual affine adjoint numerator orthogonal to the entire small
space for \(I_1h=0\); invertibility, not positivity, gives zero.
The final root-multiplicity argument needs only
\(x_p,x_s\notin\{0,1\}\) and distinct. It survives exterior nodes.

In the dead-cubic proof the same nondegenerate form pairs the
actual affine adjoint numerator with the true affine primitive
carrier. The injection from the last-two physical columns,
its dimension argument, and the first-two primitive obstructions
only use nonzero masses and distinct nonendpoint nodes.
Thus both the full-forward-rank result and its separate
full-quartic-rank corollary extend without signs. The packet does
not change either of those rank requirements.

The **Gram lemma itself** is algebraic over characteristic zero
(or characteristic larger than eleven, with the same distinct
and nonzero hypotheses): use the stated rational integral
moments and their determinant instead of a positivity argument.
This makes no new claim that any of the real tableaux or
particular forward source fixtures specialize at every prime.
All statements remain scoped to the same original scalar-node/
old-decoder architecture, not a global real ERK12 bound.

## Replay

    sha256sum -c MANIFEST.sha256
    python3 -B moment.py

Only standard-library exact fractions are used.
