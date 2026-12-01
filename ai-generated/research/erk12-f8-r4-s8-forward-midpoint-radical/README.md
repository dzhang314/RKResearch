# An exact full-slot adjoint radical at the genuine forward midpoint

Use an exact degree-eleven scalar rule at eight distinct real
reverse nodes \(y_i\), including one origin \(y_0=0\).
Set \(x_i=1-y_i\), and require original nonzero masses
\(\lambda_i\), with no primal clock at \(0\) or \(d=1/2\).
In particular the actual reverse origin has \(x_0=1\)
and is among the eight live observations.
Let \(Q(Y)=\prod_i(Y-y_i)=Y Q_*(Y)\), where \(Q_*\)
uses the seven nonzero labels. Here define on **all eight**
actual scalar sites
\[
         R_i=\frac1{\lambda_i x_i(x_i-d)Q'(y_i)} .
\]
This is an actual nonzero scalar value at origin, not the
old \(B_j\) carrier with denominator \(y_i\).
All statements here are algebraic consequences of exact
quadrature, not hypotheses about ordinary ERK order.

Let \(G_5(X)\) be monic orthogonal of degree five for the
positive continuous weight \(W=X(1-X)\) on \([0,1]\).
It has root \(d=1/2\), and
\[
 q(X)=G_5(X)/(X-d)
     =(66X^4-132X^3+84X^2-18X+1)/66 .
\]
The exact five-dimensional moment form on degree at most four
with weight \(W(X)(X-d)\) has rank four and radical \(\mathbb Rq\).
Conceptually, a kernel polynomial \(q'\) would make
\((X-d)q'\) orthogonal to all degree at most four for \(W\).
The only such nonzero polynomial of degree at most five is a
multiple of the monic \(G_5\).
The exact checker independently verifies the matrix rank
and the one-dimensional null direction over the rationals.

On the seven nonzero scalar sites set
\(\mu_i=\lambda_i y_i x_i(x_i-d)\).
The diagonal form is invertible there; its restriction to
degree-at-most-four evaluation is the stated moment form
by exact quadrature (degree \(3+4+4=11\), origin absent
because of its \(y\) multiplier). Its orthogonal complement
has dimension two and consists of
\[
       p(y_i)/(\mu_i Q_*'(y_i)) = R_i p(y_i),\qquad
                                         \deg p\le1 .
\]
The equality uses \(Q'(y_i)=y_iQ_*'(y_i)\) on these actual
nonzero sites. Consequently there is a unique true affine
polynomial \(p\) with \(R_i p(y_i)=q(x_i)\) on these slots.
Equivalently
\(p(y_i)=\lambda_i y_i x_i G_5(x_i)Q_*'(y_i)\).
At \(s=1-d=1/2\), exact scalar quadrature and the
distinct-node partial fraction identity give
\[
 \frac{p(s)}{Q_*(s)}
 =\sum_{i\ne0}\frac{\lambda_i y_i x_iG_5(x_i)}{s-y_i}
 =\int_0^1 X(1-X)q(X)\,dX=\frac2{3465}\ne0 .
\]
The off-mesh guard ensures \(Q_*(s)\ne0\).
In particular this contact value is not an extra
quadrature parameter. The integral is nonzero also
by the positive Gauss cardinal norm at \(d\).
The checker verifies its exact rational value and that norm.

## Full eight-slot adjoint radical, including the actual origin

In the full eight-node value space consider the span of
the five vectors \(Y,Y^2,\ldots,Y^5\) and the three
vectors \(R,RY,RY^2\).
Their intersection as two subspaces is a line:
if \(Rp_2=Yq_4\) on all eight, the actual origin and
\(R_0\ne0\) imply \(p_2(0)=0\).
Divide by \(Y\) only at the seven nonzero sites.
Then \(R(p_2/Y)=q_4\) belongs to the degree-four
evaluation space and its diagonal orthogonal complement
just computed, so it is a multiple of \(q(1-Y)\).
Conversely the actual identity
\(R_i y_i p(y_i)=y_i q(1-y_i)\) extends to origin
because both sides are zero there.
The total test space therefore has dimension seven.

Its **unweighted full-slot adjoint radical** is
\[
                   K_i^*=\lambda_i x_i G_5(x_i).
\]
For the five pure moments this follows by degree-eleven
quadrature against \(W G_5\) times degrees zero through four.
For the three carrier tests, its dot products are
\(\sum_i q(x_i)y_i^j/Q'(y_i)=0\), \(0\le j\le2\), by
distinct-node interpolation through degree six.
It is not zero; in particular the original origin entry is
\(K_0^*=\lambda_0G_5(1)=\lambda_0/132\ne0\).
It spans the radical by the dimension argument.
This is the true punctured/full overlap, not a vector
with an adjustable or discarded zero-index coordinate.

## Replay

    sha256sum -c MANIFEST.sha256
    SYMPY_GROUND_TYPES=flint python3 -B moment.py

The replay uses exact polynomial integration and matrix rank.
Compatibility of this radical with actual rooted source
equations is a separate question.
