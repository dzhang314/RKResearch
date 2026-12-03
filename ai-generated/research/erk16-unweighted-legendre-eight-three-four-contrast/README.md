# Two unweighted reverse stops on the eight-node Legendre grid

Let \(K\) have characteristic zero or \(103\). Let \(D\) be the
monic shifted Legendre polynomial of degree eight on \([0,1]\)
for the ordinary unweighted scalar integral. Suppose a set
\(M\) of three or four distinct roots of \(D\) contains \(a\),
and \(Q\ne0\) has degree at most five and vanishes on all
the roots of \(D\) outside \(M\). Then the two equations
\[
                  I_{0,a}(Q)=I_{0,a}(YQ)=0
\]
are impossible. These are **unweighted** reverse stops.
Integrals denote formal polynomial primitives over the
field. This is a scalar certificate, not a statement
that a particular tableau has an eight-node output pool.

Write \(Q_0=D/\prod_{u\in M}(Y-u)\), which is monic.
For \(|M|=3\), \(Q\) is a nonzero scalar multiple of
\(Q_0\), so the two integrals of \(Q_0\) and \(YQ_0\)
cannot both be zero. For \(|M|=4\) the coefficient
vector of \(Q\) in \(Q_0,YQ_0\) must be killed by
the matrix
\[
                \begin{pmatrix}
                I_{0,a}(Q_0)&I_{0,a}(YQ_0)\\
                I_{0,a}(YQ_0)&I_{0,a}(Y^2Q_0)
                \end{pmatrix}.
\]
We exclude vanishing of its determinant.

The replay uses the exact coefficients
\((-1)^j\binom{8}{j}\binom{8+j}{j}\), \(0\le j\le8\),
of the shifted Rodrigues polynomial before monic
normalization. It checks the eight unweighted
orthogonality moments and the distinct geometric
roots, avoiding zero and one, in the degree-six
splitting field at \(103\). It checks all 168
three-element supports with one selected stop
and all 280 four-element supports with one selected
stop. An independent check at \(127\) uses its
degree-two splitting field and the same full coverage.

For transfer to characteristic zero, work over
\(\mathbf Z_{(103)}\). Successively adjoin the
ordered roots of \(M\) from the monic \(D\) and
its successive monic divided remainders. This
is a finite free ordered-root algebra; its
specialization over the splitting field at
\(103\) is the product over all ordered tuples
of distinctly chosen roots, since the reduction
of \(D\) is simple. The exact test says that the
two integral entries (for three labels), or
the determinant (for four), generate the unit
ideal in that product. By faithful field
extension this also holds before adjoining the
splitting field. Lift a combination equal to one
modulo \(103\). Its multiplication determinant
is a unit over the local base, so the combination
itself is a unit in the ordered-root algebra.
It remains a unit at every characteristic-zero
root tuple. There is no assumed good reduction
of a tableau or of its actual output coefficients.

For the scalar application, degree-fifteen
Gaussian quadrature at these eight roots is an
exact algebraic identity: divide a polynomial
of degree at most fifteen by \(D\), use
orthogonality for the quotient of degree at most
seven, and interpolate the remainder. The
ordinary cardinal weights are all nonzero in
the stated domains. One way to see this is that
a zero cardinal weight would make the nonzero
cardinal polynomial orthogonal to every
degree-seven polynomial by the just-proved
quadrature, contradicting the paid unweighted
Cauchy Gram. The denominator bounds in this
paragraph are through sixteen.

Run with Python and python-flint:

    python3 replay.py
