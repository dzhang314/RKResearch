# The forced off-repeat hull is impossible also at the old endpoint share

This is the missing \(s=1\) case of the
[finite proper-share scalar test](../dirk14-degree-eight-five-measured-one-share-off-repeat-scalar-cap/README.md)
for the fixed exact asymmetric old bank. Here the shared
new row is at \(X=1\), the numerical clock of the
physical old origin; it is not a repeated *off* origin
at \(X=0\). The order-fourteen condition is not required
to place exterior clocks within the integration interval.

The
[proper off-repeat chronology](../dirk14-degree-eight-five-measured-one-share-proper-repeat-chronology/README.md)
uses a nonzero measured shared \(s\), not \(s\ne1\),
and the original signed scalar support count still
uses the one numerical endpoint at \(1\).
It gives the nonzero repeated off clock \(r=2s\), the
first live proper singleton off \(y=4s\), and a live
singleton off origin. At the endpoint share, the fixed
distinct hull therefore includes the five old measured
sites and \(0,2,4\). These are pairwise distinct on the
verified old box, with separations greater than \(0.01\).
Write
\[
          H(X)=B(X)X(X-2)(X-4).
\]
There are exactly two further distinct off labels, so
the monic full numeric hull is \(H(X)R_2(X)\) with
\(R_2\) monic of degree two. Scalar order thirteen
requires that its integrals against \(1,X,X^2,X^3\)
vanish. Write \(m_j=\int_0^1 H(X)X^j\,dX\).
The \(4\)-by-\(3\) matrix \((m_{i+j})_{0\le i<4,0\le j<3}\)
would have the nonzero monic coefficient vector in
its kernel. But all four of its three-row minors
are guarded away from zero; the first is in
\((8.697,8.698)\,10^{-16}\).
Thus the old endpoint share cannot realize the
forced geometry. No individual or pooled numerical
weight needs to be nonzero for the scalar veto.

    sha256sum -c SHA256SUMS
    PYTHONDONTWRITEBYTECODE=1 SYMPY_GROUND_TYPES=flint python -B replay.py | diff -u expected.txt -
