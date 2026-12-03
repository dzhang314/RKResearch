# Five distinct off labels are necessary for the fixed five-measured old hull

This is a real degree-thirteen **scalar** filter for the
[exact asymmetric supported old bank](../dirk14-degree-eight-five-measured-supported-old/README.md).
The old five measured numerical labels, including the
physical old origin \(X=1\), are fixed to that guarded
real box. All old output is supported on the measured
labels. No special property or even nonzero value of
an individual output weight is imposed. The filter
does not use new causality, new matrix entries, or any
claim that an order-fourteen tableau has been built.

Let \(B\) be the monic measured hull in reflected
coordinates \(X=1-c\), and define
\[
                L_j=\int_0^1 B(X)X^j\,dX .
\]
The exact outward replay of the published old root
proves the signed (not positive Gram) Hankel bounds
\[
 \begin{split}
  9.144\,10^{-22} &< \det(L_{i+j})_{0\le i,j<4}
                                  <9.145\,10^{-22},\\
  -5.105\,10^{-27} &< \det(L_{i+j})_{0\le i,j<5}
                                  <-5.104\,10^{-27}.
 \end{split}
\]
It reconstructs \(B\) from the original physical
measured clocks and checks both nonzero determinants
using independent outward Leibniz sums.

## The minimum number of off labels

Suppose the distinct actual new numerical labels
off \(B\) number at most four. Take their full
distinct hull and multiply by a monic power of
\(X\) to give a monic polynomial \(Q\) of degree
four. Then \(BQ\) vanishes at every physical
weighted stage, including arbitrary old/new
coincidences, canceled numerical pools, and zero
individual weights. Scalar degree-thirteen
quadrature makes the integrals of \(X^jBQ\)
zero for \(0\le j\le4\) (degree \(5+4+4=13\)).
The resulting square homogeneous system has the
nonzero coefficient vector of monic \(Q\) in
its kernel, contradicting the strict \(5\)-square
bound. Thus at least five distinct numerical
new labels off the measured hull are needed.

In particular in a seven-physical-new-row fold
there may be at most two **physical shared rows**.
Two physical shares may have one or two distinct
shared numerical labels. An overlap with an
unmeasured zero-weight old row is not a measured
share in this statement.

## Exactly five off labels: the actual affine hull pencil

Here the full distinct monic off hull \(Q_5\)
has degree five. Its four true necessary moments
are
\[
                    \sum_{k=0}^5 [X^k]Q_5\,L_{j+k}=0
                           \qquad(0\le j\le3).
\]
Conversely fix the coefficient \(\eta=[X^4]Q_5\)
and its leading coefficient one. The nonzero
\(4\)-square provides a unique solution for the
remaining coefficients. Thus the exact pencil is
\(Q_5=U+\eta V\), with monic \(U\) of degree five
and zero \(X^4\)-coefficient, and monic \(V\) of
degree four, given by the two linear solves
\[
 (L_{i+j})_{i,j<4}\,U_{0:3}=-(L_{i+5})_{i<4},
 \qquad
 (L_{i+j})_{i,j<4}\,V_{0:3}=-(L_{i+4})_{i<4}.
\]
If \(Q_5\) has five distinct real roots off \(B\),
the unique cardinal rule on the ten different
numerical sites is exact through degree thirteen:
divide any test by \(BQ_5\); the quotient belongs
to \(P_3\) and both its integrated and weighted
\(BQ_5\) terms vanish. The degree-at-most-nine
remainder is paid by cardinality. These signed
numerical mass equations do not choose a physical
weight split at any repeat and do not pay any
new primitive or marked row comparison.

    sha256sum -c SHA256SUMS
    PYTHONDONTWRITEBYTECODE=1 SYMPY_GROUND_TYPES=flint python -B replay.py | diff -u expected.txt -
