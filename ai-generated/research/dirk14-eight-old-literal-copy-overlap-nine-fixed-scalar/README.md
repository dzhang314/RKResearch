# No scalar scale closes the fixed nine-row shared-copy head

This is a scoped obstruction for the exact
[108-read nine-row prefix](../dirk14-eight-old-literal-copy-overlap-nine/README.md),
its selected real branch and live affine numerator.
There is no scale-only quartic-density attachment with
the same single-copy overlap and 14 distinct scalar sites.
It does not exclude moving an actual normalized causal
clock, changing the ninth branch, or a different fold.

Let \(Y_i,h_i\), \(1\le i\le7\), be the seven assigned
off-copy proper contacts with monic hull \(L_Y\).
Keep the **actual** affine \(U=1+\mu Y\) obtained from the
ninth Cramer solve, and put
\[
              m_j=\sum_i\frac{-Y_i U(Y_i)Y_i^j}
                                         {h_iL_Y'(Y_i)}
              \quad(0\le j\le6).
\]
For any nonzero scale \(s\), \(X_i=sY_i\) and
\(L_X'(X_i)=s^6 L_Y'(Y_i)\). The exact scalar
attachment with its four filler roots must therefore
satisfy
\[
             \int_0^1 X(1-X)(X-s)T(X)X^j\,dX
                    =s^{j-5}m_j,\quad 0\le j\le6,
             \qquad T\in P_4.
\]
These are necessary full moments, not just the
assigned leading cardinal coefficients. The derivation
is the same finite Lagrange test in the
[parallel eight-row attachment](../dirk14-eight-old-literal-copy-overlap-scalar-eight/README.md),
now using all seven assigned contact polynomials.

Multiplying by \(s^5\), take the five unknown
coefficients of \(s^5 T\). The seven linear equations
have coefficient matrix
\[
 G_{ik}(s)=\frac1{i+k+3}-\frac1{i+k+4}
       -s\left(\frac1{i+k+2}-\frac1{i+k+3}\right),
 \qquad 0\le i\le6,\quad 0\le k\le4,
\]
and right-hand side \(s^i m_i\).
Consequently the two six-by-six determinants with rows
\(0,1,2,3,4,5\) and \(0,1,2,3,4,6\) of the augmented
matrix must both vanish. This necessary implication
uses no inverse Gram, sign of \(s\), positivity of
the scalar masses or root separations inside the
unknown filler.

The replay forms those actual scale polynomials
outward from the certified 120-digit ninth root and
original physical amplitudes. It guards their leading
coefficients and degrees 10 and 11. Their monic
normalizations have a 21-by-21 Sylvester determinant
strictly separated from zero:
\[
          [\,1.6523206383917170541\cdot10^{-79}
                          \ \mathbin{\pm}\ 8.51\cdot10^{-100}\,].
\]
The determinant does not need to be an exact rational;
it encloses the determinant of the actual algebraic
matrix. Nonzero determinant precludes a common root
over \(\mathbb C\), hence in particular any nonzero
real scale satisfying the scalar attachment. This
is separate from the positive exact causal ninth
and identifies why retuning only the scale cannot
extend the joint eight-row result.

Run with SymPy and python-flint:

    python3 -B test.py | diff - replay.txt
    sha256sum -c SHA256SUMS

Requires the original frozen nine-row replay and its
listed predecessors.
