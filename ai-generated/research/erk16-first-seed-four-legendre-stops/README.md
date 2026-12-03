# Four unweighted contrast labels: a paid Legendre quartic obstruction

Let \(K\) be a field with \(16!\ne0\), \(Q\ne0\) of degree
at most four, and \(Z\) the monic hull of four distinct
numerical labels. Suppose the eight unweighted moment
conditions are
\[
                        \int_0^1 Q(X)Z(X)X^j\,dX=0
                                              \quad(0\le j\le7).
\]
Let \(a,b\) be distinct members of the four labels.
The following five stopped primitive conditions are impossible:
\[
 \begin{gathered}
   I_{0,a}(Q)=I_{0,a}(XQ)=I_{0,a}(X^2Q)=0,\\
   I_{0,b}((X-a)Q)=I_{0,b}(X(X-a)Q)=0.
 \end{gathered}                                                \tag{1}
\]
Integrals are formal coefficientwise primitives.
This is the scalar gate for an unweighted, **first** reflected
seed contrast. It requires no ordering of the coefficient
field, and no other original stage or rank hypotheses.

## 1. Two scaled stops give one fixed quadratic ratio

The \(8\)-by-\(8\) unweighted Cauchy Gram in degrees
zero through seven is nondegenerate (all denominators
are at most fifteen). Thus \(\deg(QZ)=8\) and \(QZ\)
is a nonzero multiple of the shifted Legendre polynomial
\(L_8(X)=\operatorname{Legendre}_8(2X-1)\).
The replay verifies its eight moments and \(L_8(0)=1\).
So all four labels are nonzero; in particular \(a\ne0\)
and \(t=b/a\notin\{0,1\}\).

Scale \(X=aU\) in the stops and put \(\widehat Q(U)=Q(aU)\).
The three unmasked equations at \(a\) leave the span
of shifted \(L_3(U),L_4(U)\), by the unweighted degree-two
Cauchy Gram and their known leading coefficients.
For the two masked rows at \(t\), use the columns in the
order \(L_3,L_4\). The exact determinant is
\[
 \det\begin{pmatrix}
  I_{0,t}((U-1)L_3)&I_{0,t}((U-1)L_4)\\
  I_{0,t}(U(U-1)L_3)&I_{0,t}(U(U-1)L_4)
 \end{pmatrix}
        =\frac{t^4(t-1)^6}{9}\,(10t^2-15t+6).
\]
Hence \(\Delta(t)=10t^2-15t+6=0\).
In an ordered field this already contradicts
\(40\Delta(t)=(20t-15)^2+15\), and this local ordered
obstruction does not require the global moments if
both chosen stops are known nonzero.

In arbitrary paid fields the first masked row, after
removing the common factor \(t(t-1)^2/6\), has entries
\[
          A_3(t)=3(8t^2-9t+2),\qquad
          A_4(t)=70t^3-112t^2+51t-6 .
\]
The exact resultant \(\operatorname{Res}_t(\Delta,A_3)=576\)
is a paid unit, so \(A_3(t)\ne0\). Thus \(\widehat Q\)
is proportional to \(A_3L_4-A_4L_3\), whose monic
normalization, modulo \(\Delta\), is
\[
     q_t(U)=U^4-\frac{10t+8}{7}U^3+\frac{15t}{7}U^2
                    +\left(\frac8{35}-\frac{6t}{7}\right)U
                    +\frac{t}{14}-\frac1{35}.
\]
The normalization divides by the unit \(70A_3(t)\);
the replay checks its inverse modulo \(\Delta\)
over the paid localization.

## 2. Two independent integer norm necessities

The original pair of distinct roots \(L_8(a)=L_8(b)=0\)
with \(10b^2-15ab+6a^2=0\) forces the integer
\[
 U_0=\operatorname{Res}_a\!\left(L_8(a),
        \operatorname{Res}_b(L_8(b),\,10b^2-15ab+6a^2)\right)
\]
to vanish in the coefficient field.
Independently, \(q_t\) divides \(L_8(aU)\) because \(Q\)
divides \(L_8\) and \(a\ne0\).
Perform monic division in the paid quadratic algebra
\(\Delta(t)=0\); the constant remainder must vanish.
Let \(r(a,t)\) be **that constant remainder**, with its
denominators cleared by \(168070=2\cdot5\cdot7^5\).
The replay constructs it by reducing successive powers
of \(U\) modulo the monic \(q_t\), explicitly verifying
this denominator and the determinant above.
Thus
\[
 U_1=\operatorname{Res}_a\!\left(L_8(a),
                      \operatorname{Res}_t(\Delta(t),r(a,t))\right)
\]
must also vanish. Monic division and integer
clearing commute with specialization at a paid field.
At a common finite root each fixed-size Sylvester
determinant vanishes, even if an input loses degree.

The replay computes both nonzero integer norms and checks
\[
                  \gcd(|U_0|,|U_1|)=2^{16}3^{24}5^8 11^{12}13^8 .
\]
This gcd is a unit in every field with \(16!\ne0\),
contradicting simultaneous vanishing. No factorization
of the two large individual norms is used.

    python3 replay.py
