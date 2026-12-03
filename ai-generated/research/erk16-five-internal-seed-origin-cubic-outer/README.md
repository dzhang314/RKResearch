# Five internal contrasts with a cubic after removing the true origin factor

Let \(K\) have characteristic zero or \(103\). Let \(q\ne0\)
have degree at most three, and let \(Z_5\) be a monic hull
of five distinct numerical labels, all outside \(\{0,1\}\).
Let \(u,z\) be distinct members of that hull.
The following system is inconsistent:
\[
\begin{split}
 I_{0,u}(Xq)&=I_{0,u}(X^2q)=0,\\
 I_{z,1}(X(1-X)q)&=I_{z,1}(X(1-X)^2q)=0,\\
 I_{0,1}\!\bigl(X(1-X)q Z_5 X^j\bigr)&=0
                                      \qquad(0\le j\le5).
\end{split}
\]
The primitives are formal coefficientwise integrals.
Unlike the one-sided weak-five cubic comparison, this
theorem has **five** internal hull factors and pays
both opposite outer pairs with the displayed asymmetric
weights. It is a standalone scalar obstruction, not
a general numerical result over every paid field.

## 1. The four true local constraints and the remaining cubic hull

Put \(v=1-z\); \(u,v\) are nonzero. For \(0\le i\le3\)
the left rows of the actual four-by-four coefficient
matrix on \(q\) are
\[
        M_{j,i}=\frac{u^i}{i+j+2}
                              \qquad(j=0,1).
\]
The two right rows are
\[
        M_{2+j,i}=\sum_{t=0}^{i+1}\binom{i+1}{t}
                        \frac{(-v)^t}{t+j+2}
                              \qquad(j=0,1).
\]
These follow by substituting \(X=uY\) or \(X=1-vY\)
and canceling only the nonzero powers of \(u,v\).
The binomial has \(i+1\), not \(i\), because there
is an actual additional \(X\) in each right
integrand. In particular the true determinant
must vanish. The replay normalizes its exact
polynomial quotient by \(uv\) and obtains
bidegree \((4,6)\), with denominator \(9072000\).

For the global constraints write \(Z_5=(X-u)(X-z)Z_3\),
where \(Z_3\) is a monic cubic. If
\(\beta_d=1/[(d+2)(d+3)]\), let
\[
 D_j(q)=\sum_{i=0}^3 q_i\bigl(
       \beta_{i+j+2}-(u+1-v)\beta_{i+j+1}
                         +u(1-v)\beta_{i+j}\bigr).
\]
The actual six global equations say the six-by-four
matrix \(H(q)_{j,k}=D_{j+k}(q)\) kills the nonzero
coefficient vector of \(Z_3\). Thus all four-row
minors vanish.

Use separately the signed cofactor rows of the
three-by-four submatrices on rows \((0,1,2)\)
and \((0,1,3)\) of \(M\), indexing from zero.
Divide each cofactor row by its exact common
factor \(u\), a unit at a proposed solution.
If that submatrix has rank three, its cofactor
row is proportional to the true \(q\). If it
has lower rank the cofactor row is zero,
and every indicated minor of \(H\) still
vanishes. Thus there is no lost rank-drop
fibre. The 6-by-4 Hankel here is genuinely
different from the 6-by-3 Hankel in the
[earlier quartic weak-five filter](../erk16-weak-five-quartic-split-projective/README.md).

## 2. Three exact resultants suffice, with checked units

For the first cofactor row use the Hankel minors
on rows \((0,1,2,3)\) and \((0,1,2,4)\); for the
second use \((0,1,2,3)\). Take their fixed-degree
Sylvester resultants in \(v\) against the outer
determinant gate. At any proposed solution each
vanishes in \(u\): a common finite value of \(v\)
makes the Sylvester determinant zero even if the
leading coefficient drops at that \(u\).
The replay computes the three exact integer
resultants of degrees 156, 156, and 168.
Their common primitive gcd is **one** over
the rationals and also modulo \(103\).

The exact quotient and denominator arithmetic
is checked against the original matrix and
moments. All cleared rational denominators
are units in the stated domains; every removed
integer content, including the raw resultant
contents, is nonzero modulo \(103\).
In particular the three raw resultant
content residues are \(81,87,2\).
The reduction preserves all three polynomial
degrees. Thus the characteristic-\(103\)
coprimality is a check on the actual
specialized polynomials, not a characteristic-zero
calculation with a possibly nonunit content
removed. The gcd obstruction holds over every
field of either specified characteristic,
including extensions, and does not use an ordering
of \(u,z\) or any sign of the coefficients.

Run with Python and SymPy:

    PYTHONDONTWRITEBYTECODE=1 python -B replay.py
