# Saturated polynomial interpolation modules and finite excess

This lemma isolates the algebra behind repeated-clock rank arguments.
It is independent of the RK order conditions. In particular it applies
to more than two polynomial coordinates, and it handles an incomplete
determinant saturation without dropping any of the original linear
conditions.

## Statement

Let \(K\) be a field, let \(z\) range over distinct elements of \(K\),
and at each \(z\) prescribe a matrix \(E_z\) of \(r_z\) independent
rows and \(d\) columns. Define
\[
 \mathcal M\coloneqq
 \{\boldsymbol f\in K[X]^d:E_z\boldsymbol f(z)=0\ \text{for all }z\},
 \qquad
 P\coloneqq\prod_z(X-z)^{r_z}.
\]
Let \(B\) be a square polynomial matrix whose columns
\(\boldsymbol b_j\) belong to \(\mathcal M\), with nonzero
determinant. Then \(P\mid\det B\). Write
\[
 \det B=uPD,\qquad u\in K^\times,\quad D\text{ monic},
 \qquad e=\deg D .
\]
For specified integral shifts \(w_i\), set the grade of a vector to
\(\max_i(\deg f_i+w_i)\), with the zero polynomial having degree
\(-\infty\). Let \(d_j\) be upper bounds on the column grades and
assume
\[
             \sum_j d_j-\sum_i w_i=\deg P+e .
\]
Then the following statements hold.

1. If \(e=0\), the columns of \(B\) are a polynomial basis of
   \(\mathcal M\), and the space of grade at most \(g\) has dimension
   \(\sum_j\max(0,g-d_j+1)\).
2. In general the quotient \(\mathcal M/BK[X]^d\) has dimension \(e\)
   over \(K\), is annihilated by \(D\), and has the following exact
   finite-dimensional realization. Its elements are in bijection with
   the vectors \(\boldsymbol r\) of polynomials of degree below \(e\)
   for which
   \[
              D\mid B\boldsymbol r,\qquad
              E_z(B\boldsymbol r/D)(z)=0\quad\text{for all }z.
   \]
3. Grade at most \(g\) means precisely
   \[
   \boldsymbol f=B\boldsymbol a+B\boldsymbol r/D,\qquad
   \deg a_j\le g-d_j,\quad
   \deg r_j\le\min(e-1,g+e-d_j),
   \]
   with the conditions of item 2. This representation is unique.
   In particular all extra dimensions beyond the saturated count are
   contained in a space of dimension at most \(e\).

A negative degree bound requires a zero polynomial. All assertions
about divisibility, unique representations, and grade bounds remain
valid over a commutative unital ring if distinct clock differences
are units, each read matrix consists of the first \(r_z\) rows of
an invertible constant matrix, \(u\) is a unit, and \(D\) is monic.
The dimension assertions here are only stated over fields.

## Proof

At each clock, complete \(E_z\) to an invertible matrix. Multiplying
\(B\) on the left by that matrix makes its first \(r_z\) rows
divisible by \(X-z\). Hence \((X-z)^{r_z}\) divides the determinant.
The same is true of every matrix obtained by replacing one column
with any \(\boldsymbol f\in\mathcal M\). Relatively prime clock
factors give divisibility by \(P\).

Cramer's rule, after cancelling \(P\), now gives
\[
           D\boldsymbol f=B\boldsymbol v,\qquad
           v_j=\frac{\det B[j\leftarrow\boldsymbol f]}{uP}.
\]
The weighted degree estimate on the replacement determinant is
\(\deg P+e+g-d_j\). Since \(P\) is monic, this implies
\(\deg v_j\le g+e-d_j\). Divide each \(v_j\) by monic \(D\)
to obtain \(v_j=D a_j+r_j\), with the asserted degree bounds.
The formula in item 3 follows; it is unique because \(\det B\) is
a non-zero-divisor. Conversely any such formula satisfying the
read constraints is polynomial and has grade at most \(g\).
When \(D=1\), no remainder term exists. This proves item 1 and the
grade assertions, including their ring versions.

For the dimension of the remaining quotient, the Chinese remainder
theorem makes evaluation onto the independent row constraints
surjective, so \(K[X]^d/\mathcal M\) has dimension \(\sum_z r_z\).
Smith normal form gives
\(\dim_K K[X]^d/BK[X]^d=\deg\det B\). Subtracting along the natural
surjection gives excess dimension exactly \(e\).
The preceding unique division identifies it with the remainders
in item 2. In particular multiplication by \(D\) takes every
element of \(\mathcal M\) into the column span.

## A single excess degree

If \(D=X-\rho\), the remainder is a constant vector
\(\boldsymbol r\). The polynomial condition becomes simply
\(B(\rho)\boldsymbol r=0\). For clocks different from \(\rho\),
the original read constraints are automatic. If \(\rho\) is
itself a clock, there is one extra condition:
\[
          E_\rho B'(\rho)\boldsymbol r=0 .
\]
Indeed the quotient is \(B'(\rho)\boldsymbol r\) at that point.
Thus an excess dimension of one has an exact correction vector
obtained from ordinary linear equations, including the derivative
read when the excess root coincides with a real clock. Dropping
that last condition generally overestimates the module.

For the DIRK14 two-coordinate model the shifts are \(0,3\);
the fifth and sixth column grades are 5 and 6, and the eight
independent actual reads give \(\deg P=8\). Therefore the
saturated determinant case has \(e=0\), and the fifth, sixth,
and seventh reduced dimensions are respectively 1, 3 and 5.
The separate literal endpoint constraints are still required
before identifying these polynomial columns with actual
Runge–Kutta vectors.

This is a written algebraic lemma, not a new Lean certificate
or an unrestricted stage-count result. Exact fixtures are
replayed by `../tools/check-polynomial-read-module.py`.
