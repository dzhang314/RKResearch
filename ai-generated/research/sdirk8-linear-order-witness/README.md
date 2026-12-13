# Ten stages give strict SDIRK linear order eight

Over the reals, strict SDIRK methods of order eight need **ten stages
on time-dependent linear systems**, but
[eleven if the tests may contain one quadratic equation](../SDIRK8-SINGLE-QUADRATIC-TEST-BOUND.md).
The ten-stage tableau has positive common diagonal and strictly increasing
abscissae in $(0,1)$. Its ordinary order is four.

## Why linear tests force ten stages

Let $V_j$ be the span of the columns obtained by words in $A,C$ of
length at most $j$ applied to $\mathbf1$, where
$C=\operatorname{diag}(A\mathbf1)$. The commutator defect
$$
 M\coloneqq CA-AC-A^2
 \tag{1}
$$
is invertible: it is lower triangular with diagonal entries
$-a_{ii}^2$. Its scalar polynomial model is zero, since
$xJ-Jx=J^2$ for the primitive map $J$ from zero.
As in the [linear order-nine lower bound](../DIRK-LINEAR-WORD-BOUND.md#invertible-diagonals-give-the-sharp-order-nine-sdirk-bound),
the $d+1$ functionals $\mathbf b^{\mathsf T}\!C^i$, $0\le i\le d$,
annihilate $MV_j$ when $j+d+3\le8$. Their values on
$\mathbf1,C\mathbf1,\ldots,C^d\mathbf1$ form the invertible Hilbert
matrix $(1/(i+k+1))$. For $d\le j+2$ both sets of columns lie in
$V_{j+2}$, so $\dim V_{j+2}\ge\dim V_j+d+1$. Use
$(j,d)=(0,2),(2,3),(4,1)$ to obtain $\dim V_6\ge1+3+4+2=10$.
This needs only the linear order conditions and nonzero stage diagonals.

## The ten-stage construction

The [exact verifier](verify.py) constructs a lower triangular
matrix $B=zA$ with diagonal entries one. It selects a single real
root $z$ of a rational polynomial of degree 28, isolated in
$(30.785,30.786)$. The normalized clocks $z\mathbf c$ have the
reflected form
$$
 (1,4,7,a,m,z-m,z-a,z-7,z-4,z-1)^{\mathsf T}.
 \tag{2}
$$
The two middle parameters come from polynomial moment equations
for a pair of degree-three columns. The moment equations also
fix the weights and the action of $B$ on four columns. A symmetric
matrix completion specifies the remaining entries up to one
scalar, which is then set by a single reflected pairing.

The certificate does not use this reduction to assume order. It
checks the resulting tableau directly in the rational polynomial
quotient: all 255 words of lengths zero through seven, all eight
ordinary rooted conditions through order four, lower-triangular
support with a common diagonal, and the actual
row sums. Rational interval arithmetic certifies the chosen root,
the positive diagonal, and the clock inequalities. The degree-five
fork residual is strictly between
$-4788604330/10^{15}$ and $-4788604329/10^{15}$; the order-nine
tall residual is also nonzero. This establishes exact linear
order eight and exact ordinary order four. Since all coefficients
belong to the selected real algebraic subfield, the upper bound
also applies over real closed fields.

Run with Python, SymPy 1.14.0, and python-flint 0.9.0:
```sh
python verify.py
python audit.py
```
Do not use Python's `-O` option. The [recorded output](replay.txt)
is an exact arithmetic replay, not a Lean certificate.

The [independent enumeration](audit.py) uses the constructed, unscaled
tableau and direct rooted-tree recursion rather than the binary word
traversal. Its [output](audit.txt) verifies all 128 distinct word trees
through order eight and both unpaid residuals.
