# Unit ideal on the weak-five quartic parameter hull

Let \(K\) be any field with \(16!\ne0\). Consider the same four
outer stopped tests and six global tests from the pinned
[weak-five projective filter](../erk16-weak-five-quartic-split-projective/README.md).
Use its notation \(u,v=1-z\), \(M q=0\), and \(H(q)Z_2=0\).
Here \(q\) and \(Z_2\) are nonzero, with at most five and three
coefficients respectively. This packet uses no inner stopped test.
Assume additionally that both \(u\) and \(v\) lie on the hull
\(D(X)=(8X-5)T(X)\), the sextic \(T\) as in the pinned filter.
We show that this case is impossible over every paid field.

## A finite integer algebra that specializes to every hull pair

Write \(L=3456\), the leading coefficient of \(D\), and put
\(D_*(Y)=L^6D(Y/L)\), a monic degree-seven integer polynomial.
Take the rank-49 free integer algebra with defining relations
\[
                  D_*(U)=D_*(V)=0.
\]
It has basis \(U^iV^j\), \(0\le i,j\le6\), by monic remainder
in each variable. At a hypothetical hull pair in \(K\), evaluation
at \(U=Lu,V=Lv\) is a unital ring homomorphism, since both
relations vanish there. No separability or simple-root condition
is used. Multiplying any \((u,v)\)-polynomial by a suitable power
of \(L\) before substitution gives the corresponding integral
element without changing a zero.

There are two groups of elements that vanish at such a pair:

1. All twenty three-row minors of \(H(C)\), where \(C\) is the
   signed cofactor vector of \(M\), divided by \(uv\) as in the
   pinned filter. If the four rows of \(M\) have rank four, \(C\)
   spans the \(q\)-line. If their rank is lower, every cofactor
   vanishes. In either case these minors vanish at a solution.
   The replay checks that all denominator and separately divided
   content factors of the twenty integer minors are paid.
2. Choose any three rows and any three pivot columns of the
   four-by-five local matrix. Clear its entries by the common
   unit \(420L^4\) and call the chosen determinant \(\Delta\).
   Cramer's rule gives integral homogeneous vectors \(q(A,B)\)
   with free-coordinate values \(\Delta A,\Delta B\) and
   pivot-coordinate values given by the determinants with each
   column replaced by the negative corresponding free-column
   linear combination. If \(\Delta\ne0\), every actual nonzero
   \(q\) satisfying the three selected rows is so represented by
   a nonzero pair \((A,B)\). Use the original Hankel map, clearing
   all beta-moment denominators and the common scale \(L^2\).
   Every three-row minor on \(q(A,B)\) is a binary cubic.
   Take the homogeneous degree-three Sylvester determinant of
   any two such cubics or their linear combinations, multiplied
   by \(\Delta\). This element vanishes at every solution:
   either \(\Delta=0\), or the two cubics have a common
   projective zero. This determinant also vanishes at a shared
   projective zero at infinity or with degree loss in an affine
   chart, as the two cubic leading terms are then zero.
   The test costs no additional assumption on the rank of \(M\).

All pivot Cramer identities and the binary cubic coefficient
expansions are checked in the integer algebra. The four
evaluations at \((1,0),(0,1),(1,1),(1,-1)\) recover twice the
four coefficients; an extra evaluation checks their order and
sign. The factors 2 and \(L\), the denominators of the original
beta moments, and the matrix-clearing scales are units in \(K\).

## Exact lattice membership and specialization

For each generator above use every one of its 49 monomial
multiples, reduced by the two monic hull relations. These
coefficient rows generate an integer sublattice of the ideal.
The replay computes the exact integer row Hermite normal form, which
has the same integer row lattice as its input. We first reduce the
cofactor rows together, then append the binary-resultant generators
one at a time. Therefore every retained row belongs to the original
ideal, with no rational coefficient division or modular rank inference.

Starting with the twenty cofactor minors, the added binary
resultants use selected rows \((0,1,2)\) and \((0,1,3)\), with
columns \((0,1,2)\) in both cases (all indices zero-based).
One pair of cubics includes an integer linear combination of
the twenty minors. The final resulting row has only a
nonzero constant coordinate. Its absolute value has the exact
factorization printed in the replay, with primes only among
those dividing \(16!\).

In particular that constant is a unit in \(K\). But evaluating
the whole integer linear combination in \(K\) would give zero,
because every generator evaluates to zero at a hypothetical
solution and both monic relations evaluate to zero. This
contradiction survives reduction in every paid characteristic,
or any extension of such a field. No reduction-dependent
division in the lattice or choice of a basis over a residue
field is used.

Run **python3 replay.py** with SymPy and python-flint, with the
pinned projective filter as an adjacent folder. This is a
standalone exact arithmetic hull exclusion, not a global claim
that a physical pair must lie on this hull.
