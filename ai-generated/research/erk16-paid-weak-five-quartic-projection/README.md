# Reduction of the weak-five quartic to a fixed hull and three primes

Use the exact conditions and notation from the pinned
[weak-five projective filter](../erk16-weak-five-quartic-split-projective/README.md).
Let \(K\) be a field with \(16!\ne0\), and let a weak-five quartet
of marks satisfy the four genuine outer stopped tests and the
six global tests. This packet proves that \(u\) and \(v=1-z\)
both lie on the degree-seven hull \(D=(8X-5)T\), unless
\(K\) has one of these three prime characteristics:
\[
              151969,\qquad
              90388477266463,\qquad
              622290605501492615306086577.
\]
In any of the three, the exact reduction is instead to the
roots of \(D\) times the modular gcd of three explicit quotient
polynomials. This packet does not exclude those fibres or any
point on the hull.

## The three fixed-degree projection filters

The pinned construction supplies twenty cofactor minors,
and the same rank-drop argument applies in every paid field:
the true kernel line is proportional to the cofactors at rank
four, and every cofactor vanishes at a rank drop. Thus all
twenty minors evaluate to zero. The cofactor division by \(uv\)
uses \(u,v\ne0\). The replay additionally verifies that every
minor's denominator-clearing and integer-content factor uses
only primes dividing \(16!\). In particular one must not use
a primitive part with an unchecked positive-characteristic
denominator.

For \(j=2,3,5,7\), combine the normalized minors by the weights
\((i+1)^j\), where \(i\) is the lexicographic index of the triple
of rows, and call these polynomials \(F_j(u,v)\). Their degrees
in each variable are at most 21. In the variable \(v\), take
the three fixed-degree-21 Sylvester determinants of
\((F_2,F_j)\), for \(j=3,5,7\). Each must vanish at \(u\): a
common finite root makes the nominal determinant vanish,
even if either specialized degree drops. The replay uses
the exact homogeneous resultant: simultaneous degree drops
give zero; a drop in only one input contributes the appropriate
power of the other leading coefficient. Reflection of the
actual scalar conditions gives the same three filters at \(v\).

Each determinant has degree in \(u\) at most \(2\cdot21^2\),
by its 42 rows. Exact integer evaluation and finite-difference
interpolation at the corresponding number of points give the
whole integer polynomials; two extra samples are checked.
Each has degree 630 and is exactly divisible over
\(\mathbf Z\) by
\[
                B(X)=(X-1)^{36}(8X-5)^9T(X)^9,
\]
with quotient of degree 531. Denote the three quotients
\(R_0,R_1,R_2\), in order. These are complete integer identities
that remain valid at all primes, including reductions with
degree loss.

## Exact integer resultant test of the quotient support

Take the exact integer resultants of \((R_0,R_1)\) and
\((R_0,R_2)\), after stripping only \(16!\)-paid coefficient
contents. The resultants are both nonzero. Removing their
paid factors and taking the gcd gives
\[
 8547937152865080711406780497457202589933370319,
\]
the product of the three distinct primes stated above. The
replay verifies complete Lucas primality certificates for
them, including all recursive large factors; small terminal
factors use trial division. This is not a probabilistic
factor assertion. Any finite common root of the three
quotients over a residue field makes both resultants vanish,
regardless of possible degree loss.

Consequently in characteristic zero or at any other paid
prime, \(B\) must vanish at both parameters. Since \(u,v\ne1\),
both are on \(D\). At an exceptional prime a parameter is
on \(D\) or is a root of the actual modular gcd
\(\gcd(R_0,R_1,R_2)\). The separate exception packet computes
and retains every such extra root. No assumption is made
that parameters are in the prime field.

Run **python3 replay.py** with SymPy and python-flint, with the
pinned projective filter as an adjacent folder. Exact FFT-based
integer multivariate data are not required: the two large
univariate resultants may take a few minutes. The reusable
**filter.py** reconstructs the three coefficient arrays
without the large second-level resultants for independent
exceptional-fibre verification.
