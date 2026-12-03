# Weak-five cubic: opposite actual end stops over all paid fields

Let \(K\) be a field with \(16!\ne0\). Let \(Q\) have degree three
and \(Z\) degree four. Suppose \(QZ\) annihilates scalar degrees zero
through five for the weight \(X(1-X)\). Let \(u,z\) be roots of \(Z\),
with \(u\ne0,\ z\ne1,\ Q(u)Q(z)\ne0\), and suppose
\[
 I_{0,u}(XQ)=I_{0,u}(X^2Q)=0,\qquad
 I_{z,1}((1-X)Q)=I_{z,1}((1-X)^2Q)=0 .
\]
These hypotheses are inconsistent. No ordering, signs, or interior
stopped moments enter. In the actual weak-five order-sixteen ingress,
both local pairs and both nonzero values of \(Q\) are paid at original
contrast rows. This closes only the cubic scalar alternative.

## Simultaneous companion determinants at both ends

Use the two explicit polynomials \(J,S\) in the
[companion-pencil construction](../erk16-weak-pencil-exterior-power-exits/README.md).
Their degrees are 6 and 7, their leading coefficients and their
mutual resultant are paid, and \(QZ\) is a nonzero multiple of
\(S+\mu J\). The exact reflection identities are
\[
 J(1-X)=J(X),\qquad S(1-X)=-S(X).
\]
At the actual left stop \(u\), the pair of simultaneously triangular
compound matrices from the companion construction has a common zero
on its diagonal, given by the cubic factor of the normalized quotient.
Thus not only the two determinant polynomials \(N_0,N_1\), but also
the corresponding cleared determinants of \(M_0+M_1\) and \(M_0-M_1\),
vanish at \(u\). Denote the four determinant polynomials by \(P_i\).
The same reasoning applies to the reflected stop \(v=1-z\) with
\(Q(1-X)\) and \(Z(1-X)\); their pencil parameter is \(-\mu\).
In particular \(P_i(v)=0\) for all four \(i\). At both stops the
cleared companion denominators are nonzero by the stop and coprimality
guards.

The replay reconstructs the four integer polynomials at their exact
degree 120 using CRT, not by assuming a modular factor lifts. The
coefficient bound is the product of the column sums of polynomial
coefficient \(\ell_1\)-norms: expansion by permutations is bounded
by this product, because that norm is submultiplicative. The largest
bound has 454 bits, the CRT modulus 479 bits. Degree and leading
coefficients follow the identical highest-degree companion argument
for the four linear combinations, with actual nonzero leading terms.
Reconstruction checks the theoretical leading coefficient and one
further sample at each interpolation prime. It then takes all six
exact integer pair resultants. The only common candidate primes are
those dividing their displayed 169-digit gcd \(G\) after removing
factors of \(16!\). Only paid factors are removed from contents.
This step alone is not the exclusion.

## Opposite-parameter obstruction without factoring the gcd

At both stops the fixed-degree resultant
\[
 B_i(\mu)=\operatorname{Res}_X(S(X)+\mu J(X),P_i(X))
\]
must vanish at its respective value \(\mu\) or \(-\mu\).
Its degree in \(\mu\) is at most 120, by the 120 rows involving
coefficients of \(S+\mu J\) in the fixed Sylvester matrix. Its value
at any specialization equals the fixed constant leading coefficient
of \(S\), to the power 120, times the determinant of multiplication
by \(P_i\) on the seven-dimensional monic quotient algebra.
The replay computes this determinant by exact integer Bareiss
elimination after taking the entries in the desired residue ring.
The quotient companion and the leading coefficient are units where
needed; the determinant itself need not be a unit.

The only prime factor of \(G\) at most 120 is 17. On the rest of
\(G\), interpolation at exactly the integers 0 through 120 recovers
each \(B_i\): their pairwise differences are units. Euclid on the
eight polynomials \(B_i(\mu),B_i(-\mu)\) uses only units as divisors.
At a nonunit lead, split by its gcd \(d\) with the modulus, and run
the same calculation modulo \(d\) and modulo the complementary
quotient. Every original prime still divides one of these moduli;
no claim that they are coprime or squarefree is needed. Here one split
leaves 257 and the 165-digit complementary modulus; both gcds are 1.
Reducing those unit Euclidean identities modulo any prime factor
excludes any common root over any extension.

At 17 the original four reconstructed polynomials reduce to
polynomials with gcd \(X-4\), so both physical reflected stop
coordinates would be 4, even over an extension. Their parameters
from \(S+\mu J=0\) are opposite; at 4 one has \(J(4)=-2\) and
\(S(4)=2\), forcing \(\mu=1\) and \(-\mu=1\), impossible.
In characteristic zero the same first-stop pair resultants already
suffice. This verifies every characteristic allowed here.

Run **python3 replay.py** with NumPy and SymPy and the pinned
companion source as the adjacent directory. The receipt records
exact reconstruction, the integer gcd, both residue-algebra
branches and the separate direct check at 17. No Lean claim or
arbitrary-ring order-sixteen floor is made in this packet.
