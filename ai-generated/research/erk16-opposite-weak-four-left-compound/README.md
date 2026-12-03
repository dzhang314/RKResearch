# Opposite-weight weak-four, and a one-sided weak-five cubic

Let \(K\) have characteristic zero or \(103\).
All integrals below are formal coefficientwise
primitives. In both systems let \(Z\) be a monic
quartic, \(a\) an actual chosen root of \(Z\) with
\(a\ne0\), and \(Q\ne0\), \(Q(a)\ne0\). Require just
the two left stopped moments
\[
                       I_{0,a}(XQ)=I_{0,a}(X^2Q)=0 .
\]
Each of the following separate global conditions is
then impossible:

1. \(\deg Q\le4\), and \(QZ\) annihilates powers
   zero through six for the weight \(1-X\).
2. \(\deg Q\le3\), and \(QZ\) annihilates powers
   zero through five for the weight \(X(1-X)\).

The first is **opposite-weight** relative to the
original weak-four left pencil with global weight \(X\).
In the second no other end stop is needed in the
stated two domains. These are scalar conclusions,
not claims about all paid positive characteristics
or any underlying physical tableau without its ports.

## 1. The actual scalar pencils

For the opposite-weight quartic use \(J(1-X),S(1-X)\)
from the ordinary weak-four case of the
[compound pencil proof](../erk16-weak-pencil-exterior-power-exits/README.md).
The reflection changes the global weight and preserves
the span of the first seven monomials. We check afresh
the exact moments, the unit leading coefficients and
the unit common-root resultant of these reflected
polynomials. For the one-sided weak-five cubic use
the original symmetric beta-weight \(J,S\) of degrees
six and seven from the same proof.

In both cases the Gram on the lower degrees is
nondegenerate by the anchored Cauchy matrix or the
paid beta determinant. Equivalently the beta
Gram is a consecutive difference of Cauchy values;
if a linear combination of its columns were zero,
the corresponding rational function with simple
consecutive moment poles would be constant at one
more distinct argument than its cleared degree.
Clearing denominators thus kills each residue.
Consequently the global kernel in the relevant
degree range is the two-dimensional pencil of the
two indicated polynomials. The mutual resultants
are the same paid integers as in the original proof,
so \(J(a)\ne0\) whenever the pencil is zero at \(a\).

For the opposite-weight case of degree at most two,
the global Gram already kills \(QZ\). In degree
three it is proportional to the reflected degree-seven
\(J\). In reduction at \(103\) that fixed polynomial
has seven distinct nonzero roots avoiding 1 in
\(\mathbf F_{103^{12}}\). The replay checks all
\(\binom73\cdot4=140\) cubic factors and leftover
choices of \(a\): the two left integrals never both
vanish. Its monic version has good reduction with
distinct roots, so a characteristic-zero solution
would reduce to one of these tested choices, with
all primitive denominators units. For weak-five
degrees through two use the
[paid low-degree weak-five gate](../erk16-paid-low-degree-weak-ports/README.md);
it uses precisely just the two given left stops.

## 2. Exact same compound matrices, with the reflected input

Write \(n=7,k=4\) for the remaining opposite-weight
quartic, and \(n=6,k=3\) for the remaining weak-five
cubic. Let
\[
     T_a(X)=\frac{J(a)S(X)-S(a)J(X)}{X-a}
                  =\sum_{i=0}^n t_i(a)X^i,\qquad v_i(a)=a^it_i(a).
\]
Here \(J,S\) are the respective inputs above,
including the reflection in the opposite-weight case.
The synthetic division is exact over the polynomial
ring. The normalized \(a^{-k}Q(aX)\), after making
\(Q\) monic, divides the monic companion polynomial
\(T_a(aX)/v_n(a)\). The denominator is nonzero at a
solution since \(v_n(a)=a^nJ(a)\operatorname{lc}(S)\).

On the monomial wedge basis let \(E_i(C)\) be the
coefficient of \(z^i\) in \(\bigwedge^k(I+zC)\)
for that companion \(C\). The two necessary zeros
are the determinants of the original normalized
moment operators
\[
                  \sum_{i=0}^k
                  \frac{420(-1)^i}{k+2+j-i}E_i(C),
                               \qquad j=0,1 .
\]
Indeed simultaneous triangularization reads products
of each \(k\)-subset of roots with multiplicities.
The actual quartic or cubic factor gives a common
zero diagonal entry by the two paid normalized
left moments. Clear only the
\(\binom{n-1}{k-1}\) columns that contain the final
basis index by multiplying them once by \(v_n(a)\).
This preserves singularity at the proposed point and
gives two integer determinant polynomials.

As in the original companion argument, the part of
degree \(2n\) of \(T_a(aX)\) is exactly
\(\operatorname{lc}(J)\operatorname{lc}(S)a^{2n}X^n\);
in this part the companion is the nilpotent shift.
The leading determinant term is the product of
this leading coefficient to the number of cleared
columns and the constant wedge diagonal
\((420/(k+2+j))^{\binom nk}\). Thus the two exact
degrees are 280 in the reflected case and 120 in
the weak-five case. The proof uses these degrees
for polynomials, not an empirical degree guess
from evaluation.

## 3. Small exact replays

The supplied replay verifies the exact rational
moments and pencil resultant. It obtains each
determinant polynomial by interpolation at
degree plus one distinct points, then verifies
the independently known leading coefficient and
a further sample. At \(103\), where 280 and 120
exceed the characteristic, the interpolation
uses the quadratic extension with basis
\(1,w\) and \(w^2=3\), then checks that all output
coefficients lie in the prime field.
All determinant and resultant operations are
exact finite arithmetic. The resulting pairs have
nonzero fixed-degree Sylvester resultants at the
reported primes. Their nonvanishing at 1009 alone
(with degree preserved) suffices for characteristic
zero; their nonvanishing at 103 directly excludes
common roots in any field of characteristic 103.

Run with Python, NumPy, SymPy and python-flint:

    PYTHONDONTWRITEBYTECODE=1 python -B replay.py
