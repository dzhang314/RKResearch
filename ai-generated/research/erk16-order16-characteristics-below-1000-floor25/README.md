# Order-sixteen ERK needs 25 stages in paid prime characteristics below 1000

Let \(K\) be any field of prime characteristic \(p\) with
\(17\le p<1000\). Every ordinary explicit Runge–Kutta tableau
of order sixteen over \(K\) has at least 25 stages. These are
162 exact prime characteristics, with no premise about the
degree of \(K\) or the numerical signs of its entries.

## Dispatch and unconditional physical scope

Use the pinned proved
[factorial-paid physical ingress](../erk16-paid-physical-weak-ingress/README.md).
The smaller widths are excluded by its paid rank count, so
only the original width 24 needs the two scalar alternatives.
The weak-four degrees through three, and weak-five degrees
through two, are excluded by the
[paid low-degree exits](../erk16-paid-low-degree-weak-ports/README.md).
The [weak-four quartic exit](../erk16-paid-weak-four-quartic-second-stop/README.md)
uses only the genuine second distinct reverse port; its physical
derivation handles repeated contrast rows. The
[weak-five cubic exit](../erk16-paid-weak-five-cubic-reflected-exit/README.md)
uses the two original outer stops. All these four scalar
components hold over every field with \(16!\ne0\).
It remains here to exclude exactly the weak-five quartic.

## Exact weak-five quartic specialization

Use the matrix \(M\) and the 6 by 3 Hankel matrix \(H(q)\) from
the pinned [weak-five projective filter and fibres](../erk16-weak-five-quartic-split-projective/README.md).
In every field of current interest, a true weak-five packet
makes both nominal bidegree-21 resultant filters \(B R_0\) and
\(B R_1\) vanish at each of \(u\) and \(v=1-z\), by reflection.
The exact integer reconstructions are unchanged. The replay
explicitly verifies that every denominator and every divided
coefficient content in the 20 cofactor minors uses only primes
2, 3, 5, 7, 11 and 13. The polynomial division of cofactors by
\(uv\) is valid because \(u,v\ne0\). At a rank drop all these
cofactors still vanish, so the scalar filter never requires
rank four. At any degree drop of either specialized bivariate
input, a common finite root still annihilates the nominal
Sylvester determinant.

The two quotient polynomials \(R_0,R_1\) have degree 531 over
\(\mathbf Z\). At every prime, take the monic gcd \(G_p\) of their
reductions; the replay verifies that it is never the zero polynomial.
Since \(u,v\ne1\), each is a root of
\[
                 (8X-5)T(X)G_p(X).
\]
Most primes have \(G_p=1\); any extra roots at the other primes
are retained. Obtain a splitting field by taking the least common
multiple of the degrees of the irreducible factors of this polynomial
over \(\mathbf F_p\). The replay verifies that all roots are present,
counting multiplicity. It then discards only the original forbidden
parameters 0 and 1. In particular prime-dependent repeated roots
or coalescence with \(5/8\) cause no loss. This does not assume that
the original coefficient field is the prime field, or even finite:
any geometric parameter pair is already included.

At every ordered pair of these roots, the exact \(q\)-kernel has
dimension one or two. In dimension one some three-row minor of
\(H(q)\) is nonzero. In dimension two the greatest common divisor
of all twenty minors on the affine parameter line is 1; the remaining
projective point has a separately nonzero minor. These exact polynomial
witnesses hold after any field extension. In particular \(H(q)\)
cannot kill the nonzero coefficient vector of the degree-two quotient
of the nodal hull, a contradiction.
The replay uses only the two outer pairs, not the inner
stopped tests or any positivity condition.

The same width lower bound holds over any nonzero
commutative unital ring admitting a unital map to a field
of one of these characteristics. For example if the ring's
positive characteristic has a prime divisor \(p\) in this
range, \(p\) cannot be a unit and one can pass to a maximal
ideal containing \(p\). Both strictness and the cleared
rooted order equations are preserved; the tall order
equation makes \(16!\) a unit, so the residue tableau has
the same ordinary order definition. Nothing is asserted
here for rings with only unchecked residue characteristics.

Run **python3 replay.py** with SymPy and python-flint, with
the pinned projective filter in its adjacent folder. The log
includes a separate exact result at every prime. This is a
written and exact-arithmetic theorem, not a native Lean build.
