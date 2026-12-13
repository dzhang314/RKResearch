# Held p1361 affine-four test for the hard saturated M6 thirteenth clean

**Exact scope.** Use only the original real ordinary width-twenty
order-fourteen \(M_6\)-double \((13,15,17,18,19,20)\) with one live
reverse core, visible cubic, full fourth, grade-eight-anchored hard
weighted triple and saturated \(z=3\) in the
[thirteenth-clean affine theorem](../dirk14-width-twenty-marked-full-eleven-m6-one-reverse-core-live-hard-tau-saturated-thirteenth-clean-affine-fit/README.md).
The actual first proper clean is raw 13, with seven preceding off-core
dirty singleton rows. The theorem already covers zero, one and two
endpoint repeats. It says the fixed \(J^2 K_r(y)/J K_r(y)\) values
on the four proper roots \(y\ne r,\tau\) must lie on one affine
polynomial. Here \(r\) is the numerical proper clean and
\(\tau\ne r\) the numerical core. Raw 11, raw 12, other \(M_6\)
types, and other rank tuples are not part of this checker.

## 1. Exact fixed data and compatibility of the place

Use the six split residues \(228,425,610,752,937,1134\) at
\(p=1361\) from line one of the authenticated
[fixed-root replay](../dirk14-m4-zero-pool-clean-chronology/replay.log).
The script independently verifies primality and the exact split
factorization of
\(D_s(X)=64D(X)=429(2X-1)^6-495(2X-1)^4+135(2X-1)^2-5\).
All six roots are distinct and nonzero, different from one.

The centered reciprocal is Eisenstein at \(3\), so \(D\) is
irreducible and the splitting-field Galois group acts transitively
on its six roots. Simple splitting at \(p\) gives an embedding of
that fixed splitting field into \(\mathbb Q_p\). For any prescribed
split residue \(\rho\), pull back this embedding under a fixed-field
automorphism to place the actual proper clean \(r\) at \(\rho\).
This only selects a place on the fixed algebraic roots. Neither the
real tableau nor its chronological labels are conjugated or
reordered. In that place the actual \(\tau\) reduces to one of the
five distinct complementary residues. We do not assume ordered-pair
transitivity: a **collecting** residue role must reject **all five**
possible omitted \(\tau\)'s.

All exact necessary affine conditions are equations among the fixed
algebraic roots and rational cardinal formulas. If the original
affine line was first obtained with real coefficients, its two
coefficients are already determined in the fixed splitting field
by any two distinct samples. Equivalently use the cleared
three-row collinearity determinants, avoiding any need to transport
an unspecified real coefficient. Their reduction is legitimate
under the unit checks below. An omitted role is retained precisely
when the four remaining reduced samples lie on an affine line;
this only records a possible residue role, not a valid real tableau.

## 2. Double primitive and two collinearity constructions

For each fixed \(r\) residue use \(Q=D_s/(X-r)\).
The checker verifies exact monic synthetic multiply-back, and
constructs the two primitives \(G=J(XQ), H=J G\).
The common scale \(rD_s'(r)\) is nonzero, so the quotient
\(H(y)/G(y)\) is the exact ratio of the parent theorem;
verify every distinct-proper \(G(y)\) is a unit.
This unit test does not involve either equal-argument primitive
used in the characteristic-zero derivation.
Each primitive is verified by differentiation and its literal
zero at zero. Independently, for each \(y\), use the terms of
\(D_s(X)-D_s(r)\) divided by \(X-r\): for
\([X^k]D_s\cdot r^j X^{k-j}\), \(0\le j<k\le6\), the first and
second primitive are obtained by denominators
\(k+1-j\) and \((k+1-j)(k+2-j)\) respectively, with the
corresponding powers of \(y\). This verifies \(G(y),H(y)\)
by a separate exact formula. The used integer divisors are
only \(1,\ldots,8\), all units. The two exact intermediate
nonzero scalars \(JK_r(r)\) and \(J^2K_r(r)\) in the source
have been eliminated and are **not** modular unit requirements.

On each fixed omitted-\(\tau\) set, build the reduced affine line
from the first two remaining distinct residues and verify the
two remaining residuals. Independently form the four three-row
determinants with rows \((G(y),yG(y),H(y))\). The first two
determinants are checked against the corresponding residuals
times the exact nonzero factors \(G(a)G(b)G(y)(b-a)\) for the
base nodes \(a,b\); all four determinants vanish exactly in
the same case as both residuals. This includes every possible
\(\tau\) omission, with no branch filtering.

## 3. One held exact run

The standard-library checker accepts no input choices and uses
one fixed prime, six fixed clean residues and five fixed omissions
per residue. It prints one JSON receipt containing both primitive
values, their quotient, the affine residuals, all cleared minors,
and each surviving omission. It reports a collecting residue only
when that residue rejects all five omissions. If there is at least
one collecting residue, transport in §1 excludes every actual
\(r,\tau\) in this precise raw-13 chart, for all its repeat patterns.
Otherwise this check makes no such exclusion. This is not a search
over real tableaux, clock histories, or primes.

~~~sh
sha256sum -c SHA256SUMS
python3 -B check.py
~~~

No outcome is asserted before an authenticated one-time receipt.
