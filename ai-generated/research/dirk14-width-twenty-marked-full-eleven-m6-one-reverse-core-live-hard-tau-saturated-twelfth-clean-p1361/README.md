# Held p1361 exact projective checker for the saturated hard M6 twelfth-clean paired fit

**Scope.** Use only the original real ordinary width-twenty order-fourteen
\(M_6\)-double \((13,15,17,18,19,20)\), one reverse core and live \(q\)-pools,
visible cubic, full fourth, genuine grade-eight model origin, weighted hard
triple and saturated \(z=3\) hypotheses of the
[twelfth-clean paired-fit theorem](../dirk14-width-twenty-marked-full-eleven-m6-one-reverse-core-live-hard-tau-saturated-twelfth-clean-paired-fit/README.md).
Keep actual proper clean at raw 12 with six preceding dirty singleton
rows. The same necessary condition was proved on the actual prefix with
zero, one, or two endpoint repeats. No raw-13 or other \(M_6\) chart
is included.

## 1. One compatible split place suffices

Use \(p=1361\) and the pinned six residues
\(228,425,610,752,937,1134\) from line one of the
[fixed split replay](../dirk14-m4-zero-pool-clean-chronology/replay.log).
The script verifies primality and a complete simple factorization of
\[
 D_s(X)=64D(X)=429(2X-1)^6-495(2X-1)^4+135(2X-1)^2-5
\]
at those six distinct nonzero residues, none equal to one.
No search for roots or auxiliary prime is performed.

The exact input consists of a proper \(D\)-root \(r\), all five other
proper roots \(y_i\), and an actual projective direction \([a:b]\)
satisfying the paired-fit quartic and quintics. The exact quartet of
equations is unchanged as a condition under permutation of the
complementary \(y_i\): it says one weighted integral vanishes and five
values lie in the affine trace. Choosing another first pair to test
that trace through three determinants does not change the necessary
condition. Neither fit depends on which of the complementary roots
is \(\tau\).

All six roots lift simply at \(p\); choose an embedding of their
splitting field into \(\mathbb Q_p\). The centered reciprocal of \(D\)
is Eisenstein at \(3\), so \(D\) is irreducible and its Galois action
is transitive on the six fixed roots. For any fixed real tableau and
any tested residue role, pull back the place under an automorphism
sending its actual \(r\) to the root with that residue. This assigns
the unordered other five roots to the complementary residues.
Nothing conjugates or reorders the tableau or changes its actual
physical donor history.

The parent theorem proves the homogeneous first quartic is not the
zero polynomial in characteristic zero. Thus if \(b\ne0\) the
actual ratio \(a/b\) is algebraic over the fixed splitting field;
if \(b=0\) the direction is \([1:0]\). Extend the chosen place to
the finite field of the ratio and rescale projective coordinates
in that field so their minimum valuation is zero. Their reductions
exist, not both zero, in an algebraic residue extension. All
coefficients of the fixed predicates here are integral at the place
by the denominator checks below. Therefore every exact fit gives
a common **projective** residue zero. No deduction that
\(w(y_i)\ne0\) in the residue field is made from the exact guards:
common reduced directions including any such zero are retained.

## 2. Direct polynomial construction and independent checks

For each fixed residue role use \(Q=D_s/(X-r)\), verified by monic
division and exact multiply-back. Let \(j_i=J[XQ](y_i)\), which is
\(JK_r(y_i)\) with the common nonzero scale \(rD_s'(r)\).
Compute it also by the exact termwise integral of
\(X(D_s(X)-D_s(r))/(X-r)\). The checker verifies all thirty
distinct-proper-role values \(j_i\) are units at the selected prime.
The other denominators are \(y_i(y_i-r)\), the differences of
five distinct sample nodes, and the integers \(1,\ldots,7\)
for primitive integration. They are all verified units.
Thus use \(m_i=-j_i/[y_i(y_i-r)]\).
In the parent notation this common scale multiplies all \(m_i\),
\(\widetilde R\) and the quartic by the same unit, and cancels in
the ratios \(J\widetilde R(y_i)/j_i\) of the quintics.

Construct the five degree-four Lagrange polynomials independently
checked on their five nodes. Form the primitives
\(J[X(X-r)\mathcal L_i]\) and check each by differentiation and
its zero at the origin. In the affine parameter \(a\) with \(b=1\),
the coefficient polynomials are built using
\(\prod_{j\ne i}(a+b y_j)\). This gives the homogeneous quartic
\(F=J\widetilde R(r)\) and each homogeneous quintic by testing that
\(Z_i=(a+b y_i)J\widetilde R(y_i)/j_i\) lies on one affine
function of \(y_i\). There are no projective parameter denominators.

An independent direct evaluation constructs the scalar-in-\(X\)
polynomial \(\widetilde S\) at each parameter point first, then
\(\widetilde R=X(X-r)\widetilde S\), and only then its primitive
and three numeric determinants on rows \((1,y_i,Z_i)\).
Agreement at \([0:1],\ldots,[5:1]\) verifies all affine coefficients
exactly by the degree bound; agreement at \([1:0]\) separately
verifies the top homogeneous coefficients.

Verify the affine joint monic gcd by a multiply-back of its
Bézout combination and the four quotient identities (the
all-zero case is kept). A unit gcd excludes all affine roots
over an algebraic closure, not only points in the ground field.
For the point at infinity, at least one homogeneous test must
have nonzero evaluation at \([1:0]\) to exclude it. No leading-degree
preservation assumption or factor removal is used. Common residue points are retained even if the affine degree drops
or if a residue guard vanishes; infinity is tested separately.

## 3. Bounded held replay

The attached standard-library checker is a single fixed run with
six residue roles, four input polynomials of degree at most five
per role, exact joint Bézout and division checks, and no alternative
prime, candidate enumeration, or guard saturation. Its one JSON
receipt carries the padded affine polynomials, joint gcd, four
Bézout coefficients and quotients, and infinity values.
Any one role with empty projective reduction excludes every actual
numerical \(r\) in the stated raw-12 scope, for all three repeat
statuses, by §1. If no role clears, this run by itself makes
no exclusion claim.

~~~sh
sha256sum -c SHA256SUMS
python3 -B check.py
~~~

This checker is held. No new arithmetic result or exclusion is
asserted before a verified receipt.
