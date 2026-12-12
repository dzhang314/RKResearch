# Fixed f12 pair roles only, without a degree-24 context

This tests only the twelve **fixed** pair
roles for the degree-twelve repeated-good residue at 19 in the
existing earlier-ghost, all-live, first-weighted-fourth real
DIRK14 width-20 chart. Its exact [ground type](../dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-one-exterior-all-live-weighted-fourth-guarded-norm-p19-repeated-good-f12-ground-type-preflight/RECEIPT.md)
is \((1,1,1,2,2)\); no other parameter component is accessed.
There is no moving-role arithmetic, degree-24 field, fifth
companion, derivative, valuation, lift or parameter exclusion.

## 1. Fixed role coverage in the exact degree-twelve base

The exact preflight gives \(f_{12}\), the monic septic, and its
\(X^{19^{12}}\) residue in the degree-twelve coefficient basis
over \(\mathbb F_{19}\). Check their coefficient hashes and the
base irreducibility certificate, and recover the same quotient
representation using just the degree-twelve field. Verify the
Jacobi formula for the monic septic in that basis. Recompute
the \(q=19^{12}\) modular power before extracting
\(G_1=\gcd(W_t,X^q-X)\), the three fixed roots. Split \(G_1\)
only inside this degree-twelve base. Factor its coprime degree-
four complement into two irreducible monic quadratics over
the same base. Check their exact product, actual factors and
the separate irreducibility tests \(X^{q^2}=X\bmod g_2\) and
\(\gcd(g_2,X^q-X)=1\). Do **not** construct either quadratic
root or any splitting field. Order the three actual fixed
roots and the two quadratic factors by their explicit base
coefficient arrays. Their seven slots now have Frobenius
permutation \((3\,4)(5\,6)\); the three fixed roots are
indices \(0,1,2\).

The role \((r,u;\{a,b\})\) has distinguished ordered clocks
\(r,u\) and an unordered pair of earlier clocks. To be fixed,
\(r,u\) must be two distinct fixed roots. Only one fixed root
then remains; it cannot supply two fixed labels for the pair.
The two possible invariant pairs are exactly the entire
transposed root slots of one or the other quadratic.
Thus there are \(3\cdot2\cdot2=12\) fixed roles. All 408 other
individual roles lie in 204 length-two orbits. The source
enumerates and hashes this entire index partition of 420 roles
and independently checks that the twelve fixed indices are
exactly the described ordered \(r,u\) plus swapped-pair cases.
It evaluates no other representative.

## 2. Descend the fixed pair and retain every projective case

In a fixed role let \(g_2(Y)=Y^2+A Y+B\) be its selected monic
quadratic. Substitute \(a=Y\), \(b=-A-Y\) into the original
\(M,F\) and polynomial guard from the
[two-cubic proof](../dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-one-exterior-all-live-weighted-fourth-two-cubic-resultant-p19-preflight/README.md), and evaluate at
\(D=0,\ldots,7\). The formal root substitution is solely in
the polynomial ring of the existing base; each scalar result
is reduced by monic \(g_2\), never evaluated at a quadratic
root. The pair and guard are symmetric under swapping \(a,b\).
In the free basis \(1,Y\), that swap sends a linear coefficient
\(v\) to \(-v\). In odd characteristic its invariants are
exactly the constants. Check this descent on every sample.
The coefficients of degree-at-most-three \(M,F\) and
degree-at-most-six guard are then recovered by interpolation
in characteristic 19. Verify the extra samples independently
of the minimum interpolation sets. This is an exact way to
compute the original polynomials over the base, not a restriction
of the diagonal to the eight sampled values.

Check the padded \(6\times6\) Sylvester rank and determinant
against finite monic gcd and common infinity multiplicity
\( \min(3-\deg M,3-\deg F) \) over the nonzero forms. One zero
form leaves the other whole cubic; both zero forms leave the
entire projective line. In all other cases the homogeneous
gcd degree is the finite degree plus the infinity contribution,
and equals the Sylvester corank, by the relatively prime
complementary forms' relation module. Thus all finite cases,
degree losses and possible infinity points are accounted for.
For a nonconstant finite gcd report its exact factor with
multiplicity, and partition its radical by gcd with the actual
reduced guard. Keep the guard-zero part and the guard-unit part;
neither is an exclusion. The no-affine-infinity test uses only
the two cubic leaders and does not substitute into a finite guard.

## 3. Budget can settle moving nonvanishing without testing it

At this exact good residue, the formal role product has total
order six and each normalized clock divisor is a unit.
For a vanishing fixed role, constant row elimination forces the
formal determinant order to be at least its Sylvester corank.
Add these charges over all twelve fixed roles. A vanishing
moving role comes in a full Frobenius orbit of length two,
with at least one order per role because polynomial pair
identities commute with this field automorphism. Thus if the
fixed charge is at least five, there is less than two total
remaining orders and all 204 moving orbits are certified
nonvanishing **by budget alone**. This is not a projective
fifth exclusion of the fixed survivors. The exact earlier S1
split also requires at least two individually vanishing roles;
if that condition is inconsistent with any claimed budget
classification, stop and retain all support. If the fixed
charge is less than five, all 204 moving orbits remain open and
unchanged; there is no attempt to construct a degree-24
context or make any moving-role claim. This uses only residue
Frobenius and formal orders, never a physical ordering or
numerical diagonal valuation.

## 4. Fixed scope and resource cap

Only one proposed **15-second** process: two live parents, one
degree-twelve modulus, the factorization and roots in this
base as above, 96 small polynomial substitutions (eight per
fixed role), twelve rank/determinant and gcd records, and an
integer coverage check for all 420 slots. A failed pin, census,
formula or budget is a diagnostic, not permission to drop a
factor. No moving-role field, jets or fifth work is implemented.

Verify the pinned arrays for the raw support of degree 666 and
its untouched complement of degree 594; separately retain the
joined prime-field support of degree 642 and its untouched
complement of degree 570. The actual prime-field exclusion is
from the already pinned f12 ledger, not from this pair test.
The selected degree-72 mass is untouched under either accounting.
See the [exact fixed-role receipt](RECEIPT.md) for the single run.

~~~sh
sha256sum -c SHA256SUMS
bash fixed12.sh
~~~
