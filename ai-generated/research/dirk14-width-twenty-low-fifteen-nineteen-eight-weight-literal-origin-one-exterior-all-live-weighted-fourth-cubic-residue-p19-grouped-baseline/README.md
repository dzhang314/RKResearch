# Grouped degree-three baseline sieve at 19: verified slice zero

This source checks the marked and first-adjoint pair of
cubics in the same real, early-ghost, first weighted fourth DIRK14
chart as the [sealed 16-parameter pilot](../dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-one-exterior-all-live-weighted-fourth-cubic-residue-p19-pilot/README.md).
It does not analyze fifth conditions or change the unrestricted stage bound.
Only the exact crosscheck and slice zero were run for this packet.

## 1. Fixed coverage and fields

For a hypothetical parameter of rational degree three, the
sealed pilot's place argument gives a unique unramified place at
19 with residue degree three and an integral parameter. A pole of the
diagonal is **not** ruled out. The pilot's critical polynomial factors
into simple irreducibles of degrees two and ten. Therefore no cubic
parameter gives a repeated hull after reduction. Also
\(W_t(0)=-8+7t\ne0\), and the degree-seven leading coefficient is a
unit. Thus the seven actual distinct proper roots lift the seven
distinct nonzero residue roots separately. All that is reduced below
is polynomial equations, not RK rank or order.

Use one fixed cubic model \(\mathbb F_{19}[u]/(u^3+2)\). Select the
least coordinate tuple in each three-element prime-power Frobenius
orbit of a nonprime parameter. Its degree-three minimal polynomial
is computed by the conjugate product, with the coefficient embedding
checked. This covers exactly \((19^3-19)/3=2280\) orbits, sorted by the
identifier \((a,b,c)\) for \(T^3+aT^2+bT+c\); division into the checked
24 disjoint slices of 95 exhausts this list. The first 16 identifiers
must match the pinned pilot's 16. No additional residue parameter or
prime is considered.

The exact relative hull factorization at each parameter determines
its splitting multiplier \(m\), one of \(1,2,3,4,5,6,7,10,12\).
Within each process cache one field of degree \(3m\) and one embedding
of the same fixed cubic parameter model for each \(m\) used. Thus one
chooses a root of the fixed cubic at most nine times, not a root of
each parameter's minimal polynomial separately. Reconstruction of
the split hull and the relative \(19^3\)-Frobenius cycle lengths is
checked against the factorization. There is no actual field
transitivity assumption on the real tableau.

## 2. Grouped, projective baseline

For a fixed \(t\), group by endpoint \(r\) and unordered triple \(T\)
of distinct earlier proper roots. There are \(7\binom63=140\) such
groups, each with three possibilities for the chronological third
label \(u\in T\), and hence 420 raw roles. The marked cubic \(M(D)\)
is symmetric in the triple. The first-adjoint cubic \(F_u(D)\)
depends on the chosen third. Evaluate the three shared moment and
marked quantities once. In the \(\widehat S_c\) term use the explicit
integrations
\[
 C_j=\int_0^1 x^{j+1}(rx-a)(rx-b)\,dx,\qquad
 \widehat S_c=\ell_0(C_1-C_0)+\ell_1(C_2-C_1)
\]
when \(T\setminus\{u\}=\{a,b\}\) and
\(\widehat\ell(x)=\ell_0+\ell_1x\). This is an exact equivalent of
the original primitive formula.

For \(M\ne0\) the finite shared supports of \(M,F_u\), as \(u\)
varies, are the zero set of
\[
 \gcd\!\left(M,\;\prod_{u\in T}(F_u\bmod M)\bmod M\right).
\]
No individual minimal gcd multiplicity is inferred from this
aggregate. A constant nonzero \(M\) has no finite shared point.
For zero \(M\) assess the actual \(F_u\)'s instead; a zero \(F_u\)
allows every finite \(D\) in that role. The computations take place
over a field containing all seven residue clocks, and positive gcd
degree detects a root in an algebraic closure, not just in that
field.

Independently, a common projective point at infinity is possible
exactly when the marked cubic coefficient of \(D^3\) vanishes and
some first-adjoint coefficient of \(D^3\) vanishes. Padded cubic
forms are essential for this step. To reduce an actual diagonal
at a place use primitive coordinates either \([1:D]\) or
\([D^{-1}:1]\). Their reductions are nonzero projective coordinates,
and both cleared characteristic-zero equations remain valid there.
An affine leading degree drop is not permission to divide by any
genuine physical guard in this residue. No such guard is used to
discard a point.

The relative Frobenius permutes \(r,T\) and all three choices of the
third label in each group. Evaluating one group representative and
all three choices covers the entire group orbit. Orbit tables are
cached by the verified cycle permutation, and their lengths add to
140 for each parameter. This covers each of 420 roles exactly once
in the represented count, even if a group stabilizer exchanges
third-label choices.

## 3. Exact residual output, not inline resolution

The script only accepts a bounded slice index or the bounded
independent crosscheck below. For a surviving baseline group, it
reports **every** surviving physical role choice, not a count
without coordinates. The record includes the finite monic pair
gcd (null means both forms are zero and every finite diagonal is
allowed), minimum padded order at infinity (null means both
forms are zero), and the physical guard polynomial reduction
for the representative. A value of zero for the infinity order
means no point there. No finite root factorization or fifth
calculation is performed.

For portability the residual packet gives the actual splitting-field
modulus, fixed parameter model embedding, parameter residue, all
seven root coordinates and the relative Frobenius permutation.
Each residual member explicitly lists all physical index tuples
\((r,u,a,b)\) covered by transport of its representative, with
\(a,b\) ordered only for indexing. Apply successive \(19^3\)-powers
to the representative coefficient tuple to recover the polynomial
for each such role. No omitted field elements need be enumerated
to characterize the exact possible finite diagonal roots. A residue
survivor is not an actual solution or proved lift.

## 4. Recorded crosscheck and slice zero

The exact crosscheck matched the already verified 16 parameter orbits:
6,720 raw four-index roles, 1,118 independent normalized/padded
representatives, and 396 grouped representatives. All comparisons of
the two full polynomials and guard scaling passed, with no survivors.

Slice zero is the first 95 lexicographic cubic parameter identifiers,
from \((0,0,2)\) through \((0,14,11)\), listed individually in the
transcript. It covered 39,900 raw roles via 2,650 grouped representatives.
There were **no finite or infinity survivors**. The baseline therefore
excludes exactly those 95 cubic residue orbits for a candidate in the
stated chart; this adds 79 orbits to the independently ruled-out 16.
The other 2,185 cubic parameter orbits were not checked. No global
degree-three, other-chart, or unrestricted stage conclusion follows.

Both verified modes terminated normally, with observed wall times
1.376 seconds and 1.970 seconds. The following replay inputs and both
literal outputs are fixed. No fifth or residual-root arithmetic was
used.

## 5. Crosscheck and hard operation caps

The separate mode **crosscheck** uses exactly the 16 already
verified pilot parameter identifiers, no others. It first checks
the new grouped baseline. Independently it evaluates the
pinned normalized polynomials at the individual four-role
Frobenius representatives, checks the full polynomial/guard
scale conversions, and checks the padded \(6\) by \(6\) Sylvester
determinants against the already recorded no-residual result.
Both routes cover 6,720 raw roles and the independent route
must count the sealed 1,118 four-role representatives. It is not
a crosscheck on any of the 2,264 untested orbits.

One reviewed slice evaluates 95 parameter orbits, at most
13,300 marked-group evaluations and 39,900 first-adjoint cubics
before Frobenius compression. It produces at most 39,900
raw residual role indices and never omits one for budget or
because its guard vanishes. A complete batch of 24 such slices
would have the fixed caps 319,200 groups and 957,600 first-adjoint
cubics. In a process there are 6,859 fixed-field parameter
elements in the initial enumeration and at most nine cached
split embeddings. Relative splitting degree is at most 12,
absolute at most 36. Every diagonal equation is a cubic;
the group modular products are of degree at most four before
reduction, and finite gcds involve degrees at most three. The
crosscheck uses at most 4,480 grouped bank evaluations (each
has three first-adjoint cubics) and 6,720 individual padded
determinants. No field size, determinant dimension or slice
length depends on whether the algebra happens to pass.

Every invocation is hard-capped at 60 seconds. Any timeout or
failed assertion denotes an incomplete slice; do not treat
partial stdout as full coverage. Preserve all returned residue
exceptions for separately authorized analysis. The Frobenius
endpoint-polynomial norm is an optional theoretical alternative
in the planning note, not implemented here.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash baseline.sh crosscheck | diff -u expected-crosscheck.txt -
bash baseline.sh slice 0 | diff -u expected-slice0.txt -
~~~
