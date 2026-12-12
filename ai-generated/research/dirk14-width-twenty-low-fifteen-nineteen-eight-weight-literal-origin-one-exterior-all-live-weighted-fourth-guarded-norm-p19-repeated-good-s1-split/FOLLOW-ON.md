# Gated follow-on only: projective singleton and derivative split

No work on these stages runs through the ground split entry point.
The zero-clock factor \(C^{12}\) is not included in either plan.

## 1. If the singleton support is nontrivial

Use the unchanged \(S_1,S_r,S_u,S_{\rm sum},S_{\rm prod}\) bank
modulo \(H_{\mathrm{one}}\). Independently certify \(S_1\) is a
unit before inverting it. Then the other four entries divided by
\(S_1\) are exactly \(r,u,a+b,ab\) of the unique role at every
component, since the same one summand survives in all five sums.
Recheck the two individual roots, the quadratic pair, all clock
difference units and exact monic quartic/complement division in
the residue hull. A failure is diagnostic, not permission to drop
a component. The existing two independent constructions of the
fifth companion can descend from the free quadratic algebra with
\(Y^2-(a+b)Y+ab=0\), only using these paid unit clock factors.
Retain both original cubic forms and the cleared homogeneous
fifth cubic \(K\) as in the earlier CRT source. No reduced
diagonal guard is inverted.

The unique vanishing role may have parameter order **six**, not one.
Its Sylvester matrix need not have rank five. Instead form the
\(6\times9\) matrix of \(M,F,K\) each multiplied by
\(d_0^2,d_0d_1,d_1^2\), in the homogeneous degree-five basis.
Over any component field it has rank six if and only if the
three padded binary cubics have no common projective root.
Indeed, a common root induces a nonzero functional on degree-five
forms (one of \(d_0^5,d_1^5\) evaluates nonzero), annihilating the
entire column span. Conversely, extend to the algebraic closure
without changing rank. If there is no common root, at least one
form is nonzero. Its finite set of projective zeros, possibly
including infinity, gives finitely many proper evaluation
hyperplanes in the span of the three forms. That field is
infinite, so choose a linear combination outside all of them.
The chosen nonzero form and this combination are coprime
binary cubics; their usual padded Sylvester subspace has full
degree-five span, since quadratic multiplier relations between
coprime cubics are zero. This proof also allows one or more input
forms to be identically zero; if all are zero, the matrix has
rank zero and every projective point remains.

Take the gcd of the modulus with all \(\binom96=84\) maximal
minors, or exactly verify that same ideal by a later independent
matrix certificate. The output is a survivor polynomial, not
an assumption of generic rank. Neither a choice of affine
diagonal chart nor a reduced guard zero precludes a survivor.
This is a separate proposed source and arithmetic phase.

## 2. If several roles vanish

For \(t\) a root of an irreducible factor of
\(H_{\mathrm{many}}\), work in the splitting field of the
square-free residue hull. Lift each root \(w_j\) to a formal
power series at \(T=t+z\). Its linear coefficient is
\[
      -J_6(w_j)/(J_7'(w_j)+tJ_6'(w_j)).
\]
The denominator is an earned residue unit. For each role \(i\),
substitute these labeled series into the padded Sylvester
matrix \(L_i(z)\). Its role resultant is \(R_i(z)=\det L_i(z)\);
the first derivative is the division-free identity
\[
 \dot R_i(0)=\operatorname{tr}\bigl(\operatorname{adj}L_i(0)\dot L_i(0)\bigr).
\]
No inverse of \(L_i(0)\) is needed. At a vanishing role, the
normalized derivative equals \(\dot R_i(0)/B_{\star,i}(0)\) by
the quotient rule, since that clock divisor is a unit. Thus
the normalized role is simple if and only if \(\dot R_i(0)\)
is nonzero; a zero derivative costs at least two orders.
If \(k_i\) is the Sylvester corank, it costs at least \(k_i\)
orders: elementary row operations over the constant splitting
field give \(k_i\) rows divisible by \(z\). In particular
a simple role has rank five. The ordinary derivative of the
whole norm is zero at multiplicity six and is **not** this test.

Frobenius over the parameter residue field permutes the roles,
preserving every vanishing order \(\mu_i\) since the formal
variable \(z\) is fixed. The exact normalized norm identity and
multiplicity six yield
\[
                     \sum_{\text{vanishing orbits }O}|O|\mu_O=6 .
\]
Every positive term costs its orbit length, or at least twice
that length for zero derivative. This prices at most six
individual vanishing roles. Six are all simple; five consist
of four simple roles and one nonsimple role of order exactly
two, fixed by Frobenius. Roles of orbit length greater than
six are impossible. This computation does not constrain the
residue of a diagonal beyond the actual homogeneous forms.

For a cheap future factor-type preflight, start with the
smallest unexcluded nonlinear parameter factor (degree 11)
if it occurs in the multiple-role support. Extract it by taking the gcd with \(T^{19^{11}}-T\) and
dividing out the degree-one part found by gcd with \(T^{19}-T\).
Since 11 is prime, those two identities plus degree 11 also
certify irreducibility independently.
Only after that, factor the one monic septic over
\(\mathbb F_{19^{11}}\), and verify each irreducible factor.
No hull root fields need be constructed in that preflight.
A seven-cycle forces every ordered clock role period seven.
Any five-cycle also forces every role period divisible by
five, since four chosen clocks cannot all lie among the
two other roots and the unordered pair has size only two.
Both patterns are incompatible with total mass six.
For a \((6,1)\) pattern every role has period six, so just
one simple orbit vanishes. For \((4,3)\) the periods are
4 (roles contained in the quartic cycle), 6 (\(r,u\) in
the cubic and the pair opposite in the quartic), or 12
(all others). Only the period-six contribution is possible;
there are two candidate orbits, and exactly one is simple.
These are conditional factor-shape deductions, not claims
about any uncomputed factor. Otherwise use the computed
Frobenius permutation and safe bound of 420 roles. The
splitting degree of a square-free septic is the least
common multiple of its factor degrees and is at most 12.

For any surviving role use the ordinary finite gcd of \(M,F,K\)
and separately their common infinity criterion (all three cubic
leaders zero). If all three are identically zero, retain the
whole projective line. Record every finite guard-zero factor
and all infinity points. A factor of the finite gcd dividing
the reduced diagonal guard is not an exclusion. A residue
survivor need not lift.

## 3. Distinguish unit tests from a genuine valuation test

Once a simple role and its projective point are earned, the
linear homogeneous gcd of \(M,F\) follows from rank five:
for two nonzero cubics with homogeneous common divisor of degree
\(k\), their quadratic multiplier relations are the coprime
complementary forms times a form of degree \(k-1\); the nullity
is \(k\). An identically zero input gives corank at least three.
The unit leading coefficient of the necessary norm has already
established that the actual parameter is integral at any place
above 19, where all labeled hull roots are integral as well.
Reduce the actual diagonal in primitive integral projective
coordinates after extending the place, without an affine
integrality assumption.
In the affine chart of that point, at least one of the two
forms has a simple root in the diagonal coordinate;
otherwise the common divisor has degree at least two.
Factor out that locally simple root formally. The complementary
resultant is a unit at the residue point, since there is no
other shared root and the factor removed was simple in its
own form. Differentiating along the factored root shows
that \(\dot R_i\ne0\) is equivalent to a unit determinant
of the two-by-two Jacobian with respect to parameter and
local diagonal coordinate. At infinity take the reciprocal
coordinate by swapping homogeneous variables, a unit change
of variables rather than an assumption of diagonal integrality.

Over the unramified 19-adic extension with the selected
residue splitting field, simple clock roots are analytic in
the parameter throughout its residue disk. The two-by-two unit
Jacobian gives a unique Hensel lift of the common point, even
in an arbitrary compatible complete valued extension: the
difference equation of two possible zero pairs factors through
a matrix reducing to the same invertible Jacobian. A
single further verified 19-adic digit could therefore
reject a simple-role residue survivor if the homogeneous
\(K\) evaluates nonzero modulo \(19^2\) at its **actual
unique** lift. First Hensel-lift the selected clocks at a
parameter representative; then solve the two linear corrections
and evaluate \(K\) only with paid unit denominators. Divide
by 19 only on already verified multiples of 19. A zero
reduction of an originally nonzero guard is not itself a
contradiction; neither \(\dot R=0\) nor formal order in
\(z\) assigns a 19-adic valuation to any actual coefficient.
Multiple-contact survivors and every unscreened place remain open.
