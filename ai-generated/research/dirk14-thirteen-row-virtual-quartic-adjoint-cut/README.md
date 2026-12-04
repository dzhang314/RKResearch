# A thirteen-row order-fourteen cut depending only on the virtual quartic

A regular twenty-stage DIRK construction with thirteen rough stages, a pair of hidden stages and five measured stages was being tested with a later final internal measured stage. A cut after thirteen physical rows supplies a necessary condition on the **four virtual abscissae alone**. For the positive scalar rule of the pinned order-twelve example, the condition fails for all possible choices of the early rough abscissae and all the reverse rows; an affine polynomial of previously undetermined shape cannot repair it. No other scalar rule, support geometry, or unrestricted DIRK stage count is excluded.

## Hypotheses and grade accounting

The measured sites are 0, three internals and 1. The first thirteen rows contain 0, the two independent hidden rows, all three internals and seven roughs; the last seven rows contain six roughs and the terminal measured site. The order within either group is immaterial. Let M₀ be the monic hull of 0 and the three internals, P the monic quartic with the four distinct virtual roots z, Q the affine pole divisor, B the monic seven-rough prefix hull and H the monic six-rough suffix hull. All these sites and the pole satisfy the distinctness and nonvanishing assumptions of the pinned regular simple-pole model. The real scalar rule on the five measured and four virtual sites is exact through degree thirteen with nonzero virtual masses Ω_z. The rough mark is g=P/Q on roughs and zero on measured sites; its values on hidden sites are immaterial below. Assume the regular support law

    Ω_z = −κ Q(z)²/[P′(z) B(z) H(z)],   κ≠0.

Through forward grade seven, use scalar columns of degree ≤7 with their ordinary monomial models, g times polynomials of degree ≤4 with zero model, and two freely adjustable hidden coordinates with zero model. The forward grade is the tree size minus one. The marked degrees are available from the actual grade-four f=Qg and grade-six g: divide a quartic by the affine Q to write it as Q times a cubic plus a constant, then multiply the genuine marks by clock powers. Possible hidden corrections can be absorbed by the two hidden columns. On the left, b times a scalar polynomial of degree d has cost d and b times g has cost three with zero scalar model; b times g times a quadratic therefore costs at most five. The true order-fourteen equation on a cost-five row paired with A applied to a grade-seven column has size at most 5+1+7+1=14. For a scalar model π on the left and p on the right its value is ∫₀¹π(x)∫₀ˣp(t)dt dx; zero-model terms contribute zero. These hypotheses are realized by the earlier tableau, but are not asserted of arbitrary DIRK tableaux.

## The cut

Write Jp(x)=∫₀ˣp and J*p(x)=∫ₓ¹p. For S of degree ≤3 seek a right vector with scalar model M₀ S, zero on all first thirteen coordinates. At the measured sites it already vanishes. On the roughs one must interpolate −Q M₀ S/P on the seven roots of B by a quartic. The rank-two interpolation obstruction is vanishing of the degree-six coefficient for those values and for their product by X: if both vanish, the interpolant has degree ≤4. In cardinal form these are the sums of the corresponding values divided by B′(u). Transferring both sums to the four virtuals by partial fractions gives, up to a shared sign, ν(S) and ν(XS), where

    ν(S)=Σ_z N_z S(z),       N_z=−Q(z)M₀(z)/[P′(z)B(z)].

There is no residue at infinity even for XS: the numerator has degree ≤9 and PB has degree eleven. The two genuine hidden columns cancel the two residual coordinates on the hidden sites. It is sufficient that these right vectors exist; they need not span a whole graded space.

The cost-five left row b(1−X)(P−gQ) is supported in the prefix. Its scalar model is (1−X)P. By lower triangularity, pairing with A of any suffix-supported right vector is zero. Therefore L₀(S)=∫₀¹(1−x)P(x)J(M₀ S)(x)dx belongs to span(ν,ν∘X) on cubics. The cardinal basis at the four distinct virtuals shows that an affine U exists with k_z=N_zU(z), where k_z=L₀ evaluated on the z-cardinal cubic. We assume all k_z are nonzero (verified below for the specified rule), so U does not vanish at any z.

Put D=J*((1−X)P). Integration by parts and exact scalar quadrature give

    k_z=Ω_z M₀(z) D(z).

Indeed D(1)=0, M₀ vanishes at all other measured sites, and deg(D M₀ S)≤13. The defining integral for L₀ gives the same k directly from just the three internal measured sites.

Define π as the degree-at-most-four interpolant with π(1)=0 and π(z)=D(z)/U(z) at all four roots. Then π(z)=−Q(z)/[Ω_zP′(z)B(z)]=H(z)/[κQ(z)]. Hence ρ=(H/κ−Qπ)/P is a polynomial of degree ≤2. The cost-five row b(π+gρ) vanishes at the terminal and all six suffix roughs. Its scalar model is π. Repeating the causal pairing gives Λ(S)=∫π J(M₀ S) in span(ν,ν∘X), again on cubics. Integration by parts and degree-thirteen quadrature express Λ(S)=Σ_z Ω_z M₀(z)(J*π)(z)S(z); the same argument or cardinal interpolation gives ν(S)=Σ_z Ω_z M₀(z)π(z)S(z). The weight factors are nonzero. Thus some affine V satisfies the following **virtual-quartic criterion**:

    Uπ ≡ J*((1−X)P) (mod P),   Vπ ≡ J*π (mod P),
    deg π≤4,   π(1)=0,   deg U,deg V≤1,   U(z)≠0.

It is a necessary design criterion, not a sufficient stage construction. It has no physical clock, output weight or scalar mass in its statement.

## Full projective affine-shape check for the pinned scalar rule

If U is nonconstant, normalize it to h−X: its other nonzero scalar multiplier only rescales ν and Λ, which does not change the rank. At the four virtuals the weights are k_z/(h−z). Multiply both ν and π by P(h); using d_z(h)=P(h)/(h−z), the resulting ν and Λ have coefficients polynomial in h of degree at most three. Their X-shift satisfies ν(XS)=hν(S)−P(h)L₀(S). Since P(h)≠0, the necessary containment is rank(L₀,ν,Λ)≤2 on cubics. Use the four three-column minors on (1,X,X²,X³). Each has degree at most five, not six: the leading ν coefficient is precisely L₀. The two minors on columns (0,1,2) and (0,1,3), each padded to degree five, have a 10×10 Sylvester determinant separated from zero, so no h can work. No degree-five coefficient is removed. For instance a common root would make the length-ten vector (1,h,…,h⁹) a right null vector of that displayed Sylvester matrix, irrespective of any leading degree drop.

A nonzero constant U is treated independently: normalize it to one, and compare ν,ν∘X,Λ without replacing ν∘X by its singular projective limit. The minor on (0,1,3) is separated from zero. U≡0 is excluded by k_z≠0. The computation uses certified real parameters, Arb directed enclosures, exact bounds on polynomial degrees, and independent checks of both ordinary integrals against the exact scalar quadrature. Run python cut13.py with python-flint and the SHA-pinned sibling packets; compare expected.txt.
