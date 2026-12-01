# Original real DIRK14 M6 (1,1), two shared roots: weighted AAR fifth forbids a proper repeat sixth

**Exact scope.** Take an original real lower triangular width-19 ordinary order-14 RK tableau, full E11 and M6 double gain, in the node-local constant-forward (1,1) [cleanless two-shared chart](../dirk14-m6-one-one-node-local-constant-cleanless-menu/README.md), j=2. In either actual retained bank assume AAR and a weighted regular fifth (the fourth is already a weighted regular). Its sixth actual head cannot be the second amplitude at either mark. The proof works even if the target mark is the affine pole. A numeric-zero or weighted-regular sixth is not excluded here.

## 1. Exactly eight opposite regulars and their true advanced formal lift

Use the [original retained boundary](../dirk14-m6-one-one-node-local-constant-raw-boundaries/README.md). All fifteen actual head representatives are raw 3 through 17, keeping the earlier-forward representative of the unique duplicate. Thus the two true retained directions are opposite on one list. Use x for the genuine AAR bank (either actual physical orientation), y=1−x for the other. Ordinary numerical moments, the fixed Lobatto measure and D reflect, without reversing any physical dependencies or assuming individual signs.

Let a,b be the two actual first proper marked labels in x, and let z,m,n be the third, fourth, and fifth genuine nonzero weighted regular clocks. The [true AAR fourth](../dirk14-m6-one-one-node-local-constant-two-shared-aar-weighted-fourth/README.md) gives the actual rational z and actual rational fourth contact at m. Write J=(x−a)(x−b), D=J D₀, P=J P₀, with P₀ an affine factor and actual pole θ in x. Thus the four missing fixed roots d of D₀ are disjoint from the actual head hull. Write B=(x−z)(x−m)(x−n), the monic cubic of the three known-side regulars.

Suppose the sixth is a proper second amplitude at r∈{a,b}. In the opposite bank that is its **first** amplitude at the reflected r, preceded by exactly the other eight regulars. Indeed only the three listed regulars preceded this sixth head in x and the total is eleven. The opposite earlier list can include the other mark, which does not affect the [formal-cardinal grade-six bound](../dirk14-m6-one-one-node-local-constant-shared-formal-cardinal-regular-budget/README.md). That theorem constructs the *original* grade-six localized input for the target in either bank and proves that its genuinely advanced scalar contact is a nonzero polynomial of degree at most eight. In x coordinates it has the form, after a harmless choice of scalar normalization of P₀,D₀,

    P₀(x) I_r(x) − D₀(x) U₄(x),
    I_r(x) = ∫₀^(1−x) Q_(1−r)(y) dy,

where Q_(1−r) is the true fixed reflected degree-six cardinal and deg U₄≤4. The eight actual earlier regular labels in the opposite bank, now in x coordinates, are eight simple roots. Thus the polynomial is a nonzero scalar multiple of their monic hull H₈. At any missing label d,

    λ H₈(d) = P₀(d) I_r(d),    λ≠0.

Every P₀(d) is nonzero by coprimality. The fixed cross-primitive I_r(d) is also nonzero: it is the [fixed proper cross-cardinal read](../dirk14-m6-one-one-node-local-constant-gram-clean-exits/README.md) for the distinct proper labels 1−r and 1−d, and is checked independently here.

## 2. Pay the pole by a true four-point missing-mass calibration

The simple numerical actual head hull is K=J B H₈. Retain a label in this hull even if an actual signed numerical pool there vanishes. The actual ordinary-minus-fixed Lobatto measure from the cleanless menu §4 has numerator −Γ P₀² on K D₀, with Γ≠0. The two clean endpoint masses already cancel in that subtraction; any separate regular head that uses an endpoint is counted in K. At each missing proper d, the difference mass is the true constant −β_d of the fixed Lobatto rule, and K(d)D₀′(d)=B(d)H₈(d)D′(d). Consequently

    B(d) H₈(d) = Γ P₀(d)² C_d,     C_d=1/[β_d D′(d)].

Combining with the paid opposite contact and cancelling only the nonzero missing evaluations gives

    B(d) = γ (d−θ) C_d/I_r(d)

for one genuinely nonzero scalar γ. This does not divide by P₀ at either marked support, and neither ordinary class signs nor an ordinary amplitude normalization there is assumed.

Let Q₀,Q₁ be the degree-at-most-three interpolants of C_d/I_r(d) and d C_d/I_r(d) on the four actual missing fixed labels. The last identity uniquely gives B=γ(Q₁−θ Q₀). Its actual root z is already known from the true AAR primitive. The arithmetic verifies the pivot Q₀(z) nonzero on every label assignment, determining the original pole itself:

    θ = Q₁(z)/Q₀(z).

In particular the two other actual early regulars are roots of the genuine quadratic (Q₁−θ Q₀)/(x−z), with full leading coefficient checked. This derivation uses no hypothesis that a future weighted site lies at any fixed label; those four labels are genuinely missing.

The actual fourth m must also satisfy the weighted AAR E4 with its true regular ratio T(t)=φ(z)(z−θ)Λ(t)/[(t−θ)Λ(z)], Λ the monic missing quartic. Clearing the genuine nonzero pole denominator and removing the actual earlier squared regular factor (x−z)² gives the true degree-at-most-eight cofactor from the AAR fourth proof. The actual m differs from z and is not at the pole; the checked equation is at that actual row, not any hypothetical fifth fit or grade-eight model.

## 3. Exact small replay

At each of 1237, 202751, and 202987 all six proper roots of monic D/429 have distinct residues and the factorization is rebuilt. All 30 ordered first two proper marks and both choices of r are included: sixty actual saturated opposite hulls per prime. The arithmetic evaluates the actual fixed Lobatto cardinal integrals for C_d, obtains all opposite primitives, verifies all denominator units including Q₀(z), and checks the true degree-two and degree-eight polynomials both have their full leads. Every gcd is constant. In the direct mode it proves the same incompatibility by the padded ten-column Sylvester determinant and independently by the norm of the contact remainder modulo the monic quadratic. It also checks the primitive in the other variable by explicit reflection and the interpolation by divided differences.

Choose a place of the fixed splitting field over any checked prime. The genuine early z, the fitted θ and all hull/contact coefficients are integral with their required denominators verified as units. Any true common m would make the characteristic-zero padded determinant zero before reducing m. Its checked nonzero residue is a contradiction. The full degree leads guard homogeneous infinity; neither a selected real root branch nor an unmeasured signed ordinary mass is assumed integral.

Thus after a genuine AAR and a weighted fifth, the sixth cannot be a second proper amplitude. The numeric-zero and new weighted-regular sixth cases require separate true contacts.

~~~sh
bash replay.sh
bash replay.sh direct
sha256sum -c SHA256SUMS
~~~

Python with python-flint. No new Lean theorem or general stage-bound claim is asserted.
