# Formal certificate: localization and reduction

[PrefixLocalization.lean](../../lean/RKCert/ReviewedNative/PrefixLocalization.lean)
proves the localization and surjective coefficient-map theorems of the
adjacent written note, including the local-to-global criterion at maximal
ideals and the Z/8 residue-field counterexample. It uses the previously
certified recursive prefix module and whole-tableau homogeneity.

Rather than manipulating coefficients of an annihilating polynomial, the
formal proof applies the geometric factors directly to the diagonal
degree-scaling operator. Successive factors kill grades 0, 1, and so on.
Working backwards from the resulting zero vector proves that, if a
submodule is invariant under degree scaling by a unit, it is also
invariant under the inverse scaling. This works over rings with zero
divisors and does not divide by differences of geometric factors.

The actual localization result clears the denominators of the finitely
many tableau entries, using one common denominator for the stage
matrix and one for the output coefficients. The degree-scaling
inversion lemma then proves that the feasible row module over the
localized ring is exactly the span of the coefficientwise image of the
old module. An explicit common-denominator lemma for that span, a finite
literal-tree index obtained from the existing exhaustive enumerator,
and a finite-coordinate equality-clearing lemma yield the maximal
localization theorem even when the coefficient map has a kernel.

The surjective map theorem lifts tableau coefficients independently.
The nonreduced counterexample is proved using the explicitly checked
scalar identity in Z/8, its bush moment relation, and the reduction of
the prescription to zero in Z/2.

The semilocal optimal universal-width theorem in Section 3 remains
a written proof with exact CRT replays, not part of this Lean certificate.
There is no assertion that individual minimum stage counts localize.

Audit: ai-generated/lean/AuditPrefixLocalization.lean, 30 declarations.
The compilation and axiom checks pass on Lean 4.34.1, 4.36.0 and
4.37.1 with the corresponding mathlib pins. No sorryAx. The original
replay and manifest are unchanged.
