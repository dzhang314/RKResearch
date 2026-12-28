# Lean certificate for the sharp asymptotic lower coefficient

**Status (28 December 2026):** the leading coefficient of the uniform
lower bound is now kernel-checked in Lean 4.34.1, 4.36.0 and 4.37.1.
This is a formalization and extension of the lower argument in
[Marlon Moenius's stage-threshold preprint](https://doi.org/10.5281/zenodo.25683014),
especially its Section 11. The quantitative remainder exponent in the
written audit is **not** asserted by this certificate.

For every rational ε > 0 there is an integer p₀, depending only on ε,
such that for every p ≥ p₀ and every n-stage lower-triangular RK tableau
of order p over a nonzero commutative unital ring,

    (2 - ε) p³ ≤ 9 n².

Order means the denominator-cleared rooted-tree conditions
`RKResearch.HasOrder`; a zero diagonal is allowed. Thus the liminf of
n / p^(3/2) is at least √2/3, uniformly over admissible coefficient
rings, and the theorem applies to ERK, DIRK and SDIRK. In fact the
stronger word-order statement needs only the caterpillar conditions,
including the tall, bushy and palm cases. No order, completeness or
characteristic-zero hypothesis on the original coefficient ring occurs
in the theorem.

The public entry points are in
[SharpLimit.lean](../../lean/RKCert/ReviewedNative/Chronological/SharpLimit.lean):

- `RKResearch.Certified.Graded.Chronological.rk_sharp_asymptotic_ring`
- `RKResearch.Certified.Graded.Chronological.paidWord_sharp_asymptotic_ring`
- `RKResearch.Certified.Graded.Chronological.paidWord_sharp_asymptotic_field`

The remaining finite-accuracy theorem in
[SharpFinite.lean](../../lean/RKCert/ReviewedNative/Chronological/SharpFinite.lean)
is stronger than just the limiting statement in that it exposes the
order threshold through elementary inequalities. For h ≥ 120, once
these inequalities hold,

    n ≥ (1 - 120/h) Σ(p),

where Σ(p) = Σ_{j=0}^{p-1} floor(sqrt(min(j+1,p-j))). The threshold in
SharpLimit is intentionally conservative: it proves the leading
coefficient first rather than reproducing the preprint's optimized
remainder rate.

The formal proof uses actual coordinate pivots of the two paid word
flags, weak lower-triangular path/escape bounds, disjoint grade groups,
and common finite integer meshes for the three weighted sums. The
last step is Cauchy's inequality applied to the same run sums. All
averaging takes place over the rationals rather than the coefficient
field. Passage to a maximal residue field preserves order and
triangularity. This is why no ordered-field assumption is needed.

The combined audit
[AuditMoeniusTriangularCore.lean](../../lean/AuditMoeniusTriangularCore.lean)
checks 607 imported declarations. All three tested Lean versions report
only the standard axioms `propext`, `Classical.choice`, and
`Quot.sound` (or subsets thereof), without `sorryAx`.

No finite order minimum or upper bound is changed by this result. In
particular, a matching sharp real upper bound is the written result of
the cited preprint, not a claim of Lean certification here.
