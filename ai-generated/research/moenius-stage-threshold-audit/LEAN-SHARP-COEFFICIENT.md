# Lean certificate for the sharp asymptotic lower coefficient

**Status (28 December 2026):** the leading coefficient of the uniform
lower bound is now kernel-checked in Lean 4.34.1, 4.36.0 and 4.37.1.
This is a formalization and extension of the lower argument in
[Marlon Moenius's stage-threshold preprint](https://doi.org/10.5281/zenodo.25683014),
especially its Section 11. The explicit polynomial threshold below also
certifies the slightly stronger lower remainder exponent 3/44, with a conservative constant.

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

The finite-accuracy theorem in
[SharpFinite.lean](../../lean/RKCert/ReviewedNative/Chronological/SharpFinite.lean)
is stronger than just the limiting statement in that it exposes the
order threshold through elementary inequalities. For h ≥ 120, once
these inequalities hold,

    n ≥ (1 - 120/h) Σ(p),

where Σ(p) = Σ_{j=0}^{p-1} floor(sqrt(min(j+1,p-j))). The original threshold in SharpLimit is intentionally conservative.
The improved accounting in
[SmallArea.lean](../../lean/RKCert/ReviewedNative/Chronological/SmallArea.lean)
counts the grades themselves and thereby bounds the small-group loss by
8hB³, eliminating the extra group-width factor.

The quantitative theorem in
[SharpRate.lean](../../lean/RKCert/ReviewedNative/Chronological/SharpRate.lean)
is an explicit two-parameter bound over every nonzero commutative
unital ring: for integers h ≥ 260 and p ≥ 2⁵⁰ h¹⁵,

    2(1 - 130/h)² p³ ≤ 9 n².

The entry point is
`RKResearch.Certified.Graded.Chronological.rk_sharp_rate_ring`.
The sharper theorem `rk_sharp_rate_ring_cubed` has the same conclusion
under the weaker threshold

    p³ ≥ 2⁹⁶ h⁴⁴.

Taking h = floor((p³/2⁹⁶)^(1/44)) for sufficiently large p gives
n ≥ (√2/3) p^(3/2) - O(p^(3/2-3/44)), uniformly in the coefficient ring.
Here 3/44 = 0.06818... exceeds the 1/15 = 0.06666... exponent of the
cited preprint's lower remainder. It does not improve the leading constant.
The threshold is intentionally very large, and is not intended as a
practical finite-order bound. The certificate is the explicit rational
inequality, which implies the stated asymptotic rate without needing
an analytic asymptotic library.

The formal proof uses actual coordinate pivots of the two paid word
flags, weak lower-triangular path/escape bounds, disjoint grade groups,
and common finite integer meshes for the three weighted sums. The
last step is Cauchy's inequality applied to the same run sums. All
averaging takes place over the rationals rather than the coefficient
field. Passage to a maximal residue field preserves order and
triangularity. This is why no ordered-field assumption is needed.

The combined audit
[AuditMoeniusTriangularCore.lean](../../lean/AuditMoeniusTriangularCore.lean)
checks 621 imported declarations. All three tested Lean versions report
only the standard axioms `propext`, `Classical.choice`, and
`Quot.sound` (or subsets thereof), without `sorryAx`.

No finite order minimum or upper bound is changed by this result. In
particular, a matching sharp real upper bound is the written result of
the cited preprint, not a claim of Lean certification here.
