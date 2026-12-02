# A final-pair profile converts a nonunit even tail into an odd-order shorter prefix

**Generic reduction.** Consider a strict explicit ordinary order-p tableau over a characteristic-zero field, p≥3. Let v in the true numerical space E_{p−3} be supported on the last two physical stages, with nonzero value on the literal last stage. Suppose the last output coefficient is nonzero and the last abscissa is not one. Then clearing the two final output coefficients by a single actual first-residual adjustment yields an ordinary order-(p−1) strict prefix on two fewer stages. The ordinary order after the edit is p−1, not p.

To prove it, let a,t be the penultimate and last physical indices, C=diag(c), Y=I−C, and write

    ℓᵀ ≔ bᵀA−bᵀY.                                           (1)

The last coefficient ℓ_t=−b_t Y_t is nonzero by strictness and the assumptions. Both v and Cv belong to the paid E_{p−2} room that ℓ annihilates. Therefore

    ℓ_a v_a+ℓ_t v_t=0,      ℓ_a c_a v_a+ℓ_t c_t v_t=0.       (2)

In particular v_a≠0 and c_a=c_t; these facts need not be assumed. Strictness gives A²v=0 for a vector supported in the last two stages. At the true grade p−3 the second reflected tap is paid, so bᵀY²v=2! bᵀA²v=0. Because the two clocks coincide and are not one, bᵀv=0. Thus the restrictions of b and ℓ to a,t are proportional. Choosing

    wᵀ ≔ bᵀ−(b_t/ℓ_t)ℓᵀ                                   (3)

makes both original last weights zero. Equation (3) does not change ordinary order p−1 since ℓ kills E_{p−2}. The native prefix lemma then drops both unused final rows with no perturbation of any retained incoming entry.

## Actual exclusions and what is checked where

For ordinary ERK12 width 18, the literal last b is naturally nonzero: if not, the unused final stage drops to width 17 at order twelve, contrary to the published characteristic-zero floor of 18. A genuine E9 final-pair vector with nonzero literal terminal read at a nonunit terminal would therefore crop to an ordinary order-eleven width-16 method. The published native no_order_eleven_fin16 excludes this over any characteristic-zero field, not only the reals.

For ordinary ERK14 width 21, the same argument forbids any true E11 final-pair vector with nonzero terminal read at a nonunit terminal. The genuine order-fourteen field floor of 21 makes its last b active, and the available native twenty_le_of_order_thirteen now excludes an ordinary order-thirteen prefix of width 19 over a characteristic-zero field. This is a scoped structural exclusion, not a new universal order-fourteen floor. In contrast at ordinary ERK12 width 19 the crop is only to width 17 at order eleven, so the prior lower bound alone does not contradict it.

The generic exact Lean crop and the width-eighteen specialization itself do not need the compiled ERK11 floor dependency. An optional downstream theorem supplies the known floor as an explicit callback. The published ERK11 source and its separate Palomar copy establish exactly that callback; assembling these objects is a separate native replay rather than a restoration of the earlier proof tree. No claim is made about a runtime environment lacking the already checked floor objects.

## Consequences in the measured original width-eighteen branch

Suppose the actual L2=Ann(E9) saturation holds, as in the nonaligned minimum rank branch. If both ℓ_a and ℓ_t are nonzero, L2 must have two independent restrictions to the last pair. Otherwise the literal ℓ-balanced vector ℓ_t e_a−ℓ_a e_t would be annihilated by the whole L2 and lie in E9, with forbidden nonzero t-read. Thus:

* In the cyclic case L2=span(ℓᵀ,ℓᵀC), so the two final numerical abscissae are distinct whenever both residual entries are active. In the previous cyclic no-alignment reduction both final entries are active. The distinctness conclusion is therefore an actually earned first-two physical gate, not a general ordering of the remaining clocks.
* In the single-clock first-residual case L2=span(ℓᵀ,ρᵀ) with actual ρᵀ=ℓᵀA. At t, ρ_t=0 by strictness, so the restriction rank two requires ρ_a=ℓ_t A_{t,a}≠0. This rules out a silent penultimate tap if both residual entries are active.
* If those one-clock rows span an invariant L2 with distinct first and derived clocks, both cannot be active at the penultimate: if ℓ_a≠0 then the clock of a equals that of t, so ρ_a=0 from its different support, contrary to the preceding item. More directly, any complete adjacent terminal feature pair whose literal joint indicator belongs to E9 is forbidden at nonunit terminal, even without a pure-rank hypothesis.

These consequences do not assert equality of the terminal profiles beyond their actual paid grade. They are independent of the written two-pair census proving when the local feature indicators exist.
