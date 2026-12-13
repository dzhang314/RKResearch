module

public import RKCert.ReviewedNative.Chronological.ERKLayerStageConditional
public import RKCert.ReviewedNative.Chronological.LargeBandRank

import RKPaidGradeFiveSurplus
import RKPaidReflectedTwoJump
import RKCert.ReviewedNative.ERKUniform
import Lean.Elab.Tactic.Omega

@[expose] public section

/-! # The ordinary explicit stage bound with additional large-window layers. -/
namespace RKResearch.Certified.Graded.ForwardPaid

open RKResearch Chronological

private theorem nativeLargeBandRankBound {K : Type*} [Field K] : LargeBandRankBound K := by
  intro k g hk P
  exact compressedBand_large_rank ((show 0 < (3 : ℕ) by decide).trans_le hk) P

/-- For p ≥ 14, a strictly explicit order-p tableau over a field needs at
least 2p−5 stages plus the paid large-window layers. -/
theorem order_two_mul_sub_five_add_layer_extra_le_stages_field
    {K : Type*} [Field K] {s p : ℕ}
    {A : Matrix (Fin s) (Fin s) K} {b : Fin s → K}
    (strict : ∀ i j, i ≤ j → A i j = 0) (ho : HasOrder p A b) (hp : 14 ≤ p) :
    2*p-5+totalLayerExtra p ≤ s :=
  order_two_mul_sub_five_add_layers_le_stages_of_paid nativeLargeBandRankBound strict ho hp
    (fun st ord => original_grade_five_surplus_paid st ord (by omega))
    (fun st ord live first => Reverse.BackwardPaid.reflected_pure_six st ord (by omega) live first)

/-- The same stage bound over every nonzero commutative unital ring. -/
theorem order_two_mul_sub_five_add_layer_extra_le_stages_ring
    {R : Type*} [CommRing R] [Nontrivial R] {s p : ℕ}
    {A : Matrix (Fin s) (Fin s) R} {b : Fin s → R}
    (strict : ∀ i j, i ≤ j → A i j = 0) (ho : HasOrder p A b) (hp : 14 ≤ p) :
    2*p-5+totalLayerExtra p ≤ s :=
  ho.strict_lower_triangular_of_all_fields strict
    (fun _ _ _ _ st ord => order_two_mul_sub_five_add_layer_extra_le_stages_field st ord hp)

end RKResearch.Certified.Graded.ForwardPaid
