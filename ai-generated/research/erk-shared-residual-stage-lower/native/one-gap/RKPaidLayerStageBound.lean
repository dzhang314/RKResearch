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

private theorem nativeGapLargeBandRankBound {K : Type*} [Field K] :
    LargeBandRankBoundFor K gapLayerDegree := by
  intro k g hk P
  exact compressedBand_gap_large_rank ((show 0 < (3 : ℕ) by decide).trans_le hk) P

/-- For p ≥ 14, a strictly explicit order-p tableau over a field needs at
least 2p−5 stages plus the paid one-gap layers. -/
theorem order_two_mul_sub_five_add_gap_layer_extra_le_stages_field
    {K : Type*} [Field K] {s p : ℕ}
    {A : Matrix (Fin s) (Fin s) K} {b : Fin s → K}
    (strict : ∀ i j, i ≤ j → A i j = 0) (ho : HasOrder p A b) (hp : 14 ≤ p) :
    2*p-5+gapTotalLayerExtra p ≤ s :=
  order_two_mul_sub_five_add_layers_le_stages_for_of_paid (D:=gapLayerDegree)
    (fun _ hk => (show 8 ≤ 30 by decide).trans (gapLayerDegree_ge hk))
    nativeGapLargeBandRankBound strict ho hp
    (fun st ord => original_grade_five_surplus_paid st ord (by omega))
    (fun st ord live first => Reverse.BackwardPaid.reflected_pure_six st ord (by omega) live first)

/-- The one-gap stage bound over every nonzero commutative unital ring. -/
theorem order_two_mul_sub_five_add_gap_layer_extra_le_stages_ring
    {R : Type*} [CommRing R] [Nontrivial R] {s p : ℕ}
    {A : Matrix (Fin s) (Fin s) R} {b : Fin s → R}
    (strict : ∀ i j, i ≤ j → A i j = 0) (ho : HasOrder p A b) (hp : 14 ≤ p) :
    2*p-5+gapTotalLayerExtra p ≤ s :=
  ho.strict_lower_triangular_of_all_fields strict
    (fun _ _ _ _ st ord => order_two_mul_sub_five_add_gap_layer_extra_le_stages_field st ord hp)

/-- For p ≥ 14, a strictly explicit order-p tableau over a field needs at
least 2p−5 stages plus the paid large-window layers. -/
theorem order_two_mul_sub_five_add_layer_extra_le_stages_field
    {K : Type*} [Field K] {s p : ℕ}
    {A : Matrix (Fin s) (Fin s) K} {b : Fin s → K}
    (strict : ∀ i j, i ≤ j → A i j = 0) (ho : HasOrder p A b) (hp : 14 ≤ p) :
    2*p-5+totalLayerExtra p ≤ s :=
  (Nat.add_le_add_left (totalLayerExtra_le_gapTotalLayerExtra p) (2*p-5)).trans
    (order_two_mul_sub_five_add_gap_layer_extra_le_stages_field strict ho hp)

/-- The same stage bound over every nonzero commutative unital ring. -/
theorem order_two_mul_sub_five_add_layer_extra_le_stages_ring
    {R : Type*} [CommRing R] [Nontrivial R] {s p : ℕ}
    {A : Matrix (Fin s) (Fin s) R} {b : Fin s → R}
    (strict : ∀ i j, i ≤ j → A i j = 0) (ho : HasOrder p A b) (hp : 14 ≤ p) :
    2*p-5+totalLayerExtra p ≤ s :=
  (Nat.add_le_add_left (totalLayerExtra_le_gapTotalLayerExtra p) (2*p-5)).trans
    (order_two_mul_sub_five_add_gap_layer_extra_le_stages_ring strict ho hp)

end RKResearch.Certified.Graded.ForwardPaid
