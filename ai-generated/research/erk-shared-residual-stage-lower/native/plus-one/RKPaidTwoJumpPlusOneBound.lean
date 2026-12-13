module

public import RKPaidTwoJumpStageBound
public import RKCert.ReviewedNative.Chronological.ERKTwoJumpPlusOne
public import RKPaidReflectedTwoJump

import RKCert.ReviewedNative.ERKUniform
import Lean.Elab.Tactic.Omega

@[expose] public section

/-! # The additional ordinary explicit stage over fields and rings

The generic count retains the original stage budget when it restricts
through the last nonzero weight. The two callbacks provide paid
grade five and the backward six-rank result, respectively.
-/

namespace RKResearch.Certified.Graded.ForwardPaid

open RKResearch

/-- Ordinary explicit order p ≥ 14 requires at least 2p−5 stages
over any field. -/
theorem order_two_mul_sub_five_le_stages_field {K : Type*} [Field K] {s p : ℕ}
    {A : Matrix (Fin s) (Fin s) K} {b : Fin s → K}
    (strict : ∀ i j, i ≤ j → A i j = 0) (ho : HasOrder p A b) (hp : 14 ≤ p) :
    2*p-5 ≤ s := by
  apply order_two_mul_sub_five_le_stages_of_paid strict ho hp
  · intro n B w st ord
    exact original_grade_five_surplus_paid st ord (by omega)
  · intro n B w st ord live first
    exact Reverse.BackwardPaid.reflected_pure_six st ord (by omega) live first

/-- Ordinary explicit order p ≥ 14 requires at least 2p−5 stages
over every nonzero commutative unital ring. -/
theorem order_two_mul_sub_five_le_stages_ring {R : Type*} [CommRing R] [Nontrivial R]
    {s p : ℕ} {A : Matrix (Fin s) (Fin s) R} {b : Fin s → R}
    (strict : ∀ i j, i ≤ j → A i j = 0) (ho : HasOrder p A b) (hp : 14 ≤ p) :
    2*p-5 ≤ s :=
  ho.strict_lower_triangular_of_all_fields strict
    (fun _ _ _ _ st ord => order_two_mul_sub_five_le_stages_field st ord hp)

end RKResearch.Certified.Graded.ForwardPaid
