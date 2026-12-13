module

public import RKCert.ReviewedNative.Chronological.ERKTwoJumpConditional

import RKCert.ReviewedNative.ERKGradeFiveSurplus
import Lean.Elab.Tactic.Omega

@[expose] public section

/-! # The ordinary asymmetric linear bound, characteristic zero

The shared field argument is in ERKTwoJumpConditional. This wrapper
only supplies the characteristic-zero grade-five base.
-/
namespace RKResearch.Certified.Graded

open RKResearch Module

variable {K : Type*} [Field K] {s p : ℕ}

/-- In a characteristic-zero field every ordinary explicit tableau of
order p≥12 has at least 2p−6 stages. -/
theorem order_two_mul_sub_six_le_stages [CharZero K]
    {A : Matrix (Fin s) (Fin s) K} {b : Fin s → K}
    (strict : ∀ i j, i ≤ j → A i j = 0) (ho : HasOrder p A b) (hp : 12 ≤ p) :
    2*p-6 ≤ s :=
  order_two_mul_sub_six_le_stages_of_base strict ho hp
    (grade_five_surplus_of_reviewed_order strict ho (by omega))

end RKResearch.Certified.Graded
