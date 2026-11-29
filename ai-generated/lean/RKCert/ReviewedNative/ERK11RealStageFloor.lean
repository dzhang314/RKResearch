module
public import RKCert.ReviewedNative.ERK11UnrestrictedStageFloor
public import Mathlib.Basic.Real.Basic

@[expose] public section

namespace RKResearch.Certified.Graded.ERK11BudgetFive
open RKResearch

/-- Explicit real specialization for the exact 17-stage minimum. -/
theorem real_order_eleven_at_least_seventeen {s : ℕ} {T : Matrix (Fin s) (Fin s) ℝ} {w : Fin s→ℝ}
    (ha : ∀ i j,i≤j→T i j=0) (ho : HasOrder 11 T w) : 17≤s :=
  order_eleven_at_least_seventeen ha ho

end RKResearch.Certified.Graded.ERK11BudgetFive
