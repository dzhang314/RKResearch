module
public import ERK12RawProtectedCyclicCut
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.ProtectedPools

open RKResearch ERK11PaidPrefix ERK11BudgetFive
open scoped Matrix
noncomputable section
variable {K : Type*} [Field K] [CharZero K]

/-- Exact two reciprocal coefficients for the localized scalar
factorial trace. No assumptions on order or on the other physical
clocks are encoded in this computation. -/
theorem localized_five_reciprocal_exact {s : ℕ}
    {A : Matrix (Fin s) (Fin s) K} {b v : Fin s→K} {w y : K}
    (wn : w≠0) (yn : y≠0)
    (two : tap A b 2 v=w*y^2/(2:K)) (three : tap A b 3 v=w*y^3/(6:K))
    (four : tap A b 4 v=w*y^4/(24:K)) (five : tap A b 5 v=w*y^5/(120:K)) :
    reciprocalTwo A b v 5=5/y^2 ∧ reciprocalThree A b v 5=15/y^3 := by
  have a : topRatio A b v 5=5/y := by
    change tap A b 4 v/tap A b 5 v=5/y
    rw [four,five]
    field_simp [wn,yn] <;> ring
  have r : reciprocalTwo A b v 5=5/y^2 := by
    change (topRatio A b v 5*tap A b 4 v-tap A b 3 v)/tap A b 5 v=5/y^2
    rw [a,four,three,five]
    field_simp [wn,yn] <;> ring
  refine ⟨r,?_⟩
  change (topRatio A b v 5*tap A b 3 v-tap A b 2 v-
    reciprocalTwo A b v 5*tap A b 4 v)/tap A b 5 v=15/y^3
  rw [a,r,two,three,four,five]
  field_simp [wn,yn] <;> ring

#print axioms localized_five_reciprocal_exact

end
end RKResearch.Certified.Graded.ERK12.ProtectedPools
end
