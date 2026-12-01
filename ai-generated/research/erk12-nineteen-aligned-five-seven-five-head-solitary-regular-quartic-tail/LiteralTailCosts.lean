module
public import Init

@[expose] public section

namespace ERK12.FiveHeadRegularQuarticTail

theorem mixedGrade : 3 + 3 + 5 = 11 := by
  decide

/-- The cleared cancellation in the original auxiliary row advance. -/
theorem clearedRowCancellation
    (scaledSeed weightedSquared weightedCubed h advance correction eta : Int)
    (hA : advance = weightedSquared + h)
    (hJ : scaledSeed = weightedCubed + eta*h + correction) :
    scaledSeed - eta*advance - correction = weightedCubed - eta*weightedSquared := by
  rw [hJ, hA, Int.mul_add]
  omega

theorem afterPenultimate (i : Nat) (extra : Bool)
    (h : i + (if extra then 3 else 2) = 19) :
    (extra = true ∧ i = 16) ∨ (extra = false ∧ i = 17) := by
  cases extra <;> simp at h ⊢ <;> omega

end ERK12.FiveHeadRegularQuarticTail
