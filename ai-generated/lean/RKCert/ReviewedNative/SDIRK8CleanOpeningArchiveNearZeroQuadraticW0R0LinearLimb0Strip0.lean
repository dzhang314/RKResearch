module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R0LinearSlotZeroZero
import Mathlib.Tactic.FinCases

@[expose] public section

/-! Exact W0 r0 linear comparisons, radical limb 0, original
target time indices 0 through 7. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace

theorem quadratic_w0_r0_linear_limb0_strip0 (i : Fin 8) :
    QuadraticW0R0TailSlotFit quadraticW0R0DotCheckedTape 0
      ⟨i.val,by have hi:=i.isLt; omega⟩ := by
  fin_cases i
  · exact quadratic_w0_r0_linear_slot_zero_zero
  all_goals
    unfold QuadraticW0R0TailSlotFit
    decide

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
