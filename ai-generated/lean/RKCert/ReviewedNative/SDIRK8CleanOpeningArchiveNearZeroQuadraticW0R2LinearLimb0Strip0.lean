module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R2LinearSlotZeroZero
import Mathlib.Tactic.FinCases

@[expose] public section

/-! Exact W=0 r2 outside-scale comparisons, radical limb 0,
original target orders 1 through 8. Nothing is packed. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace

theorem quadratic_w0_r2_linear_limb0_strip0 (i : Fin 8) :
    QuadraticW0R2LinearSlotFit quadraticW0R2BareCheckedTape 0
      ⟨i.val,by have hi:=i.isLt; omega⟩ := by
  fin_cases i
  · exact quadratic_w0_r2_linear_slot_zero_zero
  all_goals
    unfold QuadraticW0R2LinearSlotFit
    decide

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
