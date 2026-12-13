module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R2LinearSlots
import Mathlib.Tactic.FinCases

@[expose] public section

/-! Exact W=0 r2 outside-scale comparisons, radical limb 1,
original target orders 25 through 29. Nothing is packed. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace

theorem quadratic_w0_r2_linear_limb1_strip3 (i : Fin 5) :
    QuadraticW0R2LinearSlotFit quadraticW0R2BareCheckedTape 1
      ⟨24+i.val,by have hi:=i.isLt; omega⟩ := by
  fin_cases i
  all_goals
    unfold QuadraticW0R2LinearSlotFit
    decide

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
