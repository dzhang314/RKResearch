module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R2LinearSlots
import Mathlib.Tactic.FinCases

@[expose] public section

/-! Exact W=0 r2 outside-scale comparisons, radical limb 2,
original target orders 9 through 16. Nothing is packed. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace

theorem quadratic_w0_r2_linear_limb2_strip1 (i : Fin 8) :
    QuadraticW0R2LinearSlotFit quadraticW0R2BareCheckedTape 2
      ⟨8+i.val,by have hi:=i.isLt; omega⟩ := by
  fin_cases i
  all_goals
    unfold QuadraticW0R2LinearSlotFit
    decide

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
