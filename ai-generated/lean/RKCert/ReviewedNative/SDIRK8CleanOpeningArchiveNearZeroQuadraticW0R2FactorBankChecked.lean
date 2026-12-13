module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R2FactorBankData
import Mathlib.Tactic.FinCases

@[expose] public section

/-! The shared W=0 r2 linear input bank. Eight independent
plain fixed-row comparisons, not packed products. There is
no residual, H dot Q, or new time convolution in this file. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace

private theorem r2_bank_affine_zero : quadraticW0R2AffineLiteral 0=quadraticW0R2AffineTape 0 := by
  decide

private theorem r2_bank_affine_one : quadraticW0R2AffineLiteral 1=quadraticW0R2AffineTape 1 := by
  decide

private theorem r2_bank_affine_two : quadraticW0R2AffineLiteral 2=quadraticW0R2AffineTape 2 := by
  decide

private theorem r2_bank_affine_three : quadraticW0R2AffineLiteral 3=quadraticW0R2AffineTape 3 := by
  decide

private theorem r2_bank_guard_zero : quadraticW0R2Guard29Literal 0=quadraticW0R2GuardTape 29 0 := by
  decide

private theorem r2_bank_guard_one : quadraticW0R2Guard29Literal 1=quadraticW0R2GuardTape 29 1 := by
  decide

private theorem r2_bank_guard_two : quadraticW0R2Guard29Literal 2=quadraticW0R2GuardTape 29 2 := by
  decide

private theorem r2_bank_guard_three : quadraticW0R2Guard29Literal 3=quadraticW0R2GuardTape 29 3 := by
  decide

theorem quadratic_w0_r2_affine_literal_eq :
    quadraticW0R2AffineLiteral=quadraticW0R2AffineTape := by
  funext j
  fin_cases j
  · exact r2_bank_affine_zero
  · exact r2_bank_affine_one
  · exact r2_bank_affine_two
  · exact r2_bank_affine_three

theorem quadratic_w0_r2_guard29_literal_eq :
    quadraticW0R2Guard29Literal=quadraticW0R2GuardTape 29 := by
  funext j
  fin_cases j
  · exact r2_bank_guard_zero
  · exact r2_bank_guard_one
  · exact r2_bank_guard_two
  · exact r2_bank_guard_three

theorem quadratic_w0_r2_factor_bank_literal_lengths (j : Fin 4) :
    (quadraticW0R2AffineLiteral j).length=19 ∧ (quadraticW0R2Guard29Literal j).length=29 := by
  fin_cases j <;> exact ⟨rfl,rfl⟩

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
