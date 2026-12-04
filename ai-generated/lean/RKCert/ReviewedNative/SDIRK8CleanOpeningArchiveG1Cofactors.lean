module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveRawQ1Fit
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveRawQ2Fit
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveRawQ3Fit
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum.Prime

@[expose] public section

/-! Assemble the four finite raw fits before canceling the
one original denominator. No incidence equality is used. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.G1RawFit
open IntegerPolyRootReplay IntegerPolyRootReplay.Kronecker Polynomial
open ArchiveQ0 ArchiveQ0.ExteriorPencil.ConstantColumns

local instance : Fact (Nat.Prime 1031) := ⟨by norm_num⟩

def archiveG1QCoeffs : Fin 4→ZP := ![q0Coeffs,q1Coeffs,q2Coeffs,q3Coeffs]

noncomputable def archiveG1Q (i : Fin 4) : (ZMod 1031)[X] :=
  IntegerPolyRootReplay.eval (archiveG1QCoeffs i) X

theorem archive_g1_q_degree (i : Fin 4) : (archiveG1Q i).natDegree≤12 := by
  change (IntegerPolyRootReplay.eval (archiveG1QCoeffs i) (X:(ZMod 1031)[X])).natDegree≤12
  exact (horner_degree (archiveG1QCoeffs i)).trans (by fin_cases i <;> decide)

theorem archive_g1_raw_Q_fit (i : Fin 4) :
    archivedRawClockCofactors (1:(ZMod 1031)[X]) 559 X i=
      archiveSectionGuard (C (1:ZMod 1031)) (C (559:ZMod 1031)) X * archiveG1Q i := by
  fin_cases i
  · exact archive_raw_Q0_g1_fit
  · exact archive_raw_Q1_g1_fit
  · exact archive_raw_Q2_g1_fit
  · exact archive_raw_Q3_g1_fit

theorem archive_g1_guard_live :
    archiveSectionGuard (C (1:ZMod 1031)) (C (559:ZMod 1031)) X≠0 := by
  have h1 : (X:(ZMod 1031)[X])-1≠0 := by
    simpa only [C_1] using X_sub_C_ne_zero (1:ZMod 1031)
  have h2 : (X:(ZMod 1031)[X])-2≠0 := by
    simpa only [C_ofNat] using X_sub_C_ne_zero (2:ZMod 1031)
  have hU : rearGuard (C (559:ZMod 1031))≠0 := by
    have eq : rearGuard (C (559:ZMod 1031))=C (rearGuard (559:ZMod 1031)) := by
      simp [rearGuard,map_ofNat]
    rw [eq]
    exact C_ne_zero.mpr (by decide)
  rw [archiveSectionGuard,C_1,one_pow,one_mul]
  exact mul_ne_zero hU (mul_ne_zero
    (mul_ne_zero (pow_ne_zero _ X_ne_zero) (pow_ne_zero _ h1)) h2)

theorem archive_g1_primitive_q (i : Fin 4) :
    archiveSectionCofactors (C (1:ZMod 1031)) (C (559:ZMod 1031)) X i=archiveG1Q i := by
  have fit : archivedRawClockCofactors (C (1:ZMod 1031)) (C (559:ZMod 1031)) X i=
      archiveSectionGuard (C (1:ZMod 1031)) (C (559:ZMod 1031)) X * archiveG1Q i := by
    simpa only [C_1,C_ofNat] using archive_g1_raw_Q_fit i
  exact mul_left_cancel₀ archive_g1_guard_live
    ((archive_section_factor (C (1:ZMod 1031)) (C (559:ZMod 1031)) X i).symm.trans fit)

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.G1RawFit
