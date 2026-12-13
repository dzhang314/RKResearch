module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3RightDefectPremixOperandCoverage
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3RightDefectPremixOneTerminal
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3RightDefectPremixFinalZeroChecked
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3RightDefectPremixFinalTwoChecked
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3RightDefectPremixFinalThreeChecked
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section

/-! Join four already checked terminal reads. The explicit time
factor is kept in the common width-16 quotient. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace

open IntegerPolyRootReplay (shift)

private theorem quadratic_W0_I3_right_defect_premix_final_checks (j : Fin 4) :
    quadraticI3DefectTerminalCheck 16 quadraticW0I3RightDefectPremixOperandTapes j
      (shift (quadraticW0I3RightDefectPremixFinalTape j) 1)=true := by
  fin_cases j
  · exact quadratic_W0_I3_right_defect_premix_final_zero_checked
  · change quadraticI3DefectTerminalCheck 16 quadraticW0I3RightDefectPremixOperandTapes 1
      (shift quadraticW0I3RightDefectOneRemainder 1)=true
    exact quadratic_W0_I3_right_defect_premix_XF_one_terminal_checked
  · exact quadratic_W0_I3_right_defect_premix_final_two_checked
  · exact quadratic_W0_I3_right_defect_premix_final_three_checked

theorem quadratic_W0_I3_right_defect_premix_XF_full_limb {R : Type*} [CommRing R]
    (t : R) (nil : t^16=0) (j : Fin 4) :
    IntegerPolyRootReplay.Packing.read t (quadraticW0I3RightDefectXFExpr j)=
      IntegerPolyRootReplay.eval (shift (quadraticW0I3RightDefectPremixFinalTape j) 1) t := by
  have e := quadratic_I3_defect_staged_cross_read t 16 quadraticI3DefectPremixOperands
    quadraticW0I3RightDefectPremixOperandTapes nil quadratic_W0_I3_right_defect_premix_operand_checks
    j (shift (quadraticW0I3RightDefectPremixFinalTape j) 1)
    (quadratic_W0_I3_right_defect_premix_final_checks j)
  rw [quadratic_I3_defect_premix_operand_cross] at e
  exact e

private theorem i3D_all_shift_read {R : Type*} [CommRing R] (t z : R)
    (p : QuadraticI3DefectExpr) (r : QuadraticTimeTapes)
    (h : ∀ j,IntegerPolyRootReplay.Packing.read t (p j)=t*IntegerPolyRootReplay.eval (r j) t) :
    i3DRead t z p=t*quadraticTapeRead t z r := by
  simp only [i3DRead,quadraticC2ZRead,h,quadraticTapeRead]
  ring

theorem quadratic_W0_I3_right_defect_premix_XF_full_read {R : Type*} [CommRing R]
    (t z : R) (nil : t^16=0) :
    i3DRead t z quadraticW0I3RightDefectXFExpr=
      t*quadraticTapeRead t z quadraticW0I3RightDefectPremixFinalTape := by
  apply i3D_all_shift_read
  intro j
  have h := quadratic_W0_I3_right_defect_premix_XF_full_limb t nil j
  rw [IntegerPolyRootReplay.eval_shift,pow_one] at h
  exact h

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
