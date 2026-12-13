module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R12HQDotZeroChecked
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R12HQDotOneChecked
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R12HQDotTwoChecked
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R12HQDotThreeChecked
import Mathlib.Tactic.FinCases

@[expose] public section

/-! Assemble the four already checked limbs of the stripped
H dot Q. Keep the 31-slot quotient and all padded entries. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace

def quadraticW0R12HQDotCheckedTape : QuadraticTimeTapes :=
  ![quadraticW0R12HQDotZeroRemainder,quadraticW0R12HQDotOneRemainder,
    quadraticW0R12HQDotTwoRemainder,quadraticW0R12HQDotThreeRemainder]

theorem quadratic_w0_r12_hq_dot_checked_length (j : Fin 4) :
    (quadraticW0R12HQDotCheckedTape j).length=31 := by
  fin_cases j
  · exact quadratic_w0_r12_hq_dot_zero_literal_lengths.1
  · exact quadratic_w0_r12_hq_dot_one_literal_lengths.1
  · exact quadratic_w0_r12_hq_dot_two_literal_lengths.1
  · exact quadratic_w0_r12_hq_dot_three_literal_lengths.1

theorem quadratic_w0_r12_hq_dot_checked_read {R : Type*} [CommRing R] (t z : R)
    (hz : z^4=10*z^2-1) (nil : t^31=0) :
    quadraticTapeRead t z quadraticW0R12HQDotCheckedTape=
      quadraticTimeTapeDot t z quadraticW0R12HQLeft quadraticW0R12HQRight := by
  refine quadratic_w0_r12_hq_dot_read_of_checks t z hz nil
    ![quadraticW0R12HQDotZeroBase,quadraticW0R12HQDotOneBase,
      quadraticW0R12HQDotTwoBase,quadraticW0R12HQDotThreeBase]
    quadraticW0R12HQDotCheckedTape
    ![quadraticW0R12HQDotZeroCarry,quadraticW0R12HQDotOneCarry,
      quadraticW0R12HQDotTwoCarry,quadraticW0R12HQDotThreeCarry] ?_
  intro j
  fin_cases j
  · exact quadratic_w0_r12_hq_dot_zero_checked
  · exact quadratic_w0_r12_hq_dot_one_checked
  · exact quadratic_w0_r12_hq_dot_two_checked
  · exact quadratic_w0_r12_hq_dot_three_checked

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
