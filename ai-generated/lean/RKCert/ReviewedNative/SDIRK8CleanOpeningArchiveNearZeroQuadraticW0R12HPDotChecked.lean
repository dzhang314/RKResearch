module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R12HPDotZeroChecked
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R12HPDotOneChecked
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R12HPDotTwoChecked
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R12HPDotThreeChecked
import Mathlib.Tactic.FinCases

@[expose] public section

/-! Assemble the four already checked radical limbs of H dot P.
All four rows retain 32 time slots, including zero padding.
No new decision, physical specialization or residual fit. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace

def quadraticW0R12HPDotCheckedTape : QuadraticTimeTapes :=
  ![quadraticW0R12HPDotZeroRemainder,quadraticW0R12HPDotOneRemainder,
    quadraticW0R12HPDotTwoRemainder,quadraticW0R12HPDotThreeRemainder]

theorem quadratic_w0_r12_hp_dot_checked_length (j : Fin 4) :
    (quadraticW0R12HPDotCheckedTape j).length=32 := by
  fin_cases j
  · exact quadratic_w0_r12_hp_dot_zero_literal_lengths.1
  · exact quadratic_w0_r12_hp_dot_one_literal_lengths.1
  · exact quadratic_w0_r12_hp_dot_two_literal_lengths.1
  · exact quadratic_w0_r12_hp_dot_three_literal_lengths.1

theorem quadratic_w0_r12_hp_dot_checked_read {R : Type*} [CommRing R] (t z : R)
    (hz : z^4=10*z^2-1) (nil : t^32=0) :
    quadraticTapeRead t z quadraticW0R12HPDotCheckedTape=
      quadraticTimeTapeDot t z quadraticW0R12HPLeft quadraticW0R12HPRight := by
  refine quadratic_dot_width_read_of_checks t z 32 hz nil
    quadraticW0R12HPLeft quadraticW0R12HPRight
    ![quadraticW0R12HPDotZeroBase,quadraticW0R12HPDotOneBase,
      quadraticW0R12HPDotTwoBase,quadraticW0R12HPDotThreeBase]
    quadraticW0R12HPDotCheckedTape
    ![quadraticW0R12HPDotZeroCarry,quadraticW0R12HPDotOneCarry,
      quadraticW0R12HPDotTwoCarry,quadraticW0R12HPDotThreeCarry] ?_
  intro j
  fin_cases j
  · exact quadratic_w0_r12_hp_dot_zero_checked
  · exact quadratic_w0_r12_hp_dot_one_checked
  · exact quadratic_w0_r12_hp_dot_two_checked
  · exact quadratic_w0_r12_hp_dot_three_checked

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
