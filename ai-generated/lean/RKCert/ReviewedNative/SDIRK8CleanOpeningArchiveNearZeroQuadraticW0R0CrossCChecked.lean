module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R0CrossCZeroChecked
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R0CrossCOneChecked
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R0CrossCTwoChecked
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R0CrossCThreeChecked
import Mathlib.Tactic.FinCases

@[expose] public section

/-! Exact cyclic C remainder from the four checked limbs. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace

def quadraticW0R0CrossCCheckedTape : QuadraticTimeTapes :=
    ![quadraticW0R0CrossCZeroRemainder,
      quadraticW0R0CrossCOneRemainder,
      quadraticW0R0CrossCTwoRemainder,
      quadraticW0R0CrossCThreeRemainder]

theorem quadratic_w0_r0_cross_c_read {R : Type*} [CommRing R] (t z : R)
    (hz : z^4=10*z^2-1) (nil : t^33=0) :
    quadraticTapeRead t z quadraticW0R0CrossCCheckedTape=
      (quadraticW0R0Column1 t z).a*(quadraticW0R0Column2 t z).b-
        (quadraticW0R0Column1 t z).b*(quadraticW0R0Column2 t z).a := by
  refine quadratic_w0_r0_cross_c_read_of_checks t z hz nil
    ![quadraticW0R0CrossCZeroBase,
      quadraticW0R0CrossCOneBase,
      quadraticW0R0CrossCTwoBase,
      quadraticW0R0CrossCThreeBase] quadraticW0R0CrossCCheckedTape
    ![quadraticW0R0CrossCZeroCarry,
      quadraticW0R0CrossCOneCarry,
      quadraticW0R0CrossCTwoCarry,
      quadraticW0R0CrossCThreeCarry] ?_
  intro j
  fin_cases j
  · exact quadratic_w0_r0_cross_c_zero_checked
  · exact quadratic_w0_r0_cross_c_one_checked
  · exact quadratic_w0_r0_cross_c_two_checked
  · exact quadratic_w0_r0_cross_c_three_checked

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
