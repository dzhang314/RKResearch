module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R0CrossBZeroChecked
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R0CrossBTwoChecked
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R0CrossBThreeChecked

@[expose] public section

/-! The exact B remainder, using all four independently
checked limbs and neither a dot nor a target. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace

def quadraticW0R0CrossBCheckedTape : QuadraticTimeTapes :=
  quadraticW0R0CrossBTape quadraticW0R0CrossBZeroRemainder
    quadraticW0R0CrossBTwoRemainder quadraticW0R0CrossBThreeRemainder

theorem quadratic_w0_r0_cross_b_read {R : Type*} [CommRing R] (t z : R)
    (hz : z^4=10*z^2-1) (nil : t^33=0) :
    quadraticTapeRead t z quadraticW0R0CrossBCheckedTape=
      (quadraticW0R0Column1 t z).c*(quadraticW0R0Column2 t z).a-
        (quadraticW0R0Column1 t z).a*(quadraticW0R0Column2 t z).c :=
  quadratic_w0_r0_cross_b_read_of_rest t z hz nil
    quadraticW0R0CrossBZeroBase quadraticW0R0CrossBTwoBase quadraticW0R0CrossBThreeBase
    quadraticW0R0CrossBZeroRemainder quadraticW0R0CrossBTwoRemainder quadraticW0R0CrossBThreeRemainder
    quadraticW0R0CrossBZeroCarry quadraticW0R0CrossBTwoCarry quadraticW0R0CrossBThreeCarry
    quadratic_w0_r0_cross_b_zero_checked quadratic_w0_r0_cross_b_two_checked quadratic_w0_r0_cross_b_three_checked

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
