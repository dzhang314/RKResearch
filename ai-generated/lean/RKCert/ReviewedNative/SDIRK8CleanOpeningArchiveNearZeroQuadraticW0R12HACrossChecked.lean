module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R12HACrossAssembly
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R12HCrossTwoChecked
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R12HCrossThreeChecked

@[expose] public section

/-! The full first coordinate of the signed U × R tape,
with all four limbs separately checked. No other coordinate,
cofactor, dot, or physical residual is asserted here. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace

def quadraticW0R12HACheckedTape : QuadraticTimeTapes :=
  quadraticW0R12HATape quadraticW0R12HATwoRemainder quadraticW0R12HAThreeRemainder

theorem quadratic_w0_r12_h_a_read {R : Type*} [CommRing R] (t z : R)
    (hz : z^4=10*z^2-1) (nil : t^32=0) :
    quadraticTapeRead t z quadraticW0R12HACheckedTape=
      quadraticTapeRead t z quadraticW0C0MassTape*quadraticTapeRead t z quadraticW0C3ClockRemainder-
        quadraticTapeRead t z quadraticW0C0ClockTape*quadraticTapeRead t z quadraticW0C3MassRemainder :=
  quadratic_w0_r12_h_a_read_of_rest t z hz nil
    quadraticW0R12HATwoBase quadraticW0R12HAThreeBase
    quadraticW0R12HATwoRemainder quadraticW0R12HAThreeRemainder
    quadraticW0R12HATwoCarry quadraticW0R12HAThreeCarry
    quadratic_w0_r12_h_a_two_checked quadratic_w0_r12_h_a_three_checked

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
