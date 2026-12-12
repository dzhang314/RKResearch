module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R0CrossAOneChecked
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R0CrossATwoChecked
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R0CrossAThreeChecked

@[expose] public section

/-! The exact A remainder, assembled only from its four
separately checked limbs. No other cross, dot or target. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace

def quadraticW0R0CrossACheckedTape : QuadraticTimeTapes :=
  quadraticW0R0CrossATape quadraticW0R0CrossAOneRemainder
    quadraticW0R0CrossATwoRemainder quadraticW0R0CrossAThreeRemainder

theorem quadratic_w0_r0_cross_a_read {R : Type*} [CommRing R] (t z : R)
    (hz : z^4=10*z^2-1) (nil : t^33=0) :
    quadraticTapeRead t z quadraticW0R0CrossACheckedTape=
      quadraticTapeRead t z quadraticW0C1MassTape*quadraticTapeRead t z quadraticW0C2ClockRemainder-
        quadraticTapeRead t z quadraticW0C1ClockTape*quadraticTapeRead t z quadraticW0C2MassRemainder :=
  quadratic_w0_r0_cross_a_read_of_rest t z hz nil
    quadraticW0R0CrossAOneBase quadraticW0R0CrossATwoBase quadraticW0R0CrossAThreeBase
    quadraticW0R0CrossAOneRemainder quadraticW0R0CrossATwoRemainder quadraticW0R0CrossAThreeRemainder
    quadraticW0R0CrossAOneCarry quadraticW0R0CrossATwoCarry quadraticW0R0CrossAThreeCarry
    quadratic_w0_r0_cross_a_one_checked quadratic_w0_r0_cross_a_two_checked quadratic_w0_r0_cross_a_three_checked

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
