module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R12HBCrossAssembly
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R12HBCrossTwoChecked
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R12HBCrossThreeChecked

@[expose] public section

/-! The full H.b tape from four separately checked radical limbs.
No new decision, other coordinate, dot, or residual fit. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace

def quadraticW0R12HBCheckedTape : QuadraticTimeTapes :=
  quadraticW0R12HBTape quadraticW0R12HBTwoRemainder quadraticW0R12HBThreeRemainder

theorem quadratic_w0_r12_h_b_read {R : Type*} [CommRing R] (t z : R)
    (hz : z^4=10*z^2-1) (nil : t^32=0) :
    quadraticTapeRead t z quadraticW0R12HBCheckedTape=
      quadraticTapeRead t z quadraticW0C0ClockTape*quadraticTapeRead t z quadraticW0C3StrictRemainder-
        quadraticTapeRead t z quadraticW0C0StrictTape*quadraticTapeRead t z quadraticW0C3ClockRemainder :=
  quadratic_w0_r12_h_b_read_of_rest t z hz nil
    quadraticW0R12HBTwoBase quadraticW0R12HBThreeBase
    quadraticW0R12HBTwoRemainder quadraticW0R12HBThreeRemainder
    quadraticW0R12HBTwoCarry quadraticW0R12HBThreeCarry
    quadratic_w0_r12_h_b_two_checked quadratic_w0_r12_h_b_three_checked

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
