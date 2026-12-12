module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R0DotTailAssembly
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R0DotZeroChecked
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R0DotTwoChecked
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R0DotThreeChecked

@[expose] public section

/-! Bare determinant read from the four independently checked
radical limbs. No target fit or outside scalar is asserted. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace

def quadraticW0R0DotCheckedTape : QuadraticTimeTapes :=
  quadraticW0R0DotTape quadraticW0R0DotZeroRemainder
    quadraticW0R0DotTwoRemainder quadraticW0R0DotThreeRemainder

theorem quadratic_w0_r0_dot_det_read {R : Type*} [CommRing R]
    (t z : R) (hz : z^4=10*z^2-1) (nil : t^33=0) :
    quadraticW0R0TapeDet t z=quadraticTapeRead t z quadraticW0R0DotCheckedTape :=
  quadratic_w0_r0_dot_det_read_of_rest t z hz nil
    quadraticW0R0DotZeroBase quadraticW0R0DotTwoBase quadraticW0R0DotThreeBase
    quadraticW0R0DotZeroRemainder quadraticW0R0DotTwoRemainder quadraticW0R0DotThreeRemainder
    quadraticW0R0DotZeroCarry quadraticW0R0DotTwoCarry quadraticW0R0DotThreeCarry
    quadratic_w0_r0_dot_zero_checked quadratic_w0_r0_dot_two_checked quadratic_w0_r0_dot_three_checked

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
