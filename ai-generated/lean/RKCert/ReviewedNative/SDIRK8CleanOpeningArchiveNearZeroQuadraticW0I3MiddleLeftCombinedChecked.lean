module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3MiddleLeftCombinedZeroChecked
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3MiddleLeftCombinedTwoChecked
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3MiddleLeftCombinedThreeChecked

@[expose] public section

/-! First fully checked short deck coordinate only. No other
middle coordinate or incidence conclusion is asserted. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open Polynomial

def quadraticW0I3MiddleLeftCheckedTape : QuadraticTimeTapes :=
  quadraticW0I3MiddleLeftFullTape quadraticW0I3MiddleLeftCombinedZeroRemainder
    quadraticW0I3MiddleLeftCombinedTwoRemainder quadraticW0I3MiddleLeftCombinedThreeRemainder

theorem actual_quadratic_W0_I3_left_x_checked {K : Type*} [Field K] [CharZero K]
    (a b : K) (ha : a^2=2) (hb : b^2=3) :
    let u:=C (1+a)
    let v:=quadraticJetCentre b (quadraticLiteralJet a b)
    let q:=quadraticW0StrippedPolynomial a b ha hb
    (X:K[X])^16∣C ((quadraticW0R0SmallDen:K)*(quadraticW0Den:K)^6)*
      (quadraticI3ShortDeck u v q 3).x-X*quadraticTapeRead X (C (a+b)) quadraticW0I3MiddleLeftCheckedTape :=
  actual_quadratic_W0_I3_left_x_of_remaining_prefixes a b ha hb
    quadraticW0I3MiddleLeftCombinedZeroRemainder quadraticW0I3MiddleLeftCombinedTwoRemainder
    quadraticW0I3MiddleLeftCombinedThreeRemainder quadratic_W0_I3_left_combined_zero_checked
    quadratic_W0_I3_left_combined_two_checked quadratic_W0_I3_left_combined_three_checked

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
