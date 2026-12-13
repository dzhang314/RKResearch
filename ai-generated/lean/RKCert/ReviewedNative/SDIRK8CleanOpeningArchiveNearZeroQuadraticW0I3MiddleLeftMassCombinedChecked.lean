module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3MiddleLeftMassCombinedZeroChecked
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3MiddleLeftMassCombinedTwoChecked
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3MiddleLeftMassCombinedThreeChecked

@[expose] public section

/-! Full checked middle slot 3 z at the W=0 short cut. No
right coordinate or I3 incidence conclusion is asserted. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open Polynomial

def quadraticW0I3MiddleLeftMassCheckedTape : QuadraticTimeTapes :=
  quadraticW0I3MiddleLeftMassFullTape quadraticW0I3MiddleLeftMassCombinedZeroRemainder
    quadraticW0I3MiddleLeftMassCombinedTwoRemainder quadraticW0I3MiddleLeftMassCombinedThreeRemainder

theorem actual_quadratic_W0_I3_left_z_checked {K : Type*} [Field K] [CharZero K]
    (a b : K) (ha : a^2=2) (hb : b^2=3) :
    let u:=C (1+a)
    let v:=quadraticJetCentre b (quadraticLiteralJet a b)
    let q:=quadraticW0StrippedPolynomial a b ha hb
    (X:K[X])^16∣C ((quadraticW0R0SmallDen:K)*(quadraticW0Den:K)^6)*
      (quadraticI3ShortDeck u v q 3).z-quadraticTapeRead X (C (a+b)) quadraticW0I3MiddleLeftMassCheckedTape :=
  actual_quadratic_W0_I3_left_z_of_remaining_prefixes a b ha hb
    quadraticW0I3MiddleLeftMassCombinedZeroRemainder quadraticW0I3MiddleLeftMassCombinedTwoRemainder
    quadraticW0I3MiddleLeftMassCombinedThreeRemainder quadratic_W0_I3_left_mass_combined_zero_checked
    quadratic_W0_I3_left_mass_combined_two_checked quadratic_W0_I3_left_mass_combined_three_checked

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
