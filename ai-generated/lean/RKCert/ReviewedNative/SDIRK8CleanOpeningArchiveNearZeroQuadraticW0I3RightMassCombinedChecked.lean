module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3RightMassDotFitChecked
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3RightMassCombinedZeroChecked
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3RightMassCombinedTwoChecked
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3RightMassCombinedThreeChecked

@[expose] public section

/-! Complete checked physical mass coordinate P for the W=0 short deck. No additional computation, no other right coordinate, and no full incidence conclusion. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace

open Polynomial

def quadraticW0I3RightMassCheckedTape : QuadraticTimeTapes :=
  quadraticW0I3RightMassFullTape quadraticW0I3RightMassCombinedZeroRemainder
    quadraticW0I3RightMassCombinedTwoRemainder quadraticW0I3RightMassCombinedThreeRemainder

theorem actual_quadratic_W0_I3_right_z_checked {K : Type*} [Field K] [CharZero K]
    (a b : K) (ha : a^2=2) (hb : b^2=3) :
    let u:=C (1+a)
    let v:=quadraticJetCentre b (quadraticLiteralJet a b)
    let q:=quadraticW0StrippedPolynomial a b ha hb
    (X:K[X])^16∣C ((quadraticW0R0SmallDen:K)*(quadraticW0Den:K)^6)*
      (quadraticI3ShortDeck u v q 4).z-quadraticTapeRead X (C (a+b)) quadraticW0I3RightMassCheckedTape :=
  actual_quadratic_W0_I3_right_z_of_combined_prefixes a b ha hb
    (actual_quadratic_W0_I3_right_mass_dots_checked a b ha hb)
    quadraticW0I3RightMassCombinedZeroRemainder quadraticW0I3RightMassCombinedTwoRemainder
    quadraticW0I3RightMassCombinedThreeRemainder quadratic_W0_I3_right_mass_combined_zero_checked
    quadratic_W0_I3_right_mass_combined_two_checked quadratic_W0_I3_right_mass_combined_three_checked

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
