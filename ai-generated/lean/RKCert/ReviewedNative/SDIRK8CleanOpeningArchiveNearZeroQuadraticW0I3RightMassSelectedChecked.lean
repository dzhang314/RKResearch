module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3RightMassDotFitChecked
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3RightMassSelectedRead

@[expose] public section

/-! The actual right mass comparison with only its selected
radical component replaced by numerically verified coefficients. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open Polynomial

theorem actual_quadratic_W0_I3_right_z_selected_checked {K : Type*} [Field K] [CharZero K]
    (a b : K) (ha : a^2=2) (hb : b^2=3) :
    let u:=C (1+a)
    let v:=quadraticJetCentre b (quadraticLiteralJet a b)
    let q:=quadraticW0StrippedPolynomial a b ha hb
    (X:K[X])^16∣C ((quadraticW0R0SmallDen:K)*(quadraticW0Den:K)^6)*
      (quadraticI3ShortDeck u v q 4).z-quadraticTapeRead X (C (a+b)) quadraticW0I3RightMassSelectedTape :=
  actual_quadratic_W0_I3_right_z_selected_of_dot_fit a b ha hb
    (actual_quadratic_W0_I3_right_mass_dots_checked a b ha hb)

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
