module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R2LinearChecked
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R2ConditionalFit

@[expose] public section

/-! The original W=0 r2 fit, using the already checked exact
linear comparison. No new arithmetic, other residual, or
incidence is asserted. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open Polynomial

theorem actual_quadratic_W0_r2_fit_checked {K : Type*} [Field K] [CharZero K]
    (a b : K) (ha : a^2=2) (hb : b^2=3) :
    let u:=C (1+a)
    let v:=quadraticJetCentre b (quadraticLiteralJet a b)
    let q:=quadraticW0StrippedPolynomial a b ha hb 2
    (X:K[X])^33∣quadraticNormalizedResidual X u v 2-X^3*q :=
  actual_quadratic_W0_r2_fit_of_linear a b ha hb quadratic_w0_r2_linear_fit_checked

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
