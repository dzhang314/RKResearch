module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R1ConditionalFit
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R1LinearChecked

@[expose] public section

/-! Consume all checked original linear slots; the resulting
theorem concerns only the literal W=0 residual at index one. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open Polynomial

theorem actual_quadratic_W0_r1_fit_checked {K : Type*} [Field K] [CharZero K]
    (a b : K) (ha : a^2=2) (hb : b^2=3) :
    let u:=C (1+a)
    let v:=quadraticJetCentre b (quadraticLiteralJet a b)
    let q:=quadraticW0StrippedPolynomial a b ha hb 1
    (X:K[X])^33∣quadraticNormalizedResidual X u v 1-X^3*q :=
  actual_quadratic_W0_r1_fit_of_linear a b ha hb quadratic_w0_r1_linear_slots_checked

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
