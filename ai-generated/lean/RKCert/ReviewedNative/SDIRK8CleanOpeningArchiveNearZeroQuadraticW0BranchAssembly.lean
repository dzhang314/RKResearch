module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R0LinearChecked
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R1FitChecked
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R2FitChecked
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0SampleRead
import Mathlib.Tactic.FinCases

@[expose] public section

/-! The three checked original W=0 residuals, and their exact
transition to the actual I3 sample once incidence is supplied. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open Polynomial

theorem actual_quadratic_W0_three_residuals {K : Type*} [Field K] [CharZero K]
    (a b : K) (ha : a^2=2) (hb : b^2=3) :
    let u:=C (1+a)
    let v:=quadraticJetCentre b (quadraticLiteralJet a b)
    let q:=quadraticW0StrippedPolynomial a b ha hb
    ∀ i : Fin 3,(X:K[X])^33∣quadraticNormalizedResidual X u v i-X^3*q i.castSucc := by
  intro u v q i
  fin_cases i
  · exact actual_quadratic_W0_r0_fit_checked a b ha hb
  · exact actual_quadratic_W0_r1_fit_checked a b ha hb
  · exact actual_quadratic_W0_r2_fit_checked a b ha hb

theorem actual_quadratic_I3_W0_of_incidence {K : Type*} [Field K] [CharZero K]
    (a b : K) (ha : a^2=2) (hb : b^2=3)
    (incidence : let u:=C (1+a)
      let v:=quadraticJetCentre b (quadraticLiteralJet a b)
      let q:=quadraticW0StrippedPolynomial a b ha hb
      (X:K[X])^30∣archivePrimitiveI3 X u v q) :
    (X:K[X])^46∣(archiveOppositeI3 (X:K[X]) (C (1+a))).eval
      (quadraticJetCentre b (quadraticLiteralJet a b)) :=
  actual_quadratic_I3_sample_of_stripped_packet _ _ _ 30
    (actual_quadratic_W0_stripped_guard a b ha hb)
    (actual_quadratic_W0_three_residuals a b ha hb) incidence

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
