module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0C1MassLimb0
import Mathlib.Tactic.FinCases

@[expose] public section

/-! The remaining plain c1.b limb checks and its exact
signed read under an arbitrary coefficient-preserving time map. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open Polynomial
open ArchiveQ0.ExteriorPencil.NormalizedColumns (normalized)

private theorem quadratic_w0_c1_mass_limb1_checked : quadraticW0C1ExactCheck quadraticW0C1MassBase quadraticW0C3MassWeights quadraticW0C1MassTape 1=true := by
  decide

private theorem quadratic_w0_c1_mass_limb2_checked : quadraticW0C1ExactCheck quadraticW0C1MassBase quadraticW0C3MassWeights quadraticW0C1MassTape 2=true := by
  decide

private theorem quadratic_w0_c1_mass_limb3_checked : quadraticW0C1ExactCheck quadraticW0C1MassBase quadraticW0C3MassWeights quadraticW0C1MassTape 3=true := by
  decide

theorem actual_quadratic_W0_mass_c1_b_checked {K R : Type*} [Field K] [CharZero K] [CommRing R]
    (m : K[X]→+*R) (a b : K) (ha : a^2=2) (hb : b^2=3) :
    let v:=quadraticJetCentre b (quadraticLiteralJet a b)
    let d:=m (C (quadraticW0Den:K))
    quadraticTapeRead (m X) (m (C (a+b))) quadraticW0C1MassTape=
      (2*d)*(normalized (m X) (m (C (1+a))) (m v) 1).b := by
  apply actual_quadratic_W0_mass_c1_b_of_exact m a b ha hb quadraticW0C1MassBase quadraticW0C1MassTape
  intro j
  fin_cases j
  · exact quadratic_w0_c1_mass_limb0_checked
  · exact quadratic_w0_c1_mass_limb1_checked
  · exact quadratic_w0_c1_mass_limb2_checked
  · exact quadratic_w0_c1_mass_limb3_checked

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
