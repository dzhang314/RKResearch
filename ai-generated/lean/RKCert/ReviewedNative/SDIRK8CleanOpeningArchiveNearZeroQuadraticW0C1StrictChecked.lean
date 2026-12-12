module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0C1StrictLimb0
import Mathlib.Tactic.FinCases

@[expose] public section

/-! The other three plain exact packed equalities and the
actual signed c1.a coordinate in any target ring. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open Polynomial
open ArchiveQ0.ExteriorPencil.NormalizedColumns (normalized)

private theorem quadratic_w0_c1_strict_limb1_checked :
    quadraticW0C1ExactCheck quadraticW0C1StrictBase quadraticW0C3StrictWeights quadraticW0C1StrictTape 1=true := by
  decide

private theorem quadratic_w0_c1_strict_limb2_checked :
    quadraticW0C1ExactCheck quadraticW0C1StrictBase quadraticW0C3StrictWeights quadraticW0C1StrictTape 2=true := by
  decide

private theorem quadratic_w0_c1_strict_limb3_checked :
    quadraticW0C1ExactCheck quadraticW0C1StrictBase quadraticW0C3StrictWeights quadraticW0C1StrictTape 3=true := by
  decide

theorem actual_quadratic_W0_strict_c1_a_checked {K R : Type*} [Field K] [CharZero K] [CommRing R]
    (m : K[X]→+*R) (a b : K) (ha : a^2=2) (hb : b^2=3) :
    let v:=quadraticJetCentre b (quadraticLiteralJet a b)
    let d:=m (C (quadraticW0Den:K))
    quadraticTapeRead (m X) (m (C (a+b))) quadraticW0C1StrictTape=
      (2*d)*(normalized (m X) (m (C (1+a))) (m v) 1).a := by
  apply actual_quadratic_W0_strict_c1_a_of_exact m a b ha hb quadraticW0C1StrictBase quadraticW0C1StrictTape
  intro j
  fin_cases j
  · exact quadratic_w0_c1_strict_limb0_checked
  · exact quadratic_w0_c1_strict_limb1_checked
  · exact quadratic_w0_c1_strict_limb2_checked
  · exact quadratic_w0_c1_strict_limb3_checked

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
