module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0C0StrictLimb0
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0C0StrictLimb1
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0C0StrictLimb2
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0C0StrictLimb3
import Mathlib.Tactic.FinCases

@[expose] public section

/-! The actual positive U.a read from four separately checked
plain radical limbs. No closed decision or time carry here. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open Polynomial
open ArchiveQ0.ExteriorPencil.NormalizedColumns (normalized)

theorem actual_quadratic_W0_strict_c0_a_checked {K R : Type*} [Field K] [CharZero K] [CommRing R]
    (m : K[X]→+*R) (a b : K) (ha : a^2=2) (hb : b^2=3) :
    let v:=quadraticJetCentre b (quadraticLiteralJet a b)
    let d:=m (C (quadraticW0Den:K))
    quadraticTapeRead (m X) (m (C (a+b))) quadraticW0C0StrictTape=
      (2*d)*(normalized (m X) (m (C (1+a))) (m v) 0).a := by
  apply actual_quadratic_W0_c0_projection_of_exact .strict m a b ha hb
    quadraticW0C0StrictBase quadraticW0C0StrictTape
  intro j
  fin_cases j
  · exact quadratic_w0_c0_strict_limb0_checked
  · exact quadratic_w0_c0_strict_limb1_checked
  · exact quadratic_w0_c0_strict_limb2_checked
  · exact quadratic_w0_c0_strict_limb3_checked

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
