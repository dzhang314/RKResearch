module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0C0MassLimb0
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0C0MassLimb1
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0C0MassLimb2
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0C0MassLimb3
import Mathlib.Tactic.FinCases

@[expose] public section

/-! The actual positive U.b read from four separately paid
plain radical limbs. There is no decision or time carry here. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open Polynomial
open ArchiveQ0.ExteriorPencil.NormalizedColumns (normalized)

theorem actual_quadratic_W0_mass_c0_b_checked {K R : Type*} [Field K] [CharZero K] [CommRing R]
    (m : K[X]→+*R) (a b : K) (ha : a^2=2) (hb : b^2=3) :
    let v:=quadraticJetCentre b (quadraticLiteralJet a b)
    let d:=m (C (quadraticW0Den:K))
    quadraticTapeRead (m X) (m (C (a+b))) quadraticW0C0MassTape=
      (2*d)*(normalized (m X) (m (C (1+a))) (m v) 0).b := by
  apply actual_quadratic_W0_c0_projection_of_exact .mass m a b ha hb
    quadraticW0C0MassBase quadraticW0C0MassTape
  intro j
  fin_cases j
  · exact quadratic_w0_c0_mass_limb0_checked
  · exact quadratic_w0_c0_mass_limb1_checked
  · exact quadratic_w0_c0_mass_limb2_checked
  · exact quadratic_w0_c0_mass_limb3_checked

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
