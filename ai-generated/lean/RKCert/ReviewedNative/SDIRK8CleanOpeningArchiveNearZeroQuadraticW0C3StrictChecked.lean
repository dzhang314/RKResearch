module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0C3StrictAdapter
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0C3StrictLimb0
import Mathlib.Tactic.FinCases

@[expose] public section

/-! The other three signed carries and the single actual
doubled positive W=0 c3.a read. No other coordinate is computed. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open Polynomial
open ArchiveQ0.ExteriorPencil.NormalizedColumns (normalized)
open VerticalHistorical (i38JetMk)

private theorem quadratic_w0_c3_strict_limb1_checked : quadraticW0C3StrictCheck 1=true := by
  decide

private theorem quadratic_w0_c3_strict_limb2_checked : quadraticW0C3StrictCheck 2=true := by
  decide

private theorem quadratic_w0_c3_strict_limb3_checked : quadraticW0C3StrictCheck 3=true := by
  decide

theorem actual_quadratic_W0_strict_c3_a_checked {K : Type*} [Field K] [CharZero K]
    (a b : K) (ha : a^2=2) (hb : b^2=3) :
    let m:=i38JetMk K 32
    let v:=quadraticJetCentre b (quadraticLiteralJet a b)
    let d:=m (C (quadraticW0Den:K))
    quadraticTapeRead (m X) (m (C (a+b))) quadraticW0C3StrictRemainder=
      (2*d^6)*(normalized (m X) (m (C (1+a))) (m v) 3).a := by
  apply actual_quadratic_W0_strict_c3_a_of_carry a b ha hb
  intro i
  fin_cases i
  · exact quadratic_w0_c3_strict_limb0_checked
  · exact quadratic_w0_c3_strict_limb1_checked
  · exact quadratic_w0_c3_strict_limb2_checked
  · exact quadratic_w0_c3_strict_limb3_checked

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
