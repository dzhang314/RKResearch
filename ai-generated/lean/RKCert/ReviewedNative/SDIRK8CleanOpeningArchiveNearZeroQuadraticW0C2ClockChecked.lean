module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0C2ClockAdapter
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0C2ClockLimb0
import Mathlib.Tactic.FinCases

@[expose] public section

/-! Remaining three signed carry checks and the single actual
doubled c2.c endpoint. No other coordinate or determinant. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open Polynomial
open ArchiveQ0.ExteriorPencil.NormalizedColumns (normalized)
open VerticalHistorical (i38JetMk)

private theorem quadratic_w0_c2_clock_limb1_checked : quadraticW0C2ClockCheck 1=true := by
  decide

private theorem quadratic_w0_c2_clock_limb2_checked : quadraticW0C2ClockCheck 2=true := by
  decide

private theorem quadratic_w0_c2_clock_limb3_checked : quadraticW0C2ClockCheck 3=true := by
  decide

theorem actual_quadratic_W0_clock_c2_c_checked {K : Type*} [Field K] [CharZero K]
    (a b : K) (ha : a^2=2) (hb : b^2=3) :
    let m:=i38JetMk K 32
    let v:=quadraticJetCentre b (quadraticLiteralJet a b)
    let d:=m (C (quadraticW0Den:K))
    quadraticTapeRead (m X) (m (C (a+b))) quadraticW0C2ClockRemainder=
      (2*d^6)*(normalized (m X) (m (C (1+a))) (m v) 2).c := by
  apply actual_quadratic_W0_clock_c2_c_of_carry a b ha hb
  intro i
  fin_cases i
  · exact quadratic_w0_c2_clock_limb0_checked
  · exact quadratic_w0_c2_clock_limb1_checked
  · exact quadratic_w0_c2_clock_limb2_checked
  · exact quadratic_w0_c2_clock_limb3_checked

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
