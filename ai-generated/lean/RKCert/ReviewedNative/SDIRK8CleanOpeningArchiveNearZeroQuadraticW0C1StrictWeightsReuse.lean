module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0C1ProjectionAdapter
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0C3StrictWeightsRead
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0C1Support
import Mathlib.Tactic.FinCases

@[expose] public section

/-! The first c1 coordinate uses the accepted negative strict
left-W weight tapes verbatim. Only its four J-right residual
tapes need a future exact certificate. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open Polynomial
open ArchiveQ0.ExteriorPencil.NormalizedColumns (normalized)

theorem quadratic_w0_c1_strict_weight_length (i : Fin 6) (j : Fin 2) :
    (quadraticW0C3StrictWeights i j).length=7 := by
  fin_cases i <;> fin_cases j <;> rfl

theorem quadratic_w0_c1_strict_data_length (j : Fin 4) :
    (IntegerPolyRootReplay.Packing.data
      (quadraticC1FullExpr (quadraticW0Den:ℤ) quadraticW0Tape quadraticW0C3StrictWeights j)).length≤29 :=
  quadratic_w0_c1_data_length quadraticW0C3StrictWeights 7
    (fun i k=>le_of_eq (quadratic_w0_c1_strict_weight_length i k)) j

variable {K R : Type*} [Field K] [CharZero K] [CommRing R]

theorem actual_quadratic_W0_strict_c1_a_of_exact (m : K[X]→+*R)
    (a b : K) (ha : a^2=2) (hb : b^2=3) (base : ℕ) (r : QuadraticTimeTapes)
    (checked : ∀ j : Fin 4,quadraticW0C1ExactCheck base quadraticW0C3StrictWeights r j=true) :
    let v:=quadraticJetCentre b (quadraticLiteralJet a b)
    let d:=m (C (quadraticW0Den:K))
    quadraticTapeRead (m X) (m (C (a+b))) r=
      (2*d)*(normalized (m X) (m (C (1+a))) (m v) 1).a :=
  actual_quadratic_W0_c1_projection_of_exact .strict m a b ha hb base quadraticW0C3StrictWeights r
    (fun g A i=>quadratic_w0_c3_strict_weight_read g A i) checked

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
