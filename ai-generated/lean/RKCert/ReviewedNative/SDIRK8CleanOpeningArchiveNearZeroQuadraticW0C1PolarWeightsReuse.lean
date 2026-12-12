module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0C1ProjectionAdapter
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0C1Support
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0C3MassFit
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0C3ClockFit
import Mathlib.Tactic.FinCases

@[expose] public section

/-! Both J-right polar components inherit the already checked
negative C3 left-W weights. Nothing is refitted. The exact tape
support is 28 slots and neither carry layer is imported. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open Polynomial
open ArchiveQ0.ExteriorPencil.NormalizedColumns (normalized)
open IntegerPolyRootReplay (ZP)

def quadraticW0C1PolarCoordinate : Bool→QuadraticC3Coordinate
  | false => .mass
  | true => .clock

def quadraticW0C1PolarWeights : Bool→Fin 6→Fin 2→ZP
  | false => quadraticW0C3MassWeights
  | true => quadraticW0C3ClockWeights

theorem quadratic_w0_c1_polar_weight_read {R : Type*} [CommRing R]
    (clock : Bool) (g a : R) (i : Fin 6) :
    IntegerPolyRootReplay.eval (quadraticW0C1PolarWeights clock i 0) g+
      a*IntegerPolyRootReplay.eval (quadraticW0C1PolarWeights clock i 1) g=
      -quadraticC3LeftWeight (quadraticW0C1PolarCoordinate clock) g a
        (quadraticC2Pair i).1 (quadraticC2Pair i).2 := by
  cases clock
  · exact quadratic_w0_c3_mass_weight_read g a i
  · exact quadratic_w0_c3_clock_weight_read g a i

theorem quadratic_w0_c1_polar_weight_length (clock : Bool) (i : Fin 6) (j : Fin 2) :
    (quadraticW0C1PolarWeights clock i j).length=6 := by
  cases clock <;> fin_cases i <;> fin_cases j <;> rfl

theorem quadratic_w0_c1_polar_data_length (clock : Bool) (j : Fin 4) :
    (IntegerPolyRootReplay.Packing.data
      (quadraticC1FullExpr (quadraticW0Den:ℤ) quadraticW0Tape (quadraticW0C1PolarWeights clock) j)).length≤28 :=
  quadratic_w0_c1_data_length (quadraticW0C1PolarWeights clock) 6
    (fun i k=>le_of_eq (quadratic_w0_c1_polar_weight_length clock i k)) j

variable {K R : Type*} [Field K] [CharZero K] [CommRing R]

theorem actual_quadratic_W0_polar_c1_of_exact (clock : Bool) (m : K[X]→+*R)
    (a b : K) (ha : a^2=2) (hb : b^2=3) (base : ℕ) (r : QuadraticTimeTapes)
    (checked : ∀ j : Fin 4,quadraticW0C1ExactCheck base (quadraticW0C1PolarWeights clock) r j=true) :
    let v:=quadraticJetCentre b (quadraticLiteralJet a b)
    let d:=m (C (quadraticW0Den:K))
    quadraticTapeRead (m X) (m (C (a+b))) r=
      (2*d)*quadraticC3Select (quadraticW0C1PolarCoordinate clock)
        (normalized (m X) (m (C (1+a))) (m v) 1) :=
  actual_quadratic_W0_c1_projection_of_exact (quadraticW0C1PolarCoordinate clock)
    m a b ha hb base (quadraticW0C1PolarWeights clock) r
    (fun g A i=>quadratic_w0_c1_polar_weight_read clock g A i) checked

theorem actual_quadratic_W0_mass_c1_b_of_exact (m : K[X]→+*R)
    (a b : K) (ha : a^2=2) (hb : b^2=3) (base : ℕ) (r : QuadraticTimeTapes)
    (checked : ∀ j : Fin 4,quadraticW0C1ExactCheck base quadraticW0C3MassWeights r j=true) :
    let v:=quadraticJetCentre b (quadraticLiteralJet a b)
    let d:=m (C (quadraticW0Den:K))
    quadraticTapeRead (m X) (m (C (a+b))) r=
      (2*d)*(normalized (m X) (m (C (1+a))) (m v) 1).b :=
  actual_quadratic_W0_polar_c1_of_exact false m a b ha hb base r checked

theorem actual_quadratic_W0_clock_c1_c_of_exact (m : K[X]→+*R)
    (a b : K) (ha : a^2=2) (hb : b^2=3) (base : ℕ) (r : QuadraticTimeTapes)
    (checked : ∀ j : Fin 4,quadraticW0C1ExactCheck base quadraticW0C3ClockWeights r j=true) :
    let v:=quadraticJetCentre b (quadraticLiteralJet a b)
    let d:=m (C (quadraticW0Den:K))
    quadraticTapeRead (m X) (m (C (a+b))) r=
      (2*d)*(normalized (m X) (m (C (1+a))) (m v) 1).c :=
  actual_quadratic_W0_polar_c1_of_exact true m a b ha hb base r checked

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
