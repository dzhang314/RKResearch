module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0C3ProjectionAdapter
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0C3ClockData
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-! Fit the six selected c3.c two-limb short weights and
specialize the common positive column read. No carry is evaluated. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open Polynomial (C X)
open ArchiveQ0.ExteriorPencil (contract)
open ArchiveQ0.ExteriorPencil.NormalizedColumns (normalized)
open VerticalHistorical (i38JetMk)
open IntegralWord (mass)

theorem quadratic_w0_c3_clock_weight_read {R : Type*} [CommRing R] (g a : R) (i : Fin 6) :
    IntegerPolyRootReplay.eval (quadraticW0C3ClockWeights i 0) g+
      a*IntegerPolyRootReplay.eval (quadraticW0C3ClockWeights i 1) g=
      -quadraticC3LeftWeight .clock g a (quadraticC2Pair i).1 (quadraticC2Pair i).2 := by
  fin_cases i <;>
    norm_num [quadraticC2Pair,quadraticC3LeftWeight,quadraticR0PolarPairWeight,quadraticR0ClockMatrix,
      quadraticR0StrictMatrix,quadraticW0LeftW,quadraticSkew,contract,mass,Nat.factorial,Fin.val_ofNat,
      quadraticW0C3ClockWeights,IntegerPolyRootReplay.eval] <;> ring

def quadraticW0C3ClockCheck (j : Fin 4) : Bool :=
  quadraticW0C3CarryCheck quadraticW0C3ClockBase quadraticW0C3ClockWeights
    quadraticW0C3ClockRemainder quadraticW0C3ClockCarry j

theorem actual_quadratic_W0_clock_c3_c_of_carry {K : Type*} [Field K] [CharZero K]
    (a b : K) (ha : a^2=2) (hb : b^2=3)
    (checked : ∀ j : Fin 4,quadraticW0C3ClockCheck j=true) :
    let m:=i38JetMk K 32
    let v:=quadraticJetCentre b (quadraticLiteralJet a b)
    let d:=m (C (quadraticW0Den:K))
    quadraticTapeRead (m X) (m (C (a+b))) quadraticW0C3ClockRemainder=
      (2*d^6)*(normalized (m X) (m (C (1+a))) (m v) 3).c :=
  actual_quadratic_W0_c3_projection_of_carry .clock a b ha hb quadraticW0C3ClockBase
    quadraticW0C3ClockWeights quadraticW0C3ClockRemainder quadraticW0C3ClockCarry
    (fun g A i=>quadratic_w0_c3_clock_weight_read g A i) checked

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
