module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0C3ProjectionAdapter
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0C3MassData
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-! Fit the six selected c3.b two-limb short weights and
specialize the common positive column read. No carry is evaluated. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open Polynomial (C X)
open ArchiveQ0.ExteriorPencil (contract)
open ArchiveQ0.ExteriorPencil.NormalizedColumns (normalized)
open VerticalHistorical (i38JetMk)
open IntegralWord (mass)

theorem quadratic_w0_c3_mass_weight_read {R : Type*} [CommRing R] (g a : R) (i : Fin 6) :
    IntegerPolyRootReplay.eval (quadraticW0C3MassWeights i 0) g+
      a*IntegerPolyRootReplay.eval (quadraticW0C3MassWeights i 1) g=
      -quadraticC3LeftWeight .mass g a (quadraticC2Pair i).1 (quadraticC2Pair i).2 := by
  fin_cases i <;>
    norm_num [quadraticC2Pair,quadraticC3LeftWeight,quadraticR0PolarPairWeight,quadraticR0MassMatrix,
      quadraticR0StrictMatrix,quadraticW0LeftW,quadraticSkew,contract,mass,Nat.factorial,Fin.val_ofNat,
      quadraticW0C3MassWeights,IntegerPolyRootReplay.eval] <;> ring

def quadraticW0C3MassCheck (j : Fin 4) : Bool :=
  quadraticW0C3CarryCheck quadraticW0C3MassBase quadraticW0C3MassWeights
    quadraticW0C3MassRemainder quadraticW0C3MassCarry j

theorem actual_quadratic_W0_mass_c3_b_of_carry {K : Type*} [Field K] [CharZero K]
    (a b : K) (ha : a^2=2) (hb : b^2=3)
    (checked : ∀ j : Fin 4,quadraticW0C3MassCheck j=true) :
    let m:=i38JetMk K 32
    let v:=quadraticJetCentre b (quadraticLiteralJet a b)
    let d:=m (C (quadraticW0Den:K))
    quadraticTapeRead (m X) (m (C (a+b))) quadraticW0C3MassRemainder=
      (2*d^6)*(normalized (m X) (m (C (1+a))) (m v) 3).b :=
  actual_quadratic_W0_c3_projection_of_carry .mass a b ha hb quadraticW0C3MassBase
    quadraticW0C3MassWeights quadraticW0C3MassRemainder quadraticW0C3MassCarry
    (fun g A i=>quadratic_w0_c3_mass_weight_read g A i) checked

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
