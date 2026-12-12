module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticR0C3LeftWBank
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0C3StrictData
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-! The six short two-limb weights of W=0 c3.a store the
negative left-W projection. This compensates the reused negative
right-W program to read the positive stock column. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open IntegerPolyRootReplay (eval)
open ArchiveQ0.ExteriorPencil (contract)
open IntegralWord (mass)

variable {R : Type*} [CommRing R]

theorem quadratic_w0_c3_strict_weight_read (g a : R) (i : Fin 6) :
    eval (quadraticW0C3StrictWeights i 0) g+a*eval (quadraticW0C3StrictWeights i 1) g=
      -quadraticR0PairWeight (quadraticR0StrictMatrix g)
        (quadraticW0LeftW g a) (quadraticC2Pair i).1 (quadraticC2Pair i).2 := by
  fin_cases i <;>
    norm_num [quadraticC2Pair,quadraticR0PairWeight,quadraticR0StrictMatrix,quadraticW0LeftW,
      quadraticSkew,contract,mass,Nat.factorial,Fin.val_ofNat,quadraticW0C3StrictWeights,
      IntegerPolyRootReplay.eval] <;> ring

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
