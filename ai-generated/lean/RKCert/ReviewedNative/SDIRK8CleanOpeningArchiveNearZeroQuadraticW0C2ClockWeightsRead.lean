module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticR0ClockPolarBank
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0C2StrictWeightsRead
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0C2ClockData
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-! Only the six short clock/strict polar weights of the fixed
W=0 c2.c packet are fitted here. No paid powers are evaluated. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open IntegerPolyRootReplay (eval)
open ArchiveQ0.ExteriorPencil (contract)
open IntegralWord (mass)

variable {R : Type*} [CommRing R]

theorem quadratic_w0_c2_clock_weight_read (g a : R) (i : Fin 6) :
    eval (quadraticW0C2ClockWeights i 0) g+a*eval (quadraticW0C2ClockWeights i 1) g=
      quadraticR0PolarPairWeight quadraticR0ClockMatrix (quadraticR0StrictMatrix g)
        (quadraticW0LeftJ g a) (quadraticC2Pair i).1 (quadraticC2Pair i).2 := by
  fin_cases i <;>
    norm_num [quadraticC2Pair,quadraticR0PolarPairWeight,quadraticR0ClockMatrix,quadraticR0StrictMatrix,
      quadraticW0LeftJ,quadraticSkew,contract,mass,Nat.factorial,Fin.val_ofNat,
      quadraticW0C2ClockWeights,IntegerPolyRootReplay.eval] <;> ring

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
