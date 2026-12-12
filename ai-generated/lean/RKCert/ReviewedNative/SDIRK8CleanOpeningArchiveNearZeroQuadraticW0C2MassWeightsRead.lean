module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticR0MassPolarBank
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0C2StrictWeightsRead
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0C2MassData
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-! Only the six short mass/strict polar weights of the fixed
W=0 c2.b packet are fitted here. No paid powers are evaluated. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open IntegerPolyRootReplay (eval)
open ArchiveQ0.ExteriorPencil (contract)
open IntegralWord (mass)

variable {R : Type*} [CommRing R]

theorem quadratic_w0_c2_mass_weight_read (g a : R) (i : Fin 6) :
    eval (quadraticW0C2MassWeights i 0) g+a*eval (quadraticW0C2MassWeights i 1) g=
      quadraticR0PolarPairWeight quadraticR0MassMatrix (quadraticR0StrictMatrix g)
        (quadraticW0LeftJ g a) (quadraticC2Pair i).1 (quadraticC2Pair i).2 := by
  fin_cases i <;>
    norm_num [quadraticC2Pair,quadraticR0PolarPairWeight,quadraticR0MassMatrix,quadraticR0StrictMatrix,
      quadraticW0LeftJ,quadraticSkew,contract,mass,Nat.factorial,Fin.val_ofNat,
      quadraticW0C2MassWeights,IntegerPolyRootReplay.eval] <;> ring

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
