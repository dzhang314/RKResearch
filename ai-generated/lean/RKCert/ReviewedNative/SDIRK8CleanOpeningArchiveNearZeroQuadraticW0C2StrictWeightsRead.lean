module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticR0StrictBank
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0C2StrictData
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-! The six two-limb short weights of the signed c2.a packet
are fitted to the literal strict word and left J kernel.
This pays no high-power data or signed carry. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open ArchiveQ0.ExteriorPencil (Kernels contract)
open IntegralWord (mass)

def quadraticC2Pair : Fin 6→Fin 4×Fin 4 :=
  ![(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]

def quadraticC2Shift : Fin 6→ℕ := ![4,3,2,2,1,0]

def quadraticC2Sum {R : Type*} [Add R] (f : Fin 6→R) : R :=
  f 0+f 1+f 2+f 3+f 4+f 5

variable {R : Type*} [CommRing R]

theorem quadratic_c2_contract_pairs (f : Kernels R) :
    contract f=quadraticC2Sum (fun i=>f (quadraticC2Pair i).1 (quadraticC2Pair i).2) := rfl

theorem quadratic_w0_c2_strict_weight_read (g a : R) (i : Fin 6) :
    quadraticR0PairWeight (quadraticR0StrictMatrix g) (quadraticW0LeftJ g a)
      (quadraticC2Pair i).1 (quadraticC2Pair i).2=
        IntegerPolyRootReplay.eval (quadraticW0C2StrictWeights i 0) g+
          a*IntegerPolyRootReplay.eval (quadraticW0C2StrictWeights i 1) g := by
  fin_cases i <;>
    norm_num [quadraticC2Pair,quadraticR0PairWeight,quadraticR0StrictMatrix,quadraticW0LeftJ,
      quadraticSkew,contract,mass,Nat.factorial,Fin.val_ofNat,quadraticW0C2StrictWeights,
      IntegerPolyRootReplay.eval] <;> ring

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
