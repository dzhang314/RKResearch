module

public import RKCert.ReviewedNative.MonicCoefficientModel
public import Mathlib.Data.ZMod.Basic

@[expose] public section

/-! Size-three kernel smoke test only. Its modulus is the cubic
factor of the oriented degree-27 complement, not the center-2
clock cubic. The product uses already recorded residues. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter2Checkpoint
open MonicCoefficientModel

local instance : Fact (1<1031) := ⟨by decide⟩

def fromList {n : ℕ} {m : Fin (n+1)→ZMod 1031} (a : List Nat) : Model m :=
  ofCoeffs (fun i=>(a.getD i.val 0:ZMod 1031))

def cubicTail (i : Fin 3) : ZMod 1031 := ([205,70,139].getD i.val 0:ℕ)

abbrev D3 := Model (n:=2) cubicTail

def x3 : D3 := generator

/-- Check the generator orientation and a single monic shift. -/
theorem cubic_basis_step : x3^3=(fromList [205,70,139]:D3) := by
  decide

/-- Test a dense product and its reduction, without finding any
inverse or evaluating an archive row in the kernel. -/
theorem cubic_basis_product :
    (fromList [539,824,381]:D3)*fromList [257,405,249]=1 := by
  decide

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter2Checkpoint
