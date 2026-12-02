module

public import RKCert.ReviewedNative.SDIRK9GradedPrimitiveWindows
public import RKCert.ReviewedNative.SDIRK9GradedActualShares
public import RKCert.ReviewedNative.SDIRK9GradedActualSymbols
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

@[expose] public section

/-! The literal choices of zero, one and the original nonzero diagonal,
not formal identities of opaque symbol indices. -/
namespace RKResearch.Certified.SDIRK9Graded

open CubicTowerProductGate IndexedBilinearReceipts

variable {K : Type*} [Field K]

def scalar (q z : K) (i : Nat) : K :=
  (actualShares i).value (fun k => (basis k).value q z)

theorem zero_basis (q z : K) : (basis 172).value q z=0 := by
  change (⟨1,[],[],[]⟩ : Atom).value q z=0
  simp [Atom.value,Atom.numer,IntegerPolyRootReplay.eval]

theorem null_share : actualShares actualSymbols.nullIdx=⟨172,1,1⟩ := by decide +kernel
theorem unit_share : actualShares actualSymbols.unitIdx=⟨0,-1,1⟩ := by decide +kernel
theorem diagonal_share : actualShares actualSymbols.gamma=⟨1,1,1⟩ := by decide +kernel

theorem zero_scalar (q z : K) : scalar q z actualSymbols.nullIdx=0 := by
  simp [scalar,null_share,Ratio.value,zero_basis]

theorem unit_scalar (q z : K) : scalar q z actualSymbols.unitIdx=1 := by
  have hb : basis 0=SDIRK9DualFitPilot.a0 := rfl
  simp [scalar,unit_share,Ratio.value,hb,SDIRK9DualFitPilot.a0,Atom.value,Atom.numer,IntegerPolyRootReplay.eval]

theorem gamma_scalar [CharZero K] (q z : K) (hd : IntegerPolyRootReplay.eval SDIRK9DualFitPilot.modulus q=0) :
    scalar q z actualSymbols.gamma=(7*q+2)⁻¹ := by
  have hb : basis 1=SDIRK9DualFitPilot.a1 := rfl
  apply eq_inv_of_mul_eq_one_left
  norm_num [scalar,diagonal_share,Ratio.value,hb,Atom.value,Atom.numer,IntegerPolyRootReplay.eval,SDIRK9DualFitPilot.a1]
  norm_num [IntegerPolyRootReplay.eval,SDIRK9DualFitPilot.modulus] at hd
  linear_combination -hd/51840

end RKResearch.Certified.SDIRK9Graded
