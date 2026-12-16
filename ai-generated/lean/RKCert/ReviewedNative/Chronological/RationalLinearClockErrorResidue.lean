module

public import RKCert.ReviewedNative.Chronological.RationalClockRowJets
import Mathlib.Tactic.Ring

public section

/-! # Constant clock-error read of a regular grade-one row -/

namespace RKResearch.Certified.Graded.Chronological

open Matrix

variable {K β : Type*} [Field K] [Fintype β]

/-- For a grade-one row with a regular clock discrepancy, its actual
constant error residue is the first jet of the normalized error.
The same transfer's constant and first residues appear without
any denominator or characteristic assumption. -/
theorem rational_clock_linear_error_residue (G : Matrix β β (RatFunc K))
    (regG : ∀ i j, (G i j).intDegree≤0) (f : β → RatFunc K) (ξ : K)
    (cap : ∀ i, (f i).intDegree≤1)
    (err : ∀ i, (rationalRowShift G f i-RatFunc.C ξ*f i).intDegree≤0) :
    let s := (RatFunc.X : RatFunc K)⁻¹
    let l : β → K := fun i => infinityResidue (s*f i)
    let v : β → K := fun i => infinityFirstJet (s*f i)
    let G₀ := regularTransferLeading G
    let G₁ := regularTransferFirstJet G
    ∀ j, infinityResidue (rationalRowShift G f j-RatFunc.C ξ*f j)=
      (((v+l) ᵥ* G₀+l ᵥ* G₁)-ξ • v) j := by
  intro s l v G₀ G₁ j
  have core := rational_clock_shift_scaled_values G regG f 1 (fun i => Or.inr (cap i)) j
  have jetLs : infinityFirstJet (s*rationalRowShift G f j)=((v+l) ᵥ* G₀+l ᵥ* G₁) j := by
    simpa only [zpow_neg_one,Int.cast_one,one_smul] using core.2.2
  have regf : (s*f j).intDegree≤0 :=
    rational_intDegree_mul_le_of_nonneg (by decide : 0≤(-1:ℤ)+1)
      (by
        change ((RatFunc.X : RatFunc K)⁻¹).intDegree≤-1
        rw [RatFunc.intDegree_inv,RatFunc.intDegree_X])
      (cap j)
  have regR : (RatFunc.C ξ*(s*f j)).intDegree≤0 :=
    rational_intDegree_mul_le_of_nonneg le_rfl (RatFunc.intDegree_C _).le regf
  let error := rationalRowShift G f j-RatFunc.C ξ*f j
  have smallS : rationalGrowthBelow s 0 :=
    Or.inr (by
      change ((RatFunc.X : RatFunc K)⁻¹).intDegree<0
      rw [RatFunc.intDegree_inv,RatFunc.intDegree_X]
      decide)
  have small : rationalGrowthBelow (s*error) 0 := by
    have re : error.intDegree≤0 := err j
    simpa only [add_zero] using smallS.mul re
  have regE : (s*error).intDegree≤0 := by
    rcases small with z | h
    · rw [z,RatFunc.intDegree_zero]
    · exact h.le
  have jetE : infinityFirstJet (s*error)=infinityResidue error := by
    rw [infinityFirstJet_entry,infinityResidue_eq_zero_of_below small,map_zero,sub_zero]
    change infinityResidue ((RatFunc.X : RatFunc K)*((RatFunc.X : RatFunc K)⁻¹*error))=_
    rw [← mul_assoc,mul_inv_cancel₀ RatFunc.X_ne_zero,one_mul]
  have jetR : infinityFirstJet (RatFunc.C ξ*(s*f j))=ξ*v j := by
    rw [infinityFirstJet_mul (RatFunc.intDegree_C _).le regf,infinityFirstJet_const,
      infinityResidue_const,zero_mul,zero_add]
  have split : s*error+RatFunc.C ξ*(s*f j)=s*rationalRowShift G f j := by
    dsimp only [error]
    ring
  have eq := infinityFirstJet_add regE regR
  rw [split,jetLs,jetE,jetR] at eq
  exact (eq_sub_iff_add_eq).mpr eq.symm

end RKResearch.Certified.Graded.Chronological
