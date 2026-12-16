module

public import RKCert.ReviewedNative.Chronological.RationalClockRowJets

public section

/-! # Constant residue through actual finite-dimensional reads -/

namespace RKResearch.Certified.Graded.Chronological

open Matrix

variable {K I J : Type*} [Field K] [Fintype I]

/-- Taking regular constant residues commutes with a constant matrix read. -/
theorem rationalRead_regular_residue
    (A : Matrix J I K) (v : I → RatFunc K) (reg : ∀ i, (v i).intDegree≤0) (j : J) :
    (rationalRead A v j).intDegree≤0 ∧
      infinityResidue (rationalRead A v j)=A.mulVecLin (infinityResidue ∘ v) j := by
  classical
  let f (i : I) := A j i • v i
  have rf (i : I) : (f i).intDegree≤0 := by
    change (A j i • v i).intDegree≤0
    rw [RatFunc.smul_eq_C_mul]
    exact rational_intDegree_mul_le_of_nonneg le_rfl (RatFunc.intDegree_C _).le (reg i)
  obtain ⟨deg,r⟩ := infinityResidue_sum Finset.univ f (fun i _ => rf i)
  rw [rationalRead_apply_sum]
  refine ⟨deg,r.trans ?_⟩
  change (∑ i, infinityResidue (A j i • v i))=∑ i, A j i*infinityResidue (v i)
  exact Finset.sum_congr rfl (fun i _ => by
    rw [RatFunc.smul_eq_C_mul,infinityResidue_mul (RatFunc.intDegree_C _).le (reg i),
      infinityResidue_const])

/-- On a wholly regular prefix, the constant term of a pencil
column belongs to the ground-field primitive kernel. -/
theorem rationalPencil_regular_constant_kernel [Fintype J]
    (T D : Matrix J I K) (v : I → RatFunc K)
    (reg : ∀ i, (v i).intDegree≤0) (pen : v∈rationalPencilKernel T D 0) :
    infinityResidue ∘ v∈D.mulVecLin.ker := by
  have eq : rationalRead T v=(RatFunc.X : RatFunc K) • rationalRead D v := by
    simpa only [map_zero,add_zero] using (mem_rationalPencilKernel T D 0 v).mp pen
  apply LinearMap.mem_ker.mpr
  funext j
  rw [← (rationalRead_regular_residue D v reg j).2,Pi.zero_apply]
  apply infinityResidue_eq_zero_of_below
  let s : RatFunc K := RatFunc.X⁻¹
  have small : rationalGrowthBelow s 0 := Or.inr (by
    change ((RatFunc.X : RatFunc K)⁻¹).intDegree<0
    rw [RatFunc.intDegree_inv,RatFunc.intDegree_X]
    decide)
  have less : rationalGrowthBelow (s*rationalRead T v j) 0 := by
    simpa only [add_zero] using small.mul (rationalRead_regular_residue T v reg j).1
  rw [eq,Pi.smul_apply,smul_eq_mul,← mul_assoc,inv_mul_cancel₀ RatFunc.X_ne_zero,one_mul] at less
  exact less

/-- A regular base row's shifted clock error has the literal
constant residue read through the original transfer's constant matrix. -/
theorem rationalRowShift_regular_constant (G : Matrix I I (RatFunc K))
    (regG : ∀ i j, (G i j).intDegree≤0)
    (v : I → RatFunc K) (regv : ∀ i, (v i).intDegree≤0) (x : K) :
    (fun j => infinityResidue ((rationalRowShift G v-x • v) j))=
      (infinityResidue ∘ v) ᵥ* regularTransferLeading G-x • (infinityResidue ∘ v) := by
  funext j
  have eq := (rational_clock_shift_scaled_values G regG v 0 (fun i => Or.inr (regv i)) j)
  have lhs : (rationalRowShift G v j).intDegree≤0 ∧
      infinityResidue (rationalRowShift G v j)=((infinityResidue ∘ v) ᵥ* regularTransferLeading G) j := by
    exact ⟨by simpa only [neg_zero,zpow_zero,one_mul] using eq.1,
      by
        change infinityResidue (rationalRowShift G v j)=
          ((fun i => infinityResidue (v i)) ᵥ* regularTransferLeading G) j
        simpa only [neg_zero,zpow_zero,one_mul] using eq.2.1⟩
  have r : (RatFunc.C x*v j).intDegree≤0 :=
    rational_intDegree_mul_le_of_nonneg le_rfl (RatFunc.intDegree_C _).le (regv j)
  have neg : (-(RatFunc.C x*v j)).intDegree≤0 := by simpa only [RatFunc.intDegree_neg] using r
  rw [Pi.sub_apply,Pi.smul_apply,RatFunc.smul_eq_C_mul,sub_eq_add_neg,
    infinityResidue_add lhs.1 neg,lhs.2]
  have e : infinityResidue (-(RatFunc.C x*v j))= -infinityResidue (RatFunc.C x*v j) := by
    have a := infinityResidue_add r neg
    rw [add_neg_cancel] at a
    have zero : infinityResidue (0 : RatFunc K)=0 :=
      infinityResidue_eq_zero_of_below (Or.inl rfl)
    rw [zero] at a
    exact eq_neg_of_add_eq_zero_right a.symm
  rw [e,infinityResidue_mul (RatFunc.intDegree_C _).le (regv j),infinityResidue_const,
    Pi.sub_apply,Pi.smul_apply,Function.comp_apply,smul_eq_mul,sub_eq_add_neg]

end RKResearch.Certified.Graded.Chronological
