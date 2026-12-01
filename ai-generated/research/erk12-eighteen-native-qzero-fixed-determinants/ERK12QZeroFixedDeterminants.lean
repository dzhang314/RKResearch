module
public import ERK12QZeroRoundedRealSound
public import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.QZeroSquare

open scoped Matrix
noncomputable section

theorem det2_real_matrix (f : Nat → Nat → ℝ) :
    det2 realOps f=Matrix.det (Matrix.of (fun i j : Fin 2=>f i.val j.val)) := by
  rw [Matrix.det_fin_two]
  simp [det2,sub,realOps,sub_eq_add_neg,Matrix.of_apply]

theorem det3_real_matrix (f : Nat → Nat → ℝ) :
    det3 realOps f=Matrix.det (Matrix.of (fun i j : Fin 3=>f i.val j.val)) := by
  rw [Matrix.det_fin_three]
  norm_num [det3,det2,sub,realOps,skip,Matrix.of_apply]
  <;> ring

/-- Natural-number hole indexing in the exact portable program is the
same as the actual Mathlib finite minor indexing. -/
theorem skip_succAbove (k : Fin 4) (j : Fin 3) :
    (k.succAbove j).val=skip k.val j.val := by
  by_cases h : j.val < k.val
  · rw [Fin.succAbove_of_castSucc_lt k j h,skip,ite_eq_left h]
    rfl
  · rw [Fin.succAbove_of_le_castSucc k j (Nat.le_of_not_gt h),skip,ite_eq_right h]
    rfl

theorem det4_real_matrix (f : Nat → Nat → ℝ) :
    det4 realOps f=Matrix.det (Matrix.of (fun i j : Fin 4=>f i.val j.val)) := by
  let M : Matrix (Fin 4) (Fin 4) ℝ := fun i j=>f i.val j.val
  change det4 realOps f=Matrix.det M
  rw [Matrix.det_succ_row_zero]
  have minor (k : Fin 4) :
      (M.submatrix Fin.succ k.succAbove).det=
        det3 realOps (fun i j=>f (i+1) (skip k.val j)) := by
    rw [det3_real_matrix]
    congr 1
    funext i j
    change f (i.val+1) (k.succAbove j).val=f (i.val+1) (skip k.val j.val)
    rw [skip_succAbove]
  simp only [minor,Fin.sum_univ_succ,Fin.val_succ,Fin.val_zero,M]
  norm_num [det4,sub,realOps] <;> ring

theorem det3_zero_of_kernel {M : Nat → Nat → ℝ} {v : Fin 3 → ℝ}
    (nz : v≠0) (row : ∀ i : Fin 3,∑ j : Fin 3,M i.val j.val*v j=0) :
    det3 realOps M=0 := by
  rw [det3_real_matrix]
  by_contra safe
  apply nz
  apply Matrix.eq_zero_of_mulVec_eq_zero safe
  funext i
  exact row i

#print axioms det4_real_matrix
#print axioms det3_zero_of_kernel

end
end RKResearch.Certified.Graded.ERK12.QZeroSquare
end
