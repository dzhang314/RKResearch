module
public import ERK12QZeroFixedDeterminants
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.QZeroSquare

open scoped Matrix
noncomputable section

def blend (A B : Nat → Nat → ℝ) (u v : ℝ) (i j : Nat) : ℝ :=
  u*A i j+v*B i j

def cubicWeights (u v : ℝ) : Fin 4 → ℝ :=
  ![2*u^3-2*u*v^2,u^2*v+u*v^2,-u^2*v+u*v^2,2*v^3-2*u^2*v]

/-- The four exact sampler readings determine every homogeneous cubic
determinant, without dividing by its actual input coordinates. -/
theorem cubic_det_samples (A B : Nat → Nat → ℝ) (u v : ℝ) :
    2*det3 realOps (blend A B u v)=
      ∑ j : Fin 4,det3 realOps (blend A B (sampleU j.val) (sampleV j.val))*cubicWeights u v j := by
  norm_num [Fin.sum_univ_succ,det3,det2,skip,sub,realOps,blend,
    cubicWeights,sampleU,sampleV] <;> ring

private theorem cubic_weights_only_zero {u v : ℝ} (h : cubicWeights u v=0) :
    u=0 ∧ v=0 := by
  have a := congrFun h (0:Fin 4)
  have b := congrFun h (1:Fin 4)
  have c := congrFun h (2:Fin 4)
  have d := congrFun h (3:Fin 4)
  norm_num [cubicWeights] at a b c d
  have z : u*v^2=0 := by linear_combination (b+c)/2
  rcases mul_eq_zero.mp z with uz|vz
  · rw [uz] at d
    have vz : v^3=0 := by linear_combination d/2
    refine ⟨uz,?_⟩
    by_contra vne
    exact (pow_ne_zero 3 vne) vz
  · have v0 : v=0 := by
      by_contra vne
      exact (pow_ne_zero 2 vne) vz
    rw [v0] at a
    have uz : u^3=0 := by linear_combination a/2
    refine ⟨?_,v0⟩
    by_contra une
    exact (pow_ne_zero 3 une) uz

/-- A single nondeterministically chosen scalar parameter cannot kill
all four exact cubics if their sampled square is nonsingular. -/
theorem cubic_sampling_nonzero_coordinates
    (A B : Nat → Nat → Nat → ℝ) {u v : ℝ}
    (rank : det4 realOps
      (fun i j=>det3 realOps (blend (A i) (B i) (sampleU j) (sampleV j)))≠0)
    (zero : ∀ i : Fin 4,det3 realOps (blend (A i.val) (B i.val) u v)=0) :
    u=0 ∧ v=0 := by
  let M : Matrix (Fin 4) (Fin 4) ℝ :=
    fun i j=>det3 realOps (blend (A i.val) (B i.val) (sampleU j.val) (sampleV j.val))
  have meq := det4_real_matrix
    (fun i j=>det3 realOps (blend (A i) (B i) (sampleU j) (sampleV j)))
  have rankM : M.det≠0 := meq ▸ rank
  have kernel : M *ᵥ cubicWeights u v=0 := by
    funext i
    change (∑ j : Fin 4,M i j*cubicWeights u v j)=0
    have read := cubic_det_samples (A i.val) (B i.val) u v
    rw [zero i,mul_zero] at read
    exact read.symm
  exact cubic_weights_only_zero (Matrix.eq_zero_of_mulVec_eq_zero rankM kernel)

#print axioms cubic_det_samples
#print axioms cubic_sampling_nonzero_coordinates

end
end RKResearch.Certified.Graded.ERK12.QZeroSquare
end
