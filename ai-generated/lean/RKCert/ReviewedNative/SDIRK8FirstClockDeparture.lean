module

public import RKCert.ReviewedNative.NonsingularDIRKStageFloor
import Mathlib.Tactic.LinearCombination

@[expose] public section
namespace RKResearch.Certified.Graded
open scoped BigOperators Matrix
variable {K : Type*} [Field K]

/-- A constant predecessor reading removes all dependence on the way
the row distributes its strict coefficients among those predecessors. -/
theorem const_predecessor_read {s : ℕ} {A : Matrix (Fin s) (Fin s) K}
    (low : A.IsLowerTriangular) (g : K) (hd : ∀ i,A i i=g) (i : Fin s) (w : Fin s→K)
    (u : K) (pre : ∀ (j : Fin s), (j < i) → w j=u) :
    mat A w i = g*w i+(nodes A i-g)*u := by
  let y:=w-u • (1:Fin s→K)
  have z (j : Fin s) (before : j < i) : y j=0 := by simp [y,pre j before]
  have t:=lowerTriangular_mulVec_pivot low i y z
  change mat A (w-u • (1:Fin s→K)) i=A i i*(w i-u*1) at t
  rw [map_sub,map_smul,hd] at t
  change mat A w i-u*nodes A i=g*(w i-u*1) at t
  linear_combination t

theorem departure_exists {s : ℕ} {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K}
    (h : HasOrder 8 A b) (g : K) : ∃ y : Fin s,nodes A y≠g ∧ ∀ (j : Fin s), (j < y) → nodes A j=g := by
  classical
  have ex : ∃ i,nodes A i≠g := by
    by_contra! con
    have sum : ∑ i,b i=1:=by simpa [dotProduct] using h.hasQuadratureOrder 0 (by decide)
    have mom (k : ℕ) : b ⬝ᵥ nodes A^k=(∑ i,b i)*g^k := by
      simp only [dotProduct,Pi.pow_apply,con,Finset.sum_mul]
    have e1:=h.hasQuadratureOrder 1 (by decide)
    have e2:=h.hasQuadratureOrder 2 (by decide)
    rw [mom 1,sum] at e1
    rw [mom 2,sum] at e2
    norm_num at e1 e2
    exact one_ne_zero (show (1:K)=0 by linear_combination 3*(2*g+1)*e1-4*e2)
  let bad:=Finset.univ.filter (fun i : Fin s=>nodes A i≠g)
  have non : bad.Nonempty:=by obtain ⟨i,hi⟩:=ex; exact ⟨i,by simp [bad,hi]⟩
  refine ⟨bad.min' non,(Finset.mem_filter.mp (bad.min'_mem non)).2,?_⟩
  intro j lt
  by_contra d
  exact (not_le_of_gt lt) (bad.min'_le j (by simp [bad,d]))

end RKResearch.Certified.Graded
