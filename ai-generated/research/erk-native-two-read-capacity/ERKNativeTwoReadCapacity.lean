module
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Abel

@[expose] public section
namespace RKResearch.Certified.Graded

open Module
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

theorem finrank_sup_one_vector_le (U : Submodule K V) (v : V) :
    finrank K (U ⊔ K ∙ v : Submodule K V) ≤ finrank K U+1 := by
  by_cases hv : v∈U
  · rw [sup_eq_left.mpr ((Submodule.span_singleton_le_iff_mem _ _).mpr hv)]
    omega
  · rw [Submodule.finrank_sup_span_singleton hv]

theorem two_vector_capacity {U E : Submodule K V} {I W : V}
    (only : E≤(U ⊔ K ∙ I) ⊔ K ∙ W) :
    finrank K E-finrank K U≤2 := by
  have cap := Submodule.finrank_mono only
  have left := finrank_sup_one_vector_le U I
  have right := finrank_sup_one_vector_le (U ⊔ K ∙ I) W
  omega

theorem two_vector_capacity_of_head_clear {U E : Submodule K V} {I W : V}
    (only : E≤(U ⊔ K ∙ I) ⊔ K ∙ W) (clear : W∈U) :
    finrank K E-finrank K U≤1 := by
  have e : (U ⊔ K ∙ I) ⊔ K ∙ W=U ⊔ K ∙ I :=
    sup_eq_left.mpr ((Submodule.span_singleton_le_iff_mem _ _).mpr ((show U≤U ⊔ K ∙ I from le_sup_left) clear))
  rw [e] at only
  have cap := Submodule.finrank_mono only
  have one := finrank_sup_one_vector_le U I
  omega

theorem two_vector_capacity_of_scalar_clear {U E : Submodule K V} {I W : V}
    (only : E≤(U ⊔ K ∙ I) ⊔ K ∙ W) (clear : I∈U) :
    finrank K E-finrank K U≤1 := by
  rw [sup_eq_left.mpr ((Submodule.span_singleton_le_iff_mem _ _).mpr clear)] at only
  have cap := Submodule.finrank_mono only
  have one := finrank_sup_one_vector_le U W
  omega

theorem two_vector_capacity_of_both_clear {U E : Submodule K V} {I W : V}
    (only : E≤(U ⊔ K ∙ I) ⊔ K ∙ W) (clearI : I∈U) (clearW : W∈U) :
    finrank K E-finrank K U=0 := by
  have inc := only.trans (sup_le (sup_le le_rfl
    ((Submodule.span_singleton_le_iff_mem _ _).mpr clearI))
    ((Submodule.span_singleton_le_iff_mem _ _).mpr clearW))
  exact Nat.sub_eq_zero_of_le (Submodule.finrank_mono inc)

/-- A nonzero scalar coefficient in a physical shadow relation moves
its scalar line into the old core plus the single physical head line. -/
theorem two_vector_capacity_of_scalar_relation {U E : Submodule K V} {I W v : V} {a b : K}
    (only : E≤(U ⊔ K ∙ I) ⊔ K ∙ W) (mem : v∈U) (nz : a≠0)
    (rel : a • I=v+b • W) :
    finrank K E-finrank K U≤1 := by
  let B := U ⊔ K ∙ W
  have head : W∈B := (show K ∙ W≤B from le_sup_right) (Submodule.mem_span_singleton_self W)
  have sum : v+b • W∈B := B.add_mem ((show U≤B from le_sup_left) mem) (B.smul_mem b head)
  have div := B.smul_mem a⁻¹ sum
  rw [←rel,smul_smul,inv_mul_cancel₀ nz,one_smul] at div
  have inc : E≤B := only.trans
    (sup_le (sup_le le_sup_left ((Submodule.span_singleton_le_iff_mem _ _).mpr div)) le_sup_right)
  have cap := Submodule.finrank_mono inc
  have one := finrank_sup_one_vector_le U W
  change finrank K E-finrank K U≤1
  change finrank K E≤finrank K (U ⊔ K ∙ W : Submodule K V) at cap
  omega

theorem head_clear_of_paid_relation {U : Submodule K V} {I W v : V} {a b : K}
    (mem : v∈U) (paid : a • I∈U) (lead : b≠0)
    (rel : a • I=v+b • W) : W∈U := by
  have sub : a • I-v∈U := U.sub_mem paid mem
  rw [rel,show v+b • W-v=b • W by abel] at sub
  have take := U.smul_mem b⁻¹ sub
  rwa [smul_smul,inv_mul_cancel₀ lead,one_smul] at take

theorem scalar_clear_of_paid_zero_head {U : Submodule K V} {I v : V} {a : K}
    (mem : v∈U) (nz : a≠0) (rel : a • I=v) : I∈U := by
  have take := U.smul_mem a⁻¹ mem
  rwa [←rel,smul_smul,inv_mul_cancel₀ nz,one_smul] at take

#print axioms two_vector_capacity
#print axioms two_vector_capacity_of_scalar_relation
#print axioms head_clear_of_paid_relation
#print axioms scalar_clear_of_paid_zero_head

end RKResearch.Certified.Graded
end
