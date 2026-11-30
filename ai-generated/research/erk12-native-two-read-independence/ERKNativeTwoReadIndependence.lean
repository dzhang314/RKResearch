module
public import ERKNativeTwoReadCapacity
import Mathlib.Tactic.Abel

@[expose] public section
namespace RKResearch.Certified.Graded
open Module
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

private theorem belongs_of_nonzero_smul {U : Submodule K V} {a : K} {v : V}
    (nz : a≠0) (h : a • v∈U) : v∈U := by
  have paid := U.smul_mem a⁻¹ h
  rwa [smul_smul,inv_mul_cancel₀ nz,one_smul] at paid

/-- Rank two over a given genuine core is equivalent to both
scalar coefficients vanishing for any relation of the two
actual read features. Valid also when one or both reads vanish. -/
theorem two_read_relative_rank_iff_coefficient_independence
    {E U : Submodule K V} {I W : V}
    (span : E=(U ⊔ K∙I) ⊔ K∙W) :
    2≤finrank K E-finrank K U ↔
      ∀ a b : K,a • I+b • W∈U → a=0 ∧ b=0 := by
  constructor
  · intro two
    have i : I∉U := fun h=>by
      have small := two_vector_capacity_of_scalar_clear span.le h
      omega
    let J : Submodule K V := U ⊔ K∙I
    have w : W∉J := fun h=>by
      have identity : E=J := span.trans
        (sup_eq_left.mpr ((Submodule.span_singleton_le_iff_mem _ _).mpr h))
      have small := finrank_sup_one_vector_le U I
      rw [identity] at two
      change finrank K J≤finrank K U+1 at small
      omega
    intro a b rel
    have b0 : b=0 := by
      by_contra b0
      have lhs : a • I+b • W∈J :=
        (show U≤J from le_sup_left) rel
      have rest : a • I∈J := J.smul_mem a
        ((show K∙I≤J from le_sup_right) (Submodule.mem_span_singleton_self _))
      have e : (a • I+b • W)-a • I=b • W := by abel
      exact w (belongs_of_nonzero_smul b0 (e ▸ J.sub_mem lhs rest))
    have read : a • I∈U := by simpa only [b0,zero_smul,add_zero] using rel
    exact ⟨by by_contra a0; exact i (belongs_of_nonzero_smul a0 read),b0⟩
  · intro independent
    have i : I∉U := fun h=>one_ne_zero (independent 1 0 (by simpa)).1
    have w : W∉U ⊔ K∙I := by
      intro h
      obtain ⟨u,hu,v,hv,eq⟩ := Submodule.mem_sup.mp h
      obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hv
      have recv : (-a) • I+(1:K) • W∈U := by
        rw [←eq,one_smul,neg_smul,show -(a • I)+(u+a • I)=u by abel]
        exact hu
      exact one_ne_zero (independent (-a) 1 recv).2
    rw [span,Submodule.finrank_sup_span_singleton w,Submodule.finrank_sup_span_singleton i]
    omega

#print axioms two_read_relative_rank_iff_coefficient_independence
end RKResearch.Certified.Graded
end
