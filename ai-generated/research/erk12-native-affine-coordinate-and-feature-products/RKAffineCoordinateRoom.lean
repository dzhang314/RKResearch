module

public import RKCert.ReviewedNative.RowAnnihilator
public import Mathlib.LinearAlgebra.Dimension.Constructions

@[expose] public section

/-! # Exact affine coordinate spaces and a quadratic-moment isolation -/
namespace RKResearch.Certified.Graded
open Module Reverse
open scoped BigOperators Classical

noncomputable section
variable {K ι : Type*} [Field K] [Fintype ι]

/-- Affine functions of the prescribed numerical parameter on a finite
physical set. Different indices can have the same parameter. -/
abbrev affineColumns (w : ι → K) : Submodule K (ι → K) :=
  K ∙ (1 : ι → K) ⊔ K ∙ w

omit [Fintype ι] in
theorem mem_affineColumns_iff {w v : ι → K} :
    v∈affineColumns w ↔ ∃ a d : K, ∀ i, v i=a+d*w i := by
  constructor
  · intro h
    obtain ⟨_,g,_,k,e⟩ := Submodule.mem_sup.mp h
    obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp g
    obtain ⟨d,rfl⟩ := Submodule.mem_span_singleton.mp k
    refine ⟨a,d,fun i=>?_⟩
    rw [←e]
    simp
  · rintro ⟨a,d,h⟩
    apply Submodule.mem_sup.mpr
    exact ⟨a • (1 : ι→K),Submodule.smul_mem _ a (Submodule.mem_span_singleton_self _),
      d • w,Submodule.smul_mem _ d (Submodule.mem_span_singleton_self _),
      funext (fun i=>by simpa using (h i).symm)⟩

theorem finrank_affineColumns_le_two (w : ι → K) : finrank K (affineColumns w)≤2 := by
  by_cases h : w∈K ∙ (1 : ι → K)
  · rw [show affineColumns w=K ∙ (1 : ι → K) from
      sup_eq_left.mpr ((Submodule.span_singleton_le_iff_mem _ _).mpr h)]
    by_cases z : (1 : ι → K)=0
    · rw [z,Submodule.span_zero_singleton,finrank_bot]
      decide
    · rw [finrank_span_singleton z]
      decide
  · rw [show affineColumns w=K ∙ (1 : ι → K)⊔K ∙ w from rfl,
      Submodule.finrank_sup_span_singleton h]
    have g : (1 : ι → K)≠0 := by
      intro z
      have eq : w=0 := by
        funext i
        have t : (1:K)=0 := congrFun z i
        exact (one_ne_zero t).elim
      exact h (eq.symm ▸ Submodule.zero_mem _)
    rw [finrank_span_singleton g]

/-- With two genuinely distinct values, constants and the given
parameter span exactly a two-dimensional room. -/
theorem finrank_affineColumns_eq_two {w : ι → K} {i j : ι} (ne : w i≠w j) :
    finrank K (affineColumns w)=2 := by
  have outside : w∉K ∙ (1 : ι → K) := by
    intro m
    obtain ⟨x,e⟩ := Submodule.mem_span_singleton.mp m
    apply ne
    rw [←e]
    simp
  have one : (1 : ι → K)≠0 := fun h=>one_ne_zero (congrFun h i)
  exact (Submodule.finrank_sup_span_singleton outside).trans
    (by rw [finrank_span_singleton one])

/-- A local affine room with at most two phases is already a
coordinate algebra, including genuinely one-phase or empty sets. -/
theorem affineColumns_mul_closed_of_two_values {w : ι → K} (x y : K)
    (cover : ∀ i, w i=x ∨ w i=y) :
    ∀ u∈affineColumns w, ∀ v∈affineColumns w, u*v∈affineColumns w := by
  intro u hu v hv
  obtain ⟨g,a,hu⟩ := mem_affineColumns_iff.mp hu
  obtain ⟨h,d,hv⟩ := mem_affineColumns_iff.mp hv
  apply mem_affineColumns_iff.mpr
  refine ⟨g*h-a*d*x*y,g*d+a*h+a*d*(x+y),fun i=>?_⟩
  rw [Pi.mul_apply,hu,hv]
  rcases cover i with e|e <;> rw [e] <;> ring

/-- If the local affine room is not an algebra it contains three
different physical phase values, and only then its dimension is two. -/
theorem three_values_of_affine_not_mul_closed {w : ι → K}
    (notClosed : ¬(∀ u∈affineColumns w, ∀ v∈affineColumns w, u*v∈affineColumns w)) :
    ∃ i j k : ι, w i≠w j ∧ w i≠w k ∧ w j≠w k := by
  classical
  obtain ⟨i⟩ : Nonempty ι := by
    by_contra dead
    have cover (a : ι) : w a=0 ∨ w a=0 := (dead ⟨a⟩).elim
    exact notClosed (affineColumns_mul_closed_of_two_values 0 0 cover)
  have findJ : ∃ j, w i≠w j := by
    by_contra! same
    exact notClosed (affineColumns_mul_closed_of_two_values (w i) (w i)
      (fun a=>Or.inl (same a).symm))
  obtain ⟨j,ij⟩ := findJ
  have findK : ∃ k, w i≠w k ∧ w j≠w k := by
    by_contra! same
    apply notClosed (affineColumns_mul_closed_of_two_values (w i) (w j) _)
    intro a
    by_cases eq : w i=w a
    · exact Or.inl eq.symm
    · exact Or.inr (same a eq).symm
  obtain ⟨k,ik,jk⟩ := findK
  exact ⟨i,j,k,ij,ik,jk⟩

/-- Quadratic moments isolate a physical singleton whenever the other
physical sites use at most two different parameter values. No sign or
order on the field, and no distinctness of the two other phases, is needed. -/
theorem row_zero_at_of_quadratic_moments {w r : ι → K}
    (m0 : row r (1 : ι → K)=0) (m1 : row r w=0) (m2 : row r (w*w)=0)
    (t : ι) (x y : K) (tx : w t≠x) (ty : w t≠y)
    (cover : ∀ i≠t, w i=x ∨ w i=y) : r t=0 := by
  classical
  let v := w*w-(x+y) • w+(x*y) • (1 : ι → K)
  have eq : v=((w t-x)*(w t-y)) • coordinate t := by
    funext i
    by_cases hi : i=t
    · subst i
      simp only [v,Pi.add_apply,Pi.sub_apply,Pi.mul_apply,Pi.smul_apply,smul_eq_mul,
        Pi.one_apply,mul_one,coordinate,Pi.single_eq_same]
      ring
    · simp only [v,Pi.add_apply,Pi.sub_apply,Pi.mul_apply,Pi.smul_apply,smul_eq_mul,
        Pi.one_apply,mul_one,coordinate,Pi.single_eq_of_ne hi,mul_zero]
      rcases cover i hi with h|h <;> rw [h] <;> ring
  have z : row r v=0 := by
    change row r (w*w-(x+y) • w+(x*y) • (1 : ι → K))=0
    rw [map_add,map_sub,map_smul,map_smul,m0,m1,m2]
    simp
  rw [eq,map_smul,row_coordinate,smul_eq_mul] at z
  exact (mul_eq_zero.mp z).resolve_left (mul_ne_zero (sub_ne_zero.mpr tx) (sub_ne_zero.mpr ty))

#print axioms finrank_affineColumns_le_two
#print axioms finrank_affineColumns_eq_two
#print axioms affineColumns_mul_closed_of_two_values
#print axioms three_values_of_affine_not_mul_closed
#print axioms row_zero_at_of_quadratic_moments

end
end RKResearch.Certified.Graded
