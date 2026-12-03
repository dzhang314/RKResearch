module

public import RKCert.ReviewedNative.SDIRK8SignedSingleResidual

@[expose] public section
namespace RKResearch.Certified.Graded.RearRead
open ShiftedWords GradedPathHeight GradedPathHeight.Profile
open scoped Matrix BigOperators
variable {K : Type*} [Field K] {s : ℕ}
variable {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K} {g : K}

structure TwoReceivers (A : Matrix (Fin s) (Fin s) K) (g : K) (z u i : Fin s) : Prop where
  feed : edgeMatrix A g u i≠0
  only : ∀j,edgeMatrix A g j i≠0 → j=z ∨ j=u

theorem TwoReceivers.action {z u i} (W : TwoReceivers A g z u i) (dif : z≠u) (v : Fin s→K) :
    reverseStep A g v i=edgeMatrix A g z i*v z+edgeMatrix A g u i*v u := by
  rw [reverseStep_edges]
  calc
    _ = ∑ j ∈ {z,u},edgeMatrix A g j i*v j:=by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro j _ none
      have zero : edgeMatrix A g j i=0:=by
        by_contra hit
        rcases W.only j hit with rfl|rfl
        · exact none (Finset.mem_insert_self _ _)
        · exact none (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      rw [zero,zero_mul]
    _ = _ := by simp [dif]

theorem true_two_receivers {H : ℕ} (D : Profile (edgeMatrix A g) b (H+2)) (all : ∀i,D.active i)
    {z u i} (last : D.Alone (H+2) z) (prev : D.Alone (H+1) u) (level : D.level i=H)
    (walk : Steps (edgeMatrix A g) b 2 i) : TwoReceivers A g z u i := by
  refine ⟨?_,?_⟩
  · obtain ⟨k,edge,tail⟩:=walk
    obtain ⟨ak,ub⟩:=D.steps_bound tail
    have lt:=(D.raises k i ak edge).2
    change D.level k+1≤H+2 at ub
    rw [level] at lt
    rw [prev.2.2 k ak (by omega)] at edge
    exact edge
  · intro j hit
    have lt:=(D.raises j i (all j) hit).2
    have ub:=D.bound j (all j)
    by_cases eq : D.level j=H+2
    · exact Or.inl (last.2.2 j (all j) eq)
    · exact Or.inr (prev.2.2 j (all j) (by omega))

end RKResearch.Certified.Graded.RearRead
