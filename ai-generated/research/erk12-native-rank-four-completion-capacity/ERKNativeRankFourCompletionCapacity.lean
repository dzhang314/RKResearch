module
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section
namespace RKResearch.Certified.Graded

open scoped Classical BigOperators

/-- An injective clock label contributes on at most as many
actual fibres as the size of its selected finite label set. -/
theorem finite_injective_label_indicator_le {ι K : Type*} [Fintype ι]
    (c : ι→K) (inj : Function.Injective c) (M : Finset K) :
    (∑ x : ι, if c x∈M then (1:ℕ) else 0)≤M.card := by
  let S : Finset ι := Finset.univ.filter (fun x=>c x∈M)
  have inM : S.image c⊆M := by
    intro a ha
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
    exact (Finset.mem_filter.mp hx).2
  have cap := Finset.card_le_card inM
  rw [Finset.card_image_of_injective _ inj] at cap
  rw [←Finset.sum_filter]
  simpa [S] using cap

/-- Five model labels, one numeric origin and at most one
extra label leave three two-read model fibres when the sum
of actual local debits is at least eleven. -/
theorem rank_four_model_completion_count {ι K : Type*} [Fintype ι] [Zero K]
    (c : ι→K) (inj : Function.Injective c) (d : ι→ℕ)
    (M F : Finset K) (five : M.card=5) (foreign : F.card≤1)
    (lower : 11≤∑ x : ι,d x)
    (cap : ∀ x : ι,d x≤(if c x∈M then 1 else 0)+
      (if c x∈M ∧ 2≤d x then 1 else 0)+
      (if c x=0 then 1 else 0)+(if c x=0 then 1 else 0)+
      (if c x∈F then 1 else 0)) :
    3≤(Finset.univ.filter (fun x=>c x∈M ∧ 2≤d x)).card := by
  have m := finite_injective_label_indicator_le c inj M
  have f := finite_injective_label_indicator_le c inj F
  have o : (∑ x : ι,if c x=0 then (1:ℕ) else 0)≤1 := by
    simpa using finite_injective_label_indicator_le c inj ({0}:Finset K)
  have atMost := Finset.sum_le_sum (s:=(Finset.univ:Finset ι)) (fun x _=>cap x)
  have sumComplete : (∑ x : ι,if c x∈M ∧ 2≤d x then (1:ℕ) else 0)=
      (Finset.univ.filter (fun x=>c x∈M ∧ 2≤d x)).card := by
    rw [←Finset.sum_filter]
    simp
  simp only [Finset.sum_add_distrib,sumComplete] at atMost
  omega

#print axioms rank_four_model_completion_count

end RKResearch.Certified.Graded
end
