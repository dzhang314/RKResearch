module
public import Mathlib.Data.Finset.Card

@[expose] public section
namespace RKCert.Endpoint
variable {K : Type*} [DecidableEq K]

/-- Exact finite chronology once both neighboring events are
known to be genuine openings. No scalar field proof is used. -/
theorem two_literal_common_openings_free_sets
    (J O0 O1 O2 : Finset K) {a b γ : K}
    (sub1 : O1⊆J) (sub2 : O2⊆J)
    (fresh1 : a∉O0) (fresh2 : b∉O1)
    (step1 : O1=insert a O0) (step2 : O2=insert b O1)
    (one : J \ O1={γ}) :
    b=γ ∧ a≠γ ∧ a∈J ∧ γ∈J ∧ J \ O0={a,γ} ∧ J \ O2=∅ := by
  have before : γ∈J \ O1 := one.symm ▸ Finset.mem_singleton_self _
  obtain ⟨γJ,γNot⟩ := Finset.mem_sdiff.mp before
  have aO : a∈O1 := step1.symm ▸ Finset.mem_insert_self _ _
  have bO : b∈O2 := step2.symm ▸ Finset.mem_insert_self _ _
  have en : b=γ := Finset.mem_singleton.mp (one ▸ Finset.mem_sdiff.mpr ⟨sub2 bO,fresh2⟩)
  have aJ := sub1 aO
  refine ⟨en,fun eq=>γNot (eq ▸ aO),aJ,γJ,?_,?_⟩
  · ext x
    constructor
    · intro h
      obtain ⟨xJ,xN⟩ := Finset.mem_sdiff.mp h
      by_cases u : x=a
      · exact Finset.mem_insert.mpr (Or.inl u)
      · have not1 : x∉O1 := fun g=>(Finset.mem_insert.mp (step1 ▸ g)).elim u xN
        exact Finset.mem_insert_of_mem (one ▸ Finset.mem_sdiff.mpr ⟨xJ,not1⟩)
    · intro h
      rcases Finset.mem_insert.mp h with e|e
      · subst x
        exact Finset.mem_sdiff.mpr ⟨aJ,fresh1⟩
      · obtain rfl := Finset.mem_singleton.mp e
        exact Finset.mem_sdiff.mpr ⟨γJ,fun here=>γNot (step1.symm ▸ Finset.mem_insert_of_mem here)⟩
  · apply Finset.sdiff_eq_empty_iff_subset.mpr
    intro x xJ
    by_cases there : x∈O1
    · exact step2.symm ▸ Finset.mem_insert_of_mem there
    · have xγ := Finset.mem_singleton.mp (one ▸ Finset.mem_sdiff.mpr ⟨xJ,there⟩)
      exact (xγ.trans en.symm).symm ▸ bO

#print axioms two_literal_common_openings_free_sets
end RKCert.Endpoint
end
