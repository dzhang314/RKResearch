module
public import RKCert.ReviewedNative.LocalPrefixReduction

@[expose] public section
namespace RKResearch.Certified.LocalPrefixBasis
open Module
open scoped Classical
noncomputable section

/-- Complete an independent list using only a prescribed spanning set,
without spending stages on vectors already present. -/
theorem extend_with_generators {F V : Type*} [Field F] [AddCommGroup V]
    [Module F V] [Module.Finite F V] {s : ℕ} (v : Fin s → V)
    (hv : LinearIndependent F v) (S : Set V) (hS : Submodule.span F S = ⊤) :
    ∃ (k : ℕ) (w : Fin k → V), s+k=finrank F V ∧ (∀ j,w j∈S) ∧
      LinearIndependent F (Sum.elim v w) ∧
      Submodule.span F (Set.range (Sum.elim v w))=⊤ := by
  classical
  let T := Set.range v ∪ S
  have ht : (⊤ : Submodule F V) ≤ Submodule.span F T := by
    rw [←hS]
    exact Submodule.span_mono Set.subset_union_right
  have hsub : Set.range v ⊆ T := Set.subset_union_left
  let B := Basis.extendLe hv.linearIndepOn_id hsub ht
  let J := ↑(hv.linearIndepOn_id.extend hsub)
  haveI : Finite J := Module.Finite.finite_basis B
  letI : Fintype J := Fintype.ofFinite J
  let P (j : J) : Prop := j.val ∈ Set.range v
  let eOld : Fin s ≃ {j : J // P j} := Equiv.ofBijective
    (fun i => ⟨⟨v i,hv.linearIndepOn_id.subset_extend hsub (Set.mem_range_self i)⟩,Set.mem_range_self i⟩)
    (by
      constructor
      · intro i j hh
        exact hv.injective (congrArg (fun x : {j : J // P j} => x.val.val) hh)
      · intro x
        obtain ⟨i,hi⟩ := x.property
        exact ⟨i,Subtype.ext (Subtype.ext hi)⟩)
  let k := Fintype.card {j : J // ¬ P j}
  let eNew : Fin k ≃ {j : J // ¬P j} := (Fintype.equivFin _).symm
  let e : Fin s ⊕ Fin k ≃ J := (Equiv.sumCongr eOld eNew).trans (Equiv.sumCompl P)
  let w (j : Fin k) := B (e (Sum.inr j))
  refine ⟨k,w,?_,?_,?_,?_⟩
  · rw [finrank_eq_card_basis B,←Fintype.card_congr e,Fintype.card_sum,Fintype.card_fin,Fintype.card_fin]
  · intro j
    have h := Basis.extendLe_subset hv.linearIndepOn_id hsub ht (Set.mem_range_self (e (Sum.inr j)))
    have hn : ¬ P (e (Sum.inr j)) := (eNew j).property
    rw [Basis.extendLe_apply_self] at h
    change B (e (Sum.inr j)) ∈ S
    rw [Basis.extendLe_apply_self]
    exact h.resolve_left hn
  · have he : Sum.elim v w = B ∘ e := by
      funext j
      cases j with
      | inl i =>
        change v i = B (e (Sum.inl i))
        rw [Basis.extendLe_apply_self]
        rfl
      | inr i => rfl
    rw [he]
    exact B.linearIndependent.comp e e.injective
  · have he : Set.range (Sum.elim v w) = Set.range B := by
      have hf : Sum.elim v w = B ∘ e := by
        funext j
        cases j with
        | inl i =>
          change v i = B (e (Sum.inl i))
          rw [Basis.extendLe_apply_self]
          rfl
        | inr i => rfl
      rw [hf,Set.range_comp,Equiv.range_eq_univ,Set.image_univ]
    rw [he,B.span_eq]

end
end RKResearch.Certified.LocalPrefixBasis
