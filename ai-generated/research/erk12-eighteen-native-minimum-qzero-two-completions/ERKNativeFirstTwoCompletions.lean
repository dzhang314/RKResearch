module
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Card

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12

open scoped Classical
noncomputable section

variable {ι K : Type*} [LinearOrder ι] [DecidableEq K]

/-- A completion is witnessed by an actual earlier index with the same
label. This filter counts later physical positions, not a reordered grid. -/
def completionRows (R : Finset ι) (c : ι→K) : Finset ι :=
  R.filter (fun j=>∃ i∈R,i < j ∧ c i=c j)

theorem mem_completion_rows {R : Finset ι} {c : ι→K} {j : ι} :
    j∈completionRows R c ↔ j∈R ∧ ∃ i∈R,i < j ∧ c i=c j := by
  unfold completionRows
  exact Finset.mem_filter

/-- Exact chronological interface of the first and second completion. -/
structure FirstTwoCompletions (R : Finset ι) (c : ι→K) (a b : ι) : Prop where
  firstMem : a∈completionRows R c
  nextMem : b∈completionRows R c
  ordered : a < b
  different : c a≠c b
  first : ∀ i∈completionRows R c,a ≤ i
  next : ∀ i∈completionRows R c,i≠a → b ≤ i

/-- When one clock has at most two original positions, a numerical
surplus of two positions forces two chronological completions of
distinct labels. No slot is required to open at the first index. -/
theorem first_two_completions_of_surplus
    (R : Finset ι) (c : ι→K) (surplus : (R.image c).card+2 ≤ R.card)
    (noTriple : ∀ i∈R,∀ j∈R,∀ k∈R,i < j → j < k → c i=c j → c j=c k → False) :
    ∃ a b,FirstTwoCompletions R c a b := by
  let C := completionRows R c
  let O := R.filter (fun j=>¬ ∃ i∈R,i < j ∧ c i=c j)
  have inj : Set.InjOn c O := by
    intro i iO j jO same
    have ii : i∈O := iO
    have jj : j∈O := jO
    rcases lt_trichotomy i j with h|h|h
    · exact ((Finset.mem_filter.mp jj).2 ⟨i,(Finset.mem_filter.mp ii).1,h,same⟩).elim
    · exact h
    · exact ((Finset.mem_filter.mp ii).2 ⟨j,(Finset.mem_filter.mp jj).1,h,same.symm⟩).elim
  have openCount : O.card ≤ (R.image c).card := by
    rw [← Finset.card_image_of_injOn inj]
    apply Finset.card_le_card
    exact Finset.image_subset_image (Finset.filter_subset _ _)
  have total : C.card+O.card=R.card := Finset.card_filter_add_card_filter_not (s:=R) _
  have enough : 2 ≤ C.card := by omega
  have cne : C.Nonempty := Finset.card_pos.mp (by omega)
  let a := C.min' cne
  have aC : a∈C := Finset.min'_mem _ _
  have rest : (C.erase a).Nonempty := by
    rw [←Finset.card_pos,Finset.card_erase_of_mem aC]
    omega
  let b := (C.erase a).min' rest
  obtain ⟨ba,bC⟩ := Finset.mem_erase.mp (Finset.min'_mem (C.erase a) rest)
  have first (j : ι) (jC : j∈C) : a ≤ j := Finset.min'_le _ _ jC
  have ab : a < b := lt_of_le_of_ne (first b bC) (Ne.symm ba)
  have difference : c a≠c b := by
    intro same
    obtain ⟨aR,i,iR,ia,e⟩ := mem_completion_rows.mp aC
    exact noTriple i iR a aR b (mem_completion_rows.mp bC).1 ia ab e same
  refine ⟨a,b,aC,bC,ab,difference,first,fun j jC ne=>?_⟩
  exact Finset.min'_le _ _ (Finset.mem_erase.mpr ⟨ne,jC⟩)

#print axioms first_two_completions_of_surplus

end
end RKResearch.Certified.Graded.ERK12
end
