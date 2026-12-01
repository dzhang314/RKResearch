module
public import ERKNativeFirstTwoCompletions

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12

open scoped Classical
noncomputable section

variable {ι K : Type*} [LinearOrder ι] [DecidableEq K]

/-- Split physical rows into first occurrences and later repeats.
Each first occurrence represents exactly one literal clock label. -/
theorem literal_distinct_plus_completions_eq_rows (R : Finset ι) (c : ι→K) :
    (R.image c).card+(completionRows R c).card=R.card := by
  let O := R.filter (fun j=>¬∃ i∈R,i < j ∧ c i=c j)
  have injective : Set.InjOn c O := by
    intro i iO j jO same
    obtain ⟨iR,ix⟩ := Finset.mem_filter.mp (show i∈O from iO)
    obtain ⟨jR,jx⟩ := Finset.mem_filter.mp (show j∈O from jO)
    rcases lt_trichotomy i j with lt|eq|gt
    · exact (jx ⟨i,iR,lt,same⟩).elim
    · exact eq
    · exact (ix ⟨j,jR,gt,same.symm⟩).elim
  have same : O.image c=R.image c := by
    apply Finset.Subset.antisymm
    · exact Finset.image_subset_image (Finset.filter_subset _ _)
    · intro x has
      obtain ⟨j,jR,eq⟩ := Finset.mem_image.mp has
      let S := R.filter (fun i=>c i=x)
      have nz : S.Nonempty := ⟨j,Finset.mem_filter.mpr ⟨jR,eq⟩⟩
      let i := S.min' nz
      obtain ⟨iR,ic⟩ := Finset.mem_filter.mp (Finset.min'_mem S nz)
      have early : i∈O := by
        refine Finset.mem_filter.mpr ⟨iR,?_⟩
        rintro ⟨k,kR,ki,kc⟩
        exact (not_lt_of_ge (Finset.min'_le S k (Finset.mem_filter.mpr ⟨kR,kc.trans ic⟩))) ki
      exact Finset.mem_image.mpr ⟨i,early,ic⟩
  have rows : (completionRows R c).card+O.card=R.card :=
    Finset.card_filter_add_card_filter_not (s:=R) _
  rw [←same,Finset.card_image_of_injOn injective,add_comm]
  exact rows

/-- If a physical clock can carry at most two rows, each completion
is the last occurrence of a different clock. -/
theorem completion_clock_inj_of_no_three (R : Finset ι) (c : ι→K)
    (noThree : ∀ i∈R,∀ j∈R,∀ k∈R,i < j → j < k → c i=c j → c j=c k → False) :
    Set.InjOn c (completionRows R c) := by
  have impossible (i j : ι) (iC : i∈completionRows R c) (jC : j∈completionRows R c)
      (lt : i < j) (eq : c i=c j) : False := by
    obtain ⟨iR,k,kR,ki,kc⟩ := mem_completion_rows.mp iC
    exact noThree k kR i iR j (mem_completion_rows.mp jC).1 ki lt kc eq
  intro i iC j jC eq
  rcases lt_trichotomy i j with lt|same|gt
  · exact (impossible i j iC jC lt eq).elim
  · exact same
  · exact (impossible j i jC iC gt eq.symm).elim

#print axioms literal_distinct_plus_completions_eq_rows
#print axioms completion_clock_inj_of_no_three

end
end RKResearch.Certified.Graded.ERK12
end
