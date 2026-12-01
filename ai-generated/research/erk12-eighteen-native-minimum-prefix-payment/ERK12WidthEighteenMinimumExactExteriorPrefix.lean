module
public import ERK12WidthEighteenMinimumEightPrefixRows

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse LiveCore
open scoped Matrix Classical
noncomputable section

variable {A : Matrix (Fin 18) (Fin 18) ℝ} {b : Fin 18→ℝ}

/-- The actual bank sources are exactly the three true preterminal
core supports. Forward prefix reasoning may therefore use the eight
listed exterior reads in both directions, not merely as a subset. -/
theorem minimum_placed_source_actual_live
    {t : Fin 18} (last : LastActive b t) (P : MinimumProtectedAligned A b t)
    {U : Submodule ℝ (Fin 18→ℝ)} (M : MinimumThreeUnitPlacedMasks A b t U) :
    ∀ i∈M.bank.sources,live U i := by
  let S := minimumSilentRawSites A b
  let H := if M.hasPair then insert M.peer S else S
  have peerL : M.peer∈minimumLivingUnit A b := by rw [M.peers]; simp
  have peerRaw : M.peer∉S := fun q=>((minimum_mem_living_unit M.peer).mp peerL).1
    ((mem_minimumSilentRawSites M.peer).mp q).2.1
  have size : H.card=3 := by
    have count := M.count
    change S.card+(if M.hasPair then 1 else 0)=3 at count
    by_cases pair : M.hasPair
    · change (if M.hasPair then insert M.peer S else S).card=3
      rw [ite_eq_left pair,Finset.card_insert_of_notMem peerRaw]
      simpa only [ite_eq_left pair] using count
    · simpa only [H,ite_eq_right pair,add_zero] using count
  have support (i : Fin 18) (iH : i∈H) : live U i ∧ i < Fin.last 17 := by
    have on : i∈S∨(M.hasPair∧i=M.peer) := by
      by_cases pair : M.hasPair
      · simpa [H,pair,or_comm] using iH
      · exact Or.inl (by simpa [H,pair] using iH)
    rcases on with raw|⟨pair,eq⟩
    · have before : i < Fin.last 17 := by
        apply lt_of_le_of_ne (Fin.le_last i)
        intro atLast
        have s : i=t := atLast.trans P.lastPhysical.symm
        exact last.live (s ▸ ((mem_minimumSilentRawSites i).mp raw).2.1)
      exact ⟨(M.covered i).mpr (Or.inl raw),before⟩
    · have before : i < Fin.last 17 := by rw [eq,←P.lastPhysical]; exact M.peerBefore
      exact ⟨(M.covered i).mpr (Or.inr ⟨pair,Or.inl eq⟩),before⟩
  have sub : H⊆M.bank.sources := fun i ih=>M.bank.coveredBeforeTerminal i (support i ih).2 (support i ih).1
  have equal : H=M.bank.sources := Finset.eq_of_subset_of_card_le sub (by rw [size,M.bank.card])
  intro i hi
  exact (support i (equal.symm ▸ hi)).1

theorem minimum_eight_prefix_rows_iff
    {t : Fin 18} (last : LastActive b t) (P : MinimumProtectedAligned A b t)
    {U : Submodule ℝ (Fin 18→ℝ)} (M : MinimumThreeUnitPlacedMasks A b t U)
    (i : Fin 18) :
    i∈minimumEightPrefixRows M ↔ i.val < 12 ∧ i≠0 ∧ ¬live U i := by
  refine ⟨(minimum_eight_prefix_rows_actual M).2 i,?_⟩
  rintro ⟨pre,i0,out⟩
  have p : i < (12:Fin 18) := pre
  exact Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨i0,Finset.mem_Iio.mpr p⟩,
    fun hi=>out (minimum_placed_source_actual_live last P M i hi)⟩

#print axioms minimum_placed_source_actual_live
#print axioms minimum_eight_prefix_rows_iff

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
