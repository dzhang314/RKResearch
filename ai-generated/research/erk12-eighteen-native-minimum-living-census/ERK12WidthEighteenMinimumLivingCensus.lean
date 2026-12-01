module
public import ERK12WidthEighteenMinimumInternalRawCensus
public import ERK12WidthEighteenMinimumOffUnitDistinct
public import ERK12WidthEighteenLivingClockCensus

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Module ERK11BudgetFive ERK12.ProtectedPools
open scoped Matrix
noncomputable section

variable {K : Type*} [Field K]

def minimumLivingOffUnit (A : Matrix (Fin 18) (Fin 18) K) (b : Fin 18→K) : Finset (Fin 18) := by
  classical
  exact (physicalLivingSites b).filter (fun i=>nodes A i≠1)

def minimumLivingUnit (A : Matrix (Fin 18) (Fin 18) K) (b : Fin 18→K) : Finset (Fin 18) := by
  classical
  exact (physicalLivingSites b).filter (fun i=>nodes A i=1)

variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18 → K}

/-- Signed scalar precision detects at least six actual living
nonunit slots. No positivity of the individual weights is used. -/
theorem actual_width_eighteen_living_nonunit_floor (ho : HasOrder 12 A b) :
    6≤(minimumLivingOffUnit A b).card := by
  classical
  let y := reflectedClock A
  let S := minimumLivingOffUnit A b
  have covered : effectiveReflectedScores y b⊆S.image y := by
    intro a ha
    obtain ⟨nz,mass⟩ := mem_effectiveReflectedScores.mp ha
    obtain ⟨i,ci,h⟩ := clockPool_live_witness mass
    have bi := (mul_ne_zero_iff.mp h).2
    have off : nodes A i≠1 := by
      intro eq
      have yi : y i=0 := by simp [y,reflectedClock,eq]
      exact nz (ci.symm.trans yi)
    refine Finset.mem_image.mpr ⟨i,?_,ci⟩
    exact Finset.mem_filter.mpr ⟨mem_physicalLivingSites.mpr bi,off⟩
  exact (actual_reflected_signed_scores ho).trans
    ((Finset.card_le_card covered).trans Finset.card_image_le)

/-- The literal living unit/nonunit census of the actual growing
visible delayed minimum chart. Only the original zero status of
physical origin distinguishes nine from ten total zeros. -/
theorem actual_minimum_delayed_visible_living_census [CharZero K]
    (strict : ∀ i k,i≤k → A i k=0) (ho : HasOrder 12 A b)
    (f6 : WidthPureRank A 6=6)
    {t : Fin 18} (last : LastActive b t)
    (D : MinimumAlignedDelayed A b t) (F : MinimumDelayedVisibleGrowth A b t) :
    Set.InjOn (nodes A) (minimumLivingOffUnit A b : Set (Fin 18)) ∧
    ((b 0=0 ∧ (minimumLivingOffUnit A b).card=6 ∧ (minimumLivingUnit A b).card=2) ∨
      (b 0≠0 ∧
        (((minimumLivingOffUnit A b).card=6 ∧ (minimumLivingUnit A b).card=3) ∨
          ((minimumLivingOffUnit A b).card=7 ∧ (minimumLivingUnit A b).card=2)))) := by
  classical
  let U := minimumLivingUnit A b
  let O := minimumLivingOffUnit A b
  let S := physicalLivingSites b
  let G := physicalZeroSites b
  have off := actual_width_eighteen_living_nonunit_floor ho
  change 6≤O.card at off
  obtain ⟨j,jt,jb,jc⟩ := minimum_delayed_visible_unit_has_peer ho F
  have u2 : 2≤U.card := Finset.one_lt_card.mpr ⟨j,Finset.mem_filter.mpr
    ⟨mem_physicalLivingSites.mpr jb,jc⟩,t,Finset.mem_filter.mpr
    ⟨mem_physicalLivingSites.mpr last.live,D.terminalUnit⟩,jt⟩
  have total : U.card+O.card=S.card :=
    Finset.card_filter_add_card_filter_not (s:=S) (fun i=>nodes A i=1)
  have stageCount : G.card+S.card=18 := physical_zero_live_count b
  have nine : (G.erase 0).card=9 := (actual_minimum_delayed_visible_internal_raw_census strict ho f6 F).1
  refine ⟨?_,?_⟩
  · intro i hi j hj same
    change i∈O at hi
    change j∈O at hj
    obtain ⟨a,c⟩ := Finset.mem_filter.mp hi
    obtain ⟨b,_⟩ := Finset.mem_filter.mp hj
    exact minimum_delayed_distinct_living_off_unit ho D F
      (mem_physicalLivingSites.mp a) (mem_physicalLivingSites.mp b) c same
  · change (b 0=0 ∧ O.card=6 ∧ U.card=2) ∨
      (b 0≠0 ∧ ((O.card=6 ∧ U.card=3) ∨ (O.card=7 ∧ U.card=2)))
    by_cases zero : b 0=0
    · have mem : (0:Fin 18)∈G := mem_physicalZeroSites.mpr zero
      rw [Finset.card_erase_of_mem mem] at nine
      exact Or.inl ⟨zero,by omega,by omega⟩
    · have no : (0:Fin 18)∉G := fun mem=>zero (mem_physicalZeroSites.mp mem)
      rw [Finset.erase_eq_of_notMem no] at nine
      refine Or.inr ⟨zero,?_⟩
      by_cases six : O.card=6
      · exact Or.inl ⟨six,by omega⟩
      · exact Or.inr ⟨by omega,by omega⟩

#print axioms actual_width_eighteen_living_nonunit_floor
#print axioms actual_minimum_delayed_visible_living_census

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
