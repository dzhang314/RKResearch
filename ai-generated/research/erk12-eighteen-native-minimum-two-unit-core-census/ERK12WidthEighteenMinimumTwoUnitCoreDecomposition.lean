module
public import ERK12WidthEighteenMinimumSilentRawCore
public import ERK12WidthEighteenMinimumUnitPairCancellation

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Module
open scoped Matrix Classical
noncomputable section

variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18 → K}

abbrev minimumUnitPairMask (K : Type*) [Field K] (j t : Fin 18) : Fin 18→K :=
  coordinate (K:=K) j+coordinate t

theorem minimum_unit_pair_mask_at {j t i : Fin 18} (different : j≠t) :
    minimumUnitPairMask K j t i=if i=j∨i=t then 1 else 0 := by
  classical
  by_cases ej : i=j
  · subst i
    simp [minimumUnitPairMask,coordinate,different]
  · by_cases et : i=t
    · subst i
      simp [minimumUnitPairMask,coordinate,Ne.symm different]
    · simp [minimumUnitPairMask,coordinate,ej,et,Ne.symm ej,Ne.symm et]

/-- The literal core has no hidden nonuniform living component on
exactly two genuine unit peers. This proof keeps every raw and
living coordinate and compares the original paid read at each one. -/
theorem actual_minimum_two_unit_core_coordinate_decomposition
    (strict : ∀ i k,i≤k → A i k=0) (ho : HasOrder 12 A b)
    {t : Fin 18} (last : LastActive b t) (D : MinimumAlignedDelayed A b t)
    (F : MinimumDelayedVisibleGrowth A b t) (two : (minimumLivingUnit A b).card=2)
    {r : ℕ} {U : Submodule K (Fin 18→K)} {w : Fin 18→K}
    (Head : MinimumLiveHead A r U w)
    (quiet : ∀ v∈U,∀ i,quadraticSeed A b i*v i=0) :
    ∃ j : Fin 18, j<t ∧ b j≠0 ∧ nodes A j=1 ∧ minimumLivingUnit A b={t,j} ∧ b t+b j=0 ∧
      (∀ v∈zeroSpace A 6,v t=v j) ∧
      (∀ v∈U,v=scorePad (minimumSilentRawSites A b) v + v t•minimumUnitPairMask K j t) := by
  obtain ⟨j,jt,bj,cj,peers,oppose,same,_⟩ := actual_minimum_visible_two_unit_pair_cancellation ho last D F two
  refine ⟨j,jt,bj,cj,peers,oppose,same,?_⟩
  let S := minimumSilentRawSites A b
  intro v hv
  have pure5 := Head.inside hv
  have pure6 := zeroSpace_mono A (by decide : 5≤6) pure5
  have origin := origin_zeroSpace strict 5 pure5
  funext i
  change v i = scorePad S v i+v t*minimumUnitPairMask K j t i
  rw [score_pad_at,minimum_unit_pair_mask_at (ne_of_lt jt)]
  by_cases raw : b i=0
  · have none : ¬(i=j∨i=t) := by
      rintro (rfl|rfl)
      · exact bj raw
      · exact last.live raw
    rw [ite_eq_right none,mul_zero,add_zero]
    by_cases kept : i∈S
    · rw [ite_eq_left kept]
    · rw [ite_eq_right kept]
      by_cases i0 : i=0
      · rwa [i0]
      · have hn : quadraticSeed A b i≠0 := by
          intro hs
          exact kept ((mem_minimumSilentRawSites i).mpr ⟨i0,raw,hs⟩)
        exact (mul_eq_zero.mp (quiet v hv i)).resolve_left hn
  · have no : i∉S := fun yes=>raw ((mem_minimumSilentRawSites i).mp yes).2.1
    rw [ite_eq_right no,zero_add]
    by_cases atOne : nodes A i=1
    · have there : i∈minimumLivingUnit A b :=
        Finset.mem_filter.mpr ⟨mem_physicalLivingSites.mpr raw,atOne⟩
      rw [peers] at there
      have hits : i=t∨i=j := by simpa using there
      rw [ite_eq_left (hits.elim Or.inr Or.inl),mul_one]
      rcases hits with rfl|rfl
      · rfl
      · exact (same v pure6).symm
    · have none : ¬(i=j∨i=t) := by
        rintro (rfl|rfl)
        · exact atOne cj
        · exact atOne D.terminalUnit
      rw [ite_eq_right none,mul_zero]
      exact F.pure_off_unit pure6 raw atOne

#print axioms actual_minimum_two_unit_core_coordinate_decomposition

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
