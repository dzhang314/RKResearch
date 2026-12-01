module
public import ERK12WidthEighteenMinimumThreeUnitPlacedMasks
public import ERK12WidthEighteenMinimumLateUnitMarkerLeaves
import Mathlib.Order.Interval.Finset.Fin

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Module LiveCore ERK11BudgetFive
open scoped Matrix Classical BigOperators
noncomputable section

variable {A : Matrix (Fin 18) (Fin 18) ℝ} {b : Fin 18→ℝ}

/-- At the literal twelve-row prefix, remove exactly the three
original tentative mask sources and the physical origin. The
eight selected rows are all exterior; no numerical ordering
or logical event claim is implicit in the count. -/
def minimumEightPrefixRows {t : Fin 18} {U : Submodule ℝ (Fin 18→ℝ)}
    (M : MinimumThreeUnitPlacedMasks A b t U) : Finset (Fin 18) :=
  ((Finset.Iio (12:Fin 18)).erase 0)\M.bank.sources

theorem minimum_eight_prefix_rows_actual {t : Fin 18} {U : Submodule ℝ (Fin 18→ℝ)}
    (M : MinimumThreeUnitPlacedMasks A b t U) :
    (minimumEightPrefixRows M).card=8 ∧ ∀ i∈minimumEightPrefixRows M,
      i.val < 12 ∧ i≠0 ∧ ¬live U i := by
  let R := (Finset.Iio (12:Fin 18)).erase 0
  have src : M.bank.sources⊆R := by
    intro i hi
    obtain ⟨lower,upper⟩ := M.early i hi
    apply Finset.mem_erase.mpr
    refine ⟨fun eq=>?_,Finset.mem_Iio.mpr ?_⟩
    · rw [eq] at lower
      exact (by decide : ¬ 1≤(0:Fin 18).val) lower
    · change i.val < 12
      omega
  have rCard : R.card=11 := by
    change ((Finset.Iio (12:Fin 18)).erase 0).card=11
    rw [Finset.card_erase_of_mem (Finset.mem_Iio.mpr (by decide : (0:Fin 18) < 12)),Fin.card_Iio]
    decide
  refine ⟨?_,?_⟩
  · change (R\M.bank.sources).card=8
    rw [Finset.card_sdiff_of_subset src,rCard,M.bank.card]
  · intro i hi
    obtain ⟨right,out⟩ := Finset.mem_sdiff.mp hi
    obtain ⟨i0,pre⟩ := Finset.mem_erase.mp right
    have typed : i < (12:Fin 18) := Finset.mem_Iio.mp pre
    have early : i.val < 12 := typed
    have preT : i<Fin.last 17 := by change i.val < 17; omega
    exact ⟨early,i0,fun live=>out (M.bank.coveredBeforeTerminal i preT live)⟩

/-- A nonzero mass of an original unit-supported E6 marker
cannot be supplied solely by the physical terminal. Its paid
weighted quintic test forces a genuine late nonterminal living
unit peer. -/
theorem actual_minimum_late_unit_marker_has_living_peer
    {t : Fin 18} (D : MinimumAlignedDelayed A b t) (F : MinimumDelayedVisibleGrowth A b t)
    (last : LastActive b t) {u : Fin 18→ℝ} (u5 : u∈zeroSpace A 5) (ut : u t≠0)
    {T : Fin 18→ℝ} (marker : MinimumLateUnitMarker A b T) :
    ∃ i : Fin 18,i≠t ∧ b i≠0 ∧ nodes A i=1 ∧ T i≠0 ∧ 12 ≤ i.val := by
  by_contra! none
  have zero (i : Fin 18) (ne : i≠t) : b i*T i=0 := by
    by_cases bi : b i=0
    · rw [bi,zero_mul]
    · by_cases ci : nodes A i=1
      · by_cases early : i.val < 12
        · rw [marker.originalLate i early,mul_zero]
        · have z : T i=0 := by
            by_contra nz
            exact early (none i ne bi ci nz)
          rw [z,mul_zero]
      · rw [marker.onlyUnit i ci,mul_zero]
  have lambda : diag b u∈annih (treeSpace A 6) := by
    rw [F.annihSplit]
    exact (show (zeroSpace A 5).map (diag b)≤_ from le_sup_right) (Submodule.mem_map_of_mem u5)
  have paid := mem_annih.mp lambda _ marker.actualSix
  simp only [row_apply,dotProduct,diag_apply] at paid
  rw [Finset.sum_eq_single t] at paid
  · have tzero := (mul_eq_zero.mp paid).resolve_left (mul_ne_zero last.live ut)
    have bMass : row b T=b t*T t := by
      simp only [row_apply,dotProduct]
      apply Finset.sum_eq_single t
      · intro i _ other
        exact zero i other
      · simp
    exact marker.mass (by rw [bMass,tzero,mul_zero])
  · intro i _ ne
    rw [mul_right_comm,zero i ne,zero_mul]
  · simp

#print axioms minimum_eight_prefix_rows_actual
#print axioms actual_minimum_late_unit_marker_has_living_peer

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
