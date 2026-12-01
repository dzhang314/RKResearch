module
public import ERK12WidthEighteenMinimumEightPrefixRows
public import ERK12WidthEighteenMinimumNormalizedLateUnit
import Mathlib.Tactic.NormNum

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Module Polynomial LiveCore ERK11BudgetFive CardinalPair RKCert.Endpoint
open scoped Matrix Classical
noncomputable section

variable {A : Matrix (Fin 18) (Fin 18) ℝ} {b : Fin 18→ℝ}

/-- Physical independence in the actual eight chosen exterior
prefix rows: a zero-clock row has a live head; repeated clocks
are nonzero and carry two distinct actual head amplitudes.
This is proved before invoking a coprime or Q-zero flag. -/
theorem actual_minimum_prefix_exterior_reads
    (strict : ∀ i k,i ≤ k→A i k=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=6)
    {t : Fin 18} (last : LastActive b t) (D : MinimumAlignedDelayed A b t)
    (F : MinimumDelayedVisibleGrowth A b t) (prot : MinimumProtectedAligned A b t)
    {U : Submodule ℝ (Fin 18→ℝ)} {w : Fin 18→ℝ} (Head : MinimumLiveHead A 2 U w)
    (w4 : w∈zeroSpace A 4) (quiet : ∀ u∈U,∀ i,quadraticSeed A b i*u i=0)
    (M : MinimumThreeUnitPlacedMasks A b t U)
    {T g : Fin 18→ℝ} (marker : MinimumLateUnitMarker A b T)
    {Q : ℝ[X]} (gU : g∈U) (rel : MinimumLateUnitRelation A T g w Q) :
    let R := minimumEightPrefixRows M
    (∀ i∈R,nodes A i=0→w i≠0) ∧
    (∀ i∈R,∀ j∈R,i≠j→nodes A i=nodes A j→nodes A i≠0 ∧ w i≠w j) := by
  dsimp only
  let R := minimumEightPrefixRows M
  have three : (minimumLivingUnit A b).card=3 := by
    rw [M.peers]
    simp [M.distinct,ne_of_lt M.peerBefore,ne_of_lt M.otherBefore]
  obtain ⟨_,oIn,_,livingInj⟩ := actual_minimum_three_unit_six_offunit_sites strict ho f6 last D F three
  have c0 := minimum_strict_origin_clock_zero strict
  have ex := (minimum_eight_prefix_rows_actual M).2
  have w5 := zeroSpace_mono A (by decide : 4 ≤ 5) w4
  have w6 := zeroSpace_mono A (by decide : 4 ≤ 6) w4
  have rawH (i : Fin 18) (iR : i∈R) (bi : b i=0) : minimumInternalH A b i≠0 := by
    obtain ⟨_,nonzero,exterior⟩ := ex i iR
    refine minimum_internal_h_of_actual_raw nonzero bi ?_
    intro silent
    exact exterior ((M.covered i).mpr (Or.inl ((mem_minimumSilentRawSites i).mpr ⟨nonzero,bi,silent⟩)))
  have rawHead (i : Fin 18) (iR : i∈R) (bi : b i=0) : w i≠0 :=
    actual_minimum_head_nonzero_on_internal_raw_active strict ho f6 F Head quiet (rawH i iR bi)
  have raw0 (i : Fin 18) (iR : i∈R) (ci : nodes A i=0) : b i=0 := by
    by_contra bi
    have off : nodes A i≠1 := by rw [ci]; exact zero_ne_one
    exact (ex i iR).2.1 (livingInj ((minimum_mem_living_off_unit i).mpr ⟨bi,off⟩) oIn (ci.trans c0.symm))
  have noT (i : Fin 18) (iR : i∈R) : i≠t := by
    intro e
    have before := (ex i iR).1
    rw [e,prot.lastPhysical] at before
    exact (by decide : ¬(Fin.last 17).val < 12) before
  have ordinaryUnitForbidden (pair : M.hasPair) {i : Fin 18} (iR : i∈R)
      (bi : b i≠0) (ci : nodes A i=1) : False := by
    have here := (minimum_mem_living_unit i).mpr ⟨bi,ci⟩
    rw [M.peers] at here
    simp only [Finset.mem_insert,Finset.mem_singleton] at here
    have k : i=M.other := by
      rcases here with first|second|last
      · exact ((ex i iR).2.2 ((M.covered i).mpr (Or.inr ⟨pair,Or.inl first⟩))).elim
      · exact second
      · exact (noT i iR last).elim
    have headZero : w i=0 := k.symm ▸ (M.pairRead pair w w6).2
    have e := congrFun rel i
    change unitSixModel A i=(T+g+weightedEval (nodes A) w Q) i at e
    rw [Pi.add_apply,Pi.add_apply,marker.originalLate i (ex i iR).1,
      val_eq_zero_of_not_live (ex i iR).2.2 gU,weightedEval_apply,headZero,mul_zero,
      add_zero,zero_add,unitSixModel_at,ci] at e
    norm_num at e
  have noRepeatedUnit (i : Fin 18) (iR : i∈R) (j : Fin 18) (jR : j∈R)
      (neq : i≠j) (ci : nodes A i=1) (cj : nodes A j=1) : False := by
    by_cases pair : M.hasPair
    · have bi : b i=0 := by
        by_contra alive
        exact ordinaryUnitForbidden pair iR alive ci
      have bj : b j=0 := by
        by_contra alive
        exact ordinaryUnitForbidden pair jR alive cj
      exact neq (actual_minimum_quiet_raw_active_distinct strict ho F Head quiet
        (rawH i iR bi) (rawH j jR bj) (ci.trans cj.symm))
    · have coreRaw : U ≤ ghostSpace b := by
        rw [M.form,ite_eq_right pair,sup_bot_eq]
        exact minimum_silent_raw_score_space_le_ghost
      have bi : b i≠0 := fun raw=>actual_minimum_raw_core_raw_active_nonunit strict ho f6 last D F
        Head coreRaw quiet (rawH i iR raw) ci
      have bj : b j≠0 := fun raw=>actual_minimum_raw_core_raw_active_nonunit strict ho f6 last D F
        Head coreRaw quiet (rawH j jR raw) cj
      have wt := actual_minimum_raw_core_terminal_head_nonzero last F Head coreRaw
      obtain ⟨k,kt,bk,ck,_,later⟩ := actual_minimum_late_unit_marker_has_living_peer D F last w5 wt marker
      have ik : i≠k := fun same=>by have e:=(ex i iR).1; rw [same] at e; omega
      have jk : j≠k := fun same=>by have e:=(ex j jR).1; rw [same] at e; omega
      let V : Finset (Fin 18) := {i,j,k,t}
      have V4 : V.card=4 := by simp [V,neq,ik,jk,kt,noT i iR,noT j jR]
      have sub : V⊆minimumLivingUnit A b := by
        intro z hz
        change z∈({i,j,k,t}:Finset (Fin 18)) at hz
        simp only [Finset.mem_insert,Finset.mem_singleton] at hz
        rcases hz with rfl|rfl|rfl|rfl
        · exact (minimum_mem_living_unit _).mpr ⟨bi,ci⟩
        · exact (minimum_mem_living_unit _).mpr ⟨bj,cj⟩
        · exact (minimum_mem_living_unit _).mpr ⟨bk,ck⟩
        · exact (minimum_mem_living_unit _).mpr ⟨last.live,D.terminalUnit⟩
      have size := Finset.card_le_card sub
      rw [V4,three] at size
      omega
  refine ⟨fun i iR ci=>rawHead i iR (raw0 i iR ci),?_⟩
  intro i iR j jR diff same
  have nonzero : nodes A i≠0 := by
    intro ci
    exact diff (actual_minimum_quiet_raw_active_distinct strict ho F Head quiet
      (rawH i iR (raw0 i iR ci)) (rawH j jR (raw0 j jR (same.symm.trans ci))) same)
  have noUnit : nodes A i≠1 := fun e=>noRepeatedUnit i iR j jR diff e (same.symm.trans e)
  have nj : nodes A j≠1 := fun e=>noUnit (same.trans e)
  refine ⟨nonzero,?_⟩
  by_cases bi : b i=0
  · by_cases bj : b j=0
    · exact (diff (actual_minimum_quiet_raw_active_distinct strict ho F Head quiet (rawH i iR bi)
        (rawH j jR bj) same)).elim
    · rw [F.pure_off_unit w6 bj nj]
      exact rawHead i iR bi
  · by_cases bj : b j=0
    · rw [F.pure_off_unit w6 bi noUnit]
      exact Ne.symm (rawHead j jR bj)
    · exact (diff (livingInj ((minimum_mem_living_off_unit i).mpr ⟨bi,noUnit⟩)
        ((minimum_mem_living_off_unit j).mpr ⟨bj,nj⟩) same)).elim

#print axioms actual_minimum_prefix_exterior_reads

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
