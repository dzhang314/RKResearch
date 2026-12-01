module
public import ERK12WidthEighteenMinimumPrefixNumeratorFlags
public import ERK12WidthEighteenMinimumVisibleQuarticTerminal
public import ERK12WidthEighteenMinimumExactExteriorPrefix

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Module Polynomial LiveCore ERK11BudgetFive CardinalPair
open scoped Matrix Classical
noncomputable section

variable {A : Matrix (Fin 18) (Fin 18) ℝ} {b : Fin 18→ℝ}

/-- A true late living unit donor and the true terminal leave room
for at most four nonorigin off-unit living rows in the last six.
Thus the literal exterior bank already has a genuine living
zero-head fixed D-root, without assuming any shape of the numerator. -/
theorem actual_minimum_early_living_fixed_root
    (strict : ∀ i j,i≤j→A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=6)
    {t : Fin 18} (last : LastActive b t) (D : MinimumAlignedDelayed A b t)
    (F : MinimumDelayedVisibleGrowth A b t) (prot : MinimumProtectedAligned A b t)
    {U : Submodule ℝ (Fin 18→ℝ)} {w : Fin 18→ℝ} (Head : MinimumLiveHead A 2 U w)
    (inside : U≤zeroSpace A 4) (w4 : w∈zeroSpace A 4)
    (M : MinimumThreeUnitPlacedMasks A b t U)
    {T g : Fin 18→ℝ} (marker : MinimumLateUnitMarker A b T) (gU : g∈U)
    {Q : ℝ[X]} (rel : MinimumLateUnitRelation A T g w Q) :
    ∃ i∈minimumEightPrefixRows M,b i≠0 ∧ w i=0 ∧ originalLobattoClockD (nodes A i)=0 := by
  have three : (minimumLivingUnit A b).card=3 := by
    rw [M.peers]
    simp [M.distinct,ne_of_lt M.peerBefore,ne_of_lt M.otherBefore]
  obtain ⟨_,originLive,six,inj⟩ := actual_minimum_three_unit_six_offunit_sites strict ho f6 last D F three
  obtain ⟨u,u4,ut⟩ := actual_minimum_visible_quartic_has_terminal_read F Head inside w4
  have u5 := zeroSpace_mono A (by decide : 4≤5) u4
  obtain ⟨j,jt,jb,j1,_,jLate⟩ := actual_minimum_late_unit_marker_has_living_peer D F last u5 ut marker
  let L : Finset (Fin 18) := Finset.Ici 12
  have L6 : L.card=6 := by decide
  have jL : j∈L := Finset.mem_Ici.mpr (show (12:Fin 18) ≤ j from jLate)
  have tL : t∈L := by
    rw [prot.lastPhysical]
    decide
  let S := (minimumLivingOffUnit A b).erase 0
  have five : S.card=5 := by rw [show S=(minimumLivingOffUnit A b).erase 0 from rfl,
    Finset.card_erase_of_mem originLive,six]
  have seen : ∃ i∈S,i.val < 12 := by
    by_contra! none
    have sub : S ⊆ (L.erase t).erase j := by
      intro i iS
      have io := (Finset.mem_erase.mp iS).2
      have off := ((minimum_mem_living_off_unit i).mp io).2
      have neT : i≠t := fun h=>off (by rw [h,D.terminalUnit])
      have neJ : i≠j := fun h=>off (by rw [h,j1])
      have iL : i∈L := Finset.mem_Ici.mpr (show (12:Fin 18) ≤ i from none i iS)
      exact Finset.mem_erase.mpr ⟨neJ,Finset.mem_erase.mpr ⟨neT,iL⟩⟩
    have cap := Finset.card_le_card sub
    rw [five,Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨jt,jL⟩),
      Finset.card_erase_of_mem tL,L6] at cap
    omega
  obtain ⟨i,iS,early⟩ := seen
  obtain ⟨i0,iOff⟩ := Finset.mem_erase.mp iS
  obtain ⟨bi,c1⟩ := (minimum_mem_living_off_unit i).mp iOff
  have c0 : nodes A i≠0 := fun e=>i0 (inj iOff originLive
    (e.trans (minimum_strict_origin_clock_zero strict).symm))
  have out : ¬live U i := by
    intro active
    rcases (M.covered i).mp active with raw|⟨pair,position⟩
    · exact bi ((mem_minimumSilentRawSites i).mp raw).2.1
    · have peerLive : M.peer∈minimumLivingUnit A b := by rw [M.peers]; simp
      have p1 := ((minimum_mem_living_unit M.peer).mp peerLive).2
      exact position.elim (fun h=>c1 (by rw [h,p1])) (fun h=>c1 (by rw [h,D.terminalUnit]))
  have iR := (minimum_eight_prefix_rows_iff last prot M i).mpr ⟨early,i0,out⟩
  have wi := F.pure_off_unit (zeroSpace_mono A (by decide : 4≤6) w4) bi c1
  have e := minimum_actual_prefix_numerator_relation marker.originalLate gU rel early out
  rw [wi,mul_zero] at e
  exact ⟨i,iR,bi,wi,(mul_eq_zero.mp e).resolve_left c0⟩

#print axioms actual_minimum_early_living_fixed_root

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
