module
public import ERK12WidthEighteenMinimumQZeroFiveOpenings
import Mathlib.Tactic.NormNum

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Module Polynomial LiveCore ERK11BudgetFive CardinalPair
open scoped Matrix Classical
noncomputable section

variable {A : Matrix (Fin 18) (Fin 18) ℝ} {b : Fin 18→ℝ}

/-- Every genuine completion at the original prefix occurs after
all five model openings. The earlier receiver and second receiver
are original literal rows with independently paid head amplitudes. -/
theorem actual_minimum_qzero_completion_after_all_openings
    (strict : ∀ i k,i ≤ k→A i k=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=6)
    {t : Fin 18} (last : LastActive b t) (D : MinimumAlignedDelayed A b t)
    (F : MinimumDelayedVisibleGrowth A b t) (P : MinimumProtectedAligned A b t)
    {U : Submodule ℝ (Fin 18→ℝ)} {w : Fin 18→ℝ} (Head : MinimumLiveHead A 2 U w)
    (w4 : w∈zeroSpace A 4) (quiet : ∀u∈U,∀i,quadraticSeed A b i*u i=0)
    (M : MinimumThreeUnitPlacedMasks A b t U)
    {T g : Fin 18→ℝ} (marker : MinimumLateUnitMarker A b T) (gU : g∈U)
    (rel : MinimumLateUnitRelation A T g w (0:ℝ[X]))
    {i j : Fin 18} (ij : i < j) (iR : i∈minimumEightPrefixRows M) (jR : j∈minimumEightPrefixRows M)
    (same : nodes A i=nodes A j) :
    ∀ a : ℝ,originalLobattoClockD a=0 →
      ∃ k∈minimumEightPrefixRows M,k < j ∧ nodes A k=a := by
  have span := (minimum_eight_prefix_rows_actual M).2
  obtain ⟨earlyI,_,outsideI⟩ := span i iR
  obtain ⟨earlyJ,_,outsideJ⟩ := span j jR
  obtain ⟨_,indep⟩ := actual_minimum_prefix_exterior_reads strict ho f6 last D F P Head w4 quiet
    M marker gU rel
  obtain ⟨cn,different⟩ := indep i iR j jR (ne_of_lt ij) same
  have iRoot := (minimum_late_qzero_actual_exterior_prefix marker.originalLate gU rel earlyI outsideI).resolve_left cn
  intro a root
  by_contra! none
  have a0 : a≠0 := by
    intro eq
    rw [eq] at root
    norm_num [originalLobattoClockD] at root
  have unseen (k : Fin 18) (early : k < j) (outside : ¬live U k) : nodes A k≠a := by
    by_cases ko : k=0
    · rw [ko,minimum_strict_origin_clock_zero strict]
      exact Ne.symm a0
    · have key : k.val < 12 := lt_trans (show k.val < j.val from early) earlyJ
      exact none k ((minimum_eight_prefix_rows_iff last P M k).mpr ⟨key,ko,outside⟩) early
  let after : Fin 18 := ⟨j.val+1,by omega⟩
  have pay := minimum_qzero_unseen_cardinal_trace strict (inputStop:=j) (outputStop:=after)
    (by omega) (by exact le_rfl) Head M.bank marker.originalLate gU rel a root unseen
  have jj : j < after := Nat.lt_succ_self _
  exact minimum_qzero_unseen_cardinal_forbids_complete pay root iRoot (ij.trans jj) jj
    outsideI outsideJ rfl same.symm different

/-- The earliest exterior read of any actual model root is
a raw physical row and has a nonzero true head amplitude. -/
theorem actual_minimum_qzero_earliest_opening_raw
    (strict : ∀ i k,i ≤ k→A i k=0)
    {t : Fin 18} (last : LastActive b t) (P : MinimumProtectedAligned A b t)
    (F : MinimumDelayedVisibleGrowth A b t)
    {U : Submodule ℝ (Fin 18→ℝ)} {w : Fin 18→ℝ} (Head : MinimumLiveHead A 2 U w)
    (w4 : w∈zeroSpace A 4)
    (M : MinimumThreeUnitPlacedMasks A b t U)
    {T g : Fin 18→ℝ} (marker : MinimumLateUnitMarker A b T) (gU : g∈U)
    (rel : MinimumLateUnitRelation A T g w (0:ℝ[X]))
    {a : ℝ} (root : originalLobattoClockD a=0)
    (existsPhysical : ∃ i∈minimumEightPrefixRows M,nodes A i=a) :
    ∃ i∈minimumEightPrefixRows M,nodes A i=a ∧ b i=0 ∧ w i≠0 ∧
      ∀ j : Fin 18,j < i→¬live U j→nodes A j≠a := by
  let R := minimumEightPrefixRows M
  let V := R.filter (fun i=>nodes A i=a)
  obtain ⟨j,jR,jc⟩ := existsPhysical
  have nonempty : V.Nonempty := ⟨j,Finset.mem_filter.mpr ⟨jR,jc⟩⟩
  let i := V.min' nonempty
  obtain ⟨iR,ci⟩ := Finset.mem_filter.mp (Finset.min'_mem V nonempty)
  obtain ⟨early,_,outside⟩ := (minimum_eight_prefix_rows_actual M).2 i iR
  have a0 : a≠0 := by
    intro e
    rw [e] at root
    norm_num [originalLobattoClockD] at root
  have a1 : a≠1 := by
    intro e
    rw [e] at root
    norm_num [originalLobattoClockD] at root
  have none (k : Fin 18) (ki : k < i) (ko : ¬live U k) : nodes A k≠a := by
    intro e
    by_cases z : k=0
    · rw [z,minimum_strict_origin_clock_zero strict] at e
      exact a0 e.symm
    have pre : k.val < 12 := lt_trans (show k.val < i.val from ki) early
    have kv : k∈V := Finset.mem_filter.mpr ⟨(minimum_eight_prefix_rows_iff last P M k).mpr ⟨pre,z,ko⟩,e⟩
    exact (not_lt_of_ge (Finset.min'_le V k kv)) ki
  have wn := actual_minimum_qzero_first_opening_head_nonzero strict Head M.bank marker.originalLate gU rel
    early outside (by rwa [ci]) (fun k ki ko=>by rw [ci]; exact none k ki ko)
  have raw : b i=0 := by
    by_contra bi
    have w6 := zeroSpace_mono A (by decide : 4≤6) w4
    exact wn (F.pure_off_unit w6 bi (ci.symm ▸ a1))
  exact ⟨i,iR,ci,raw,wn,none⟩

#print axioms actual_minimum_qzero_completion_after_all_openings
#print axioms actual_minimum_qzero_earliest_opening_raw

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
