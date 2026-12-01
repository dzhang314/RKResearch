module
public import ERK12WidthEighteenMinimumQZeroOpeningChronology
public import ERKNativeFirstTwoCompletions
import Mathlib.Tactic.NormNum

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Module Polynomial LiveCore ERK11BudgetFive CardinalPair LobattoIntervals
open scoped Matrix Classical
noncomputable section

variable {A : Matrix (Fin 18) (Fin 18) ℝ} {b : Fin 18→ℝ}

/-- The first two completed fixed labels genuinely occur among
the eight original exterior rows. A D-root cannot receive a third
row: two raw rows would violate active raw clock injectivity and
two living rows would have equal (zero) head. -/
theorem actual_real_minimum_qzero_first_two_completions
    (strict : ∀ i k,i≤k→A i k=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=6)
    {t : Fin 18} (last : LastActive b t) (D : MinimumAlignedDelayed A b t)
    (F : MinimumDelayedVisibleGrowth A b t) (prot : MinimumProtectedAligned A b t)
    {U : Submodule ℝ (Fin 18→ℝ)} {w : Fin 18→ℝ} (Head : MinimumLiveHead A 2 U w)
    (w4 : w∈zeroSpace A 4) (quiet : ∀ u∈U,∀ i,quadraticSeed A b i*u i=0)
    (M : MinimumThreeUnitPlacedMasks A b t U)
    {T g : Fin 18→ℝ} (marker : MinimumLateUnitMarker A b T) (gU : g∈U)
    (rel : MinimumLateUnitRelation A T g w (0:ℝ[X])) :
    ∃ i j,FirstTwoCompletions (minimumEightPrefixRows M) (nodes A) i j ∧
      originalLobattoClockD (nodes A i)=0 ∧ originalLobattoClockD (nodes A j)=0 := by
  let c := nodes A
  let R := minimumEightPrefixRows M
  obtain ⟨eight,ex⟩ := minimum_eight_prefix_rows_actual M
  obtain ⟨_,indep⟩ := actual_minimum_prefix_exterior_reads strict ho f6 last D F prot Head w4 quiet
    M marker gU rel
  have model (i : Fin 18) (iR : i∈R) : c i=0 ∨ originalLobattoClockD (c i)=0 :=
    minimum_late_qzero_actual_exterior_prefix marker.originalLate gU rel (ex i iR).1 (ex i iR).2.2
  have rawH (i : Fin 18) (iR : i∈R) (bi : b i=0) : minimumInternalH A b i≠0 := by
    obtain ⟨_,ix,off⟩ := ex i iR
    refine minimum_internal_h_of_actual_raw ix bi ?_
    intro silent
    exact off ((M.covered i).mpr (Or.inl ((mem_minimumSilentRawSites i).mpr ⟨ix,bi,silent⟩)))
  have offUnit (i : Fin 18) (iR : i∈R) : c i≠1 := by
    intro e
    rcases model i iR with z|f
    · exact zero_ne_one (z.symm.trans e)
    · rw [e] at f
      norm_num [originalLobattoClockD] at f
  have w6 := zeroSpace_mono A (by decide : 4 ≤ 6) w4
  have opposite (i j : Fin 18) (iR : i∈R) (jR : j∈R) (ne : i≠j) (same : c i=c j) :
      (b i=0 ∧ b j≠0) ∨ (b i≠0 ∧ b j=0) := by
    by_cases bi : b i=0
    · by_cases bj : b j=0
      · exact (ne (actual_minimum_quiet_raw_active_distinct strict ho F Head quiet
          (rawH i iR bi) (rawH j jR bj) same)).elim
      · exact Or.inl ⟨bi,bj⟩
    · by_cases bj : b j=0
      · exact Or.inr ⟨bi,bj⟩
      · exact ((indep i iR j jR ne same).2 ((F.pure_off_unit w6 bi (offUnit i iR)).trans
          (F.pure_off_unit w6 bj (offUnit j jR)).symm)).elim
  have noTriple (i : Fin 18) (iR : i∈R) (j : Fin 18) (jR : j∈R) (k : Fin 18) (kR : k∈R)
      (ij : i < j) (jk : j < k) (e1 : c i=c j) (e2 : c j=c k) : False := by
    have p := opposite i j iR jR (ne_of_lt ij) e1
    have q := opposite j k jR kR (ne_of_lt jk) e2
    have r := opposite i k iR kR (ne_of_lt (ij.trans jk)) (e1.trans e2)
    rcases p with ⟨iz,jn⟩|⟨inZ,jz⟩
    · rcases q with ⟨jz,_⟩|⟨_,kz⟩
      · exact jn jz
      · exact r.elim (fun h=>h.2 kz) (fun h=>h.1 iz)
    · rcases q with ⟨_,kn⟩|⟨jn,_⟩
      · exact r.elim (fun h=>inZ h.1) (fun h=>kn h.2)
      · exact jn jz
  obtain ⟨z,ordered,_,grid⟩ := real_lobatto_five_exact_boxes
  let S : Finset ℝ := insert 0 (Finset.univ.image z)
  have cardS : S.card ≤ 6 := by
    exact (Finset.card_insert_le _ _).trans (by
      rw [Finset.card_image_of_injective _ ordered.injective,Finset.card_univ,Fintype.card_fin])
  have into : R.image c⊆S := by
    intro x hx
    obtain ⟨i,iR,rfl⟩ := Finset.mem_image.mp hx
    rcases model i iR with h|h
    · exact Finset.mem_insert.mpr (Or.inl h)
    · obtain ⟨k,e⟩ := (grid (c i)).mp h
      exact Finset.mem_insert.mpr (Or.inr (Finset.mem_image.mpr ⟨k,Finset.mem_univ _,e⟩))
  have room := (Finset.card_le_card into).trans cardS
  have surplus : (R.image c).card+2 ≤ R.card := by
    change R.card=8 at eight
    omega
  obtain ⟨i,j,C⟩ := first_two_completions_of_surplus R c surplus noTriple
  have paid (i : Fin 18) (iC : i∈completionRows R c) : originalLobattoClockD (c i)=0 := by
    obtain ⟨iR,k,kR,ki,same⟩ := mem_completion_rows.mp iC
    exact (model i iR).resolve_left ((indep i iR k kR (ne_of_gt ki) same.symm).1)
  exact ⟨i,j,C,paid i C.firstMem,paid j C.nextMem⟩

#print axioms actual_real_minimum_qzero_first_two_completions

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
