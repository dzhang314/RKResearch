module
public import ERK12WidthEighteenMinimumQZeroUnseenCardinal
public import ERK12WidthEighteenMinimumExactExteriorPrefix
public import ERK12WidthEighteenMinimumPrefixExteriorReads
public import ERK12WidthEighteenLobattoRealRootBoxes
import Mathlib.Tactic.NormNum

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Reverse Module Polynomial LiveCore ERK11BudgetFive RKCert.Endpoint CardinalPair LobattoIntervals
open scoped Matrix Classical
noncomputable section

variable {A : Matrix (Fin 18) (Fin 18) ℝ} {b : Fin 18→ℝ}

/-- All five fixed model clocks are genuinely opened on the
literal original pre-marker prefix in the Q=0 chart.
A missing scalar cardinal would forbid all completions, so
eight exterior rows could only read at most five distinct marks. -/
theorem actual_real_minimum_qzero_all_five_opened
    (strict : ∀ i k,i ≤ k→A i k=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=6)
    {t : Fin 18} (last : LastActive b t) (D : MinimumAlignedDelayed A b t)
    (F : MinimumDelayedVisibleGrowth A b t) (P : MinimumProtectedAligned A b t)
    {U : Submodule ℝ (Fin 18→ℝ)} {w : Fin 18→ℝ} (Head : MinimumLiveHead A 2 U w)
    (w4 : w∈zeroSpace A 4) (quiet : ∀u∈U,∀i,quadraticSeed A b i*u i=0)
    (M : MinimumThreeUnitPlacedMasks A b t U)
    {T g : Fin 18→ℝ} (marker : MinimumLateUnitMarker A b T) (gU : g∈U)
    (rel : MinimumLateUnitRelation A T g w (0:ℝ[X])) :
    ∀ a : ℝ, originalLobattoClockD a=0 → ∃ i∈minimumEightPrefixRows M,nodes A i=a := by
  let c := nodes A
  let R := minimumEightPrefixRows M
  let cut : Fin 18 := 12
  obtain ⟨z,ordered,_,grid⟩ := real_lobatto_five_exact_boxes
  let S := Finset.univ.image z
  have five : S.card=5 := by
    change (Finset.univ.image z).card=5
    rw [Finset.card_image_of_injective _ ordered.injective,Finset.card_univ,Fintype.card_fin]
  have model (x : ℝ) : x∈S ↔ originalLobattoClockD x=0 := by
    change x∈Finset.univ.image z ↔ _
    rw [grid]
    simp only [Finset.mem_image,Finset.mem_univ,true_and]
  have D0 : originalLobattoClockD (0:ℝ)≠0 := by norm_num [originalLobattoClockD]
  obtain ⟨eight,ext⟩ := minimum_eight_prefix_rows_actual M
  obtain ⟨_,indep⟩ := actual_minimum_prefix_exterior_reads strict ho f6 last D F P
    Head w4 quiet M marker gU rel
  intro a aroot
  by_contra! unseen
  have az : a≠0 := fun zero=>D0 (zero ▸ aroot)
  have none (i : Fin 18) (pre : i < cut) (exti : ¬live U i) : c i≠a := by
    by_cases io : i=0
    · rw [io,show c 0=0 from minimum_strict_origin_clock_zero strict]
      exact Ne.symm az
    · exact unseen i ((minimum_eight_prefix_rows_iff last P M i).mpr
        ⟨(show i.val < 12 from pre),io,exti⟩)
  have pay := minimum_qzero_unseen_cardinal_trace strict (inputStop:=cut) (outputStop:=cut)
    (by decide) (by decide) Head M.bank marker.originalLate gU rel a aroot none
  have inj : Set.InjOn c R := by
    intro i iR j jR same
    by_contra diff
    obtain ⟨xn,reads⟩ := indep i iR j jR diff same
    obtain ⟨ib,_,ie⟩ := ext i iR
    obtain ⟨jb,_,je⟩ := ext j jR
    have root := (minimum_late_qzero_actual_exterior_prefix marker.originalLate gU rel ib ie).resolve_left xn
    exact minimum_qzero_unseen_cardinal_forbids_complete pay aroot root
      (show i < cut from ib) (show j < cut from jb) ie je rfl same.symm reads
  have included : R.image c⊆insert 0 (S.erase a) := by
    intro x hx
    obtain ⟨i,iR,rfl⟩ := Finset.mem_image.mp hx
    rcases minimum_late_qzero_actual_exterior_prefix marker.originalLate gU rel (ext i iR).1
      (ext i iR).2.2 with o|d
    · exact Finset.mem_insert.mpr (Or.inl o)
    · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_erase.mpr ⟨unseen i iR,(model _).mpr d⟩))
  have room := Finset.card_le_card included
  have zeroNot : (0:ℝ)∉S.erase a := fun h=>D0 ((model _).mp (Finset.mem_erase.mp h).2)
  rw [Finset.card_image_of_injOn inj,show R.card=8 from eight,Finset.card_insert_of_notMem zeroNot,
    Finset.card_erase_of_mem ((model a).mpr aroot),five] at room
  omega

/-- A true first opening is nonzero on the actual head: the
same unseen cardinal tests its exact diagonal primitive.
The scalar coefficients of that opening are not assumptions. -/
theorem actual_minimum_qzero_first_opening_head_nonzero
    (strict : ∀ i k,i ≤ k→A i k=0)
    {U : Submodule ℝ (Fin 18→ℝ)} {w : Fin 18→ℝ} (Head : MinimumLiveHead A 2 U w)
    (bank : MinimumThreeMaskBank A U)
    {T g : Fin 18→ℝ} (late : LateAt 12 T) (gU : g∈U)
    (rel : MinimumLateUnitRelation A T g w (0:ℝ[X]))
    {i : Fin 18} (inRange : i.val < 12) (ext : ¬live U i)
    (root : originalLobattoClockD (nodes A i)=0)
    (opening : ∀ j : Fin 18,j < i→¬live U j→nodes A j≠nodes A i) :
    w i≠0 := by
  let after : Fin 18 := ⟨i.val+1,by omega⟩
  obtain ⟨v,vU,P,_,trace⟩ := minimum_qzero_unseen_cardinal_trace strict
    (inputStop:=i) (outputStop:=after) (by omega) (by exact le_rfl) Head bank late gU rel (nodes A i) root opening
  intro zero
  have read := trace i (show i < after from Nat.lt_succ_self _)
  rw [val_eq_zero_of_not_live ext vU,zero,zero_add,mul_zero] at read
  exact cardinal_input_primitive_nonzero (nodes A i) (nodes A i) root root read

#print axioms actual_real_minimum_qzero_all_five_opened
#print axioms actual_minimum_qzero_first_opening_head_nonzero

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
