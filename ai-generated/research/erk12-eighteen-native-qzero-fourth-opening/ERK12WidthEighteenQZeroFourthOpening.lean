module
public import ERK12WidthEighteenQZeroLiteralFiveOpenings

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen
open RKResearch Reverse Module RKCert.Endpoint
open scoped Matrix Classical
noncomputable section
variable {K : Type*} [Field K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18 → K}

theorem sharp_five_openings_last_model_set
    {w : Fin 18 → K} {cut : Fin 18} {M : Finset K} {r : ℕ}
    (T : SharpQZeroFiveOpenings A b w cut M r) :
    sharpModelOpened A b M T.last=M.erase (nodes A T.last) := by
  ext x
  constructor
  · intro h
    obtain ⟨xm,xh⟩ := mem_sharpModelOpened.mp h
    refine Finset.mem_erase.mpr ⟨?_,xm⟩
    intro eq
    subst x
    exact xh T.lastFree
  · intro h
    exact mem_sharpModelOpened.mpr ⟨Finset.mem_of_mem_erase h,
      T.observedOthers x (Finset.mem_of_mem_erase h) (Finset.ne_of_mem_erase h)⟩

/-- The actual fourth opening leaves exactly the actual fifth
clock free. Its predecessor has those two model clocks free,
and that literal model row creates no foreign head mark. -/
structure SharpQZeroFourthOpening {w : Fin 18 → K} {cut : Fin 18} {M : Finset K} {r : ℕ}
    (T : SharpQZeroFiveOpenings A b w cut M r) where
  i : Fin 18
  o : Fin 18
  step : o.val=i.val+1
  prior : o ≤ T.last
  clockMem : nodes A i ∈ M
  apart : nodes A i ≠ nodes A T.last
  before : sharpModelOpened A b M i=(M.erase (nodes A T.last)).erase (nodes A i)
  after : sharpModelOpened A b M o=M.erase (nodes A T.last)
  sameMarks : sharpNonmodelMarked A b w M o=sharpNonmodelMarked A b w M i

theorem sharp_qzero_select_literal_fourth_opening
    {w : Fin 18 → K} {cut : Fin 18} {M : Finset K} {r : ℕ} (five : M.card=5)
    (T : SharpQZeroFiveOpenings A b w cut M r) :
    Nonempty (SharpQZeroFourthOpening T) := by
  let c := nodes A
  let U := sharpRawAnchoredBalanced A b
  let O := sharpModelOpened A b M
  have all := sharp_five_openings_last_model_set T
  change O T.last=M.erase (c T.last) at all
  have four : (O T.last).card=4 := by rw [all,Finset.card_erase_of_mem T.lastMem,five]
  obtain ⟨i,o,prior,step,_,after,fresh,gain⟩ :=
    literal_clock_block_event_threshold (c:=c) (U:=U) (v:=sharpModelOpeningData M)
      T.last (by decide : 0 < 4) four.ge
  change (O o).card=4 at after
  change c i ∉ O i at fresh
  change O o=insert (c i) (O i) at gain
  have m : O o ⊆ O T.last := clock_block_event_set_mono c U (sharpModelOpeningData M) prior
  have eq : O o=O T.last := Finset.eq_of_subset_of_card_le m (by rw [four,after])
  have atM : c i ∈ M.erase (c T.last) := by
    rw [←all,←eq,gain]
    exact Finset.mem_insert_self _ _
  have prev : O i=(M.erase (c T.last)).erase (c i) := by
    rw [←all,←eq,gain,Finset.erase_insert fresh]
  exact ⟨⟨i,o,step,prior,Finset.mem_of_mem_erase atM,Finset.ne_of_mem_erase atM,prev,eq.trans all,
    sharp_model_row_leaves_nonmodel_head_events (b:=b) step (Finset.mem_of_mem_erase atM)⟩⟩

/-- Every literal stop between the fourth and fifth openings
has the same exact four opened model labels. -/
theorem sharp_qzero_fourth_fifth_model_plateau
    {w : Fin 18 → K} {cut : Fin 18} {M : Finset K} {r : ℕ}
    {T : SharpQZeroFiveOpenings A b w cut M r} (F : SharpQZeroFourthOpening T)
    {i : Fin 18} (lo : F.o ≤ i) (hi : i ≤ T.last) :
    sharpModelOpened A b M i=M.erase (nodes A T.last) := by
  have L := clock_block_event_set_mono (nodes A) (sharpRawAnchoredBalanced A b)
    (sharpModelOpeningData M) lo
  have R := clock_block_event_set_mono (nodes A) (sharpRawAnchoredBalanced A b)
    (sharpModelOpeningData M) hi
  change sharpModelOpened A b M F.o ⊆ sharpModelOpened A b M i at L
  change sharpModelOpened A b M i ⊆ sharpModelOpened A b M T.last at R
  rw [F.after] at L
  rw [sharp_five_openings_last_model_set T] at R
  exact Finset.Subset.antisymm R L

#print axioms sharp_five_openings_last_model_set
#print axioms sharp_qzero_select_literal_fourth_opening
#print axioms sharp_qzero_fourth_fifth_model_plateau
end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
