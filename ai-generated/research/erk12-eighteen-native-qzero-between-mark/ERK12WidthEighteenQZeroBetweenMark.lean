module
public import ERK12WidthEighteenQZeroFourthOpening

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen
open RKResearch Reverse Module RKCert.Endpoint
open scoped Matrix Classical
noncomputable section
variable {K : Type*} [Field K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18 → K}

/-- If a new foreign mark is visible between the actual fourth
and fifth openings, choose the *last* distinct addition and
retain both exact four-model stops. -/
structure SharpQZeroBetweenMark {w : Fin 18→K} {cut : Fin 18} {M : Finset K} {r : ℕ}
    {T : SharpQZeroFiveOpenings A b w cut M r} (F : SharpQZeroFourthOpening T) where
  i : Fin 18
  o : Fin 18
  step : o.val=i.val+1
  lo : F.o ≤ i
  hi : o ≤ T.last
  oldModel : sharpModelOpened A b M i=M.erase (nodes A T.last)
  newModel : sharpModelOpened A b M o=M.erase (nodes A T.last)
  oldCard : (sharpNonmodelMarked A b w M i).card+1=(sharpNonmodelMarked A b w M T.last).card
  fresh : nodes A i ∉ sharpNonmodelMarked A b w M i
  marks : sharpNonmodelMarked A b w M o=insert (nodes A i) (sharpNonmodelMarked A b w M i)

/-- An actual added foreign label in the four-model plateau
provides a literal one-row mark payment in that plateau. -/
theorem sharp_qzero_select_last_between_mark
    {w : Fin 18→K} {cut : Fin 18} {M : Finset K} {r : ℕ}
    {T : SharpQZeroFiveOpenings A b w cut M r} (F : SharpQZeroFourthOpening T)
    (more : (sharpNonmodelMarked A b w M F.o).card < (sharpNonmodelMarked A b w M T.last).card) :
    Nonempty (SharpQZeroBetweenMark F) := by
  let c := nodes A
  let U := sharpRawAnchoredBalanced A b
  let H := sharpNonmodelMarked A b w M
  let n := (H T.last).card
  have nr : 0 < n := by
    change (H F.o).card < n at more
    omega
  obtain ⟨i,o,hi,step,prev,after,fresh,gain⟩ :=
    literal_clock_block_event_threshold (c:=c) (U:=U) (v:=sharpNonmodelMarkData M w)
      T.last nr (show n ≤ (H T.last).card from le_rfl)
  change (H i).card+1=n at prev
  change (H o).card=n at after
  change c i ∉ H i at fresh
  change H o=insert (c i) (H i) at gain
  have io : i ≤ o := by change i.val ≤ o.val; rw [step]; exact Nat.le_succ _
  have lo : F.o ≤ i := by
    by_contra bad
    have f : o ≤ F.o := by
      have lt := lt_of_not_ge bad
      change i.val < F.o.val at lt
      change o.val ≤ F.o.val
      omega
    have L : H o ⊆ H F.o := clock_block_event_set_mono c U (sharpNonmodelMarkData M w) f
    have cap := Finset.card_le_card L
    change (H F.o).card < n at more
    omega
  exact ⟨⟨i,o,step,lo,hi,sharp_qzero_fourth_fifth_model_plateau F lo (io.trans hi),
    sharp_qzero_fourth_fifth_model_plateau F (lo.trans io) hi,prev,fresh,gain⟩⟩

#print axioms sharp_qzero_select_last_between_mark
end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
