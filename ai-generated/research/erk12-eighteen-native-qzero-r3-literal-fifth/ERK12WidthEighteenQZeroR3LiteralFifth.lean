module
public import ERK12WidthEighteenQZeroR3PostOpeningBudget

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen
open RKResearch Reverse Module Polynomial RKCert.Endpoint RKCert.OneEscape ERK11BudgetFive ERK12.CardinalPair
open scoped Matrix Classical
noncomputable section
variable {K : Type*} [Field K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18 → K}

/-- A certified original fifth opening. The frame alone stores
the ties at its base, but does not assert a free clock just
before that base. The two predecessor facts are separate. -/
structure SharpRankThreeLiteralFifth (A : Matrix (Fin 18) (Fin 18) K)
    (b w : Fin 18 → K) (cut : Fin 18) (M : Finset K) where
  frame : SharpRankThreePostOpenFrame A b w cut M
  clockMem : nodes A frame.lastOpening ∈ M
  freeBefore : blockMatch (nodes A) 1 (sharpRawAnchoredBalanced A b)
    (nodes A frame.lastOpening) frame.lastOpening.val
  seenOthers : ∀ x ∈ M,x ≠ nodes A frame.lastOpening →
    ¬blockMatch (nodes A) 1 (sharpRawAnchoredBalanced A b) x frame.lastOpening.val
  sameForeign : sharpNonmodelMarked A b w M frame.base=sharpNonmodelMarked A b w M frame.lastOpening

/-- The least actual stop with five model openings preserves
all previously fixed opening slopes and the cut's event budget.
Its original predecessor has exactly one free model, at the
new physical row's clock. -/
theorem select_actual_literal_fifth_opening
    {w : Fin 18 → K} {cut : Fin 18} {M : Finset K} (five : M.card=5)
    (T : SharpRankThreePostOpenFrame A b w cut M) :
    Nonempty (SharpRankThreeLiteralFifth A b w cut M) := by
  let c := nodes A
  let U := sharpRawAnchoredBalanced A b
  let E := sharpFixedOpeningEvents A b w M T.slope
  have room : 5 ≤ (sharpModelOpened A b M T.base).card := by rw [T.modelOpenings,five]
  obtain ⟨i,o,measured,step,before,after,fresh,gain⟩ :=
    literal_clock_block_event_threshold (c:=c) (U:=U) (v:=sharpModelOpeningData M)
      T.base (by decide : 0<5) room
  change c i ∉ sharpModelOpened A b M i at fresh
  change sharpModelOpened A b M o=insert (c i) (sharpModelOpened A b M i) at gain
  change (sharpModelOpened A b M o).card=5 at after
  have full : sharpModelOpened A b M o=M :=
    Finset.eq_of_subset_of_card_le (fun _ hx=>(mem_sharpModelOpened.mp hx).1) (by rw [after,five])
  have atClock : c i ∈ M := by
    rw [←full,gain]
    exact Finset.mem_insert_self _ _
  have free : blockMatch c 1 U (c i) i.val :=
    not_not.mp (fun h=>fresh (mem_sharpModelOpened.mpr ⟨atClock,h⟩))
  have other (x : K) (xm : x ∈ M) (off : x ≠ c i) : ¬blockMatch c 1 U x i.val := by
    have m : x ∈ sharpModelOpened A b M o := by rwa [full]
    rw [gain] at m
    exact (mem_sharpModelOpened.mp ((Finset.mem_insert.mp m).resolve_left off)).2
  have tie (x : K) (xm : x ∈ M) :
      blockMatch c (1-T.slope x • w) U x o.val ∧ ¬blockMatch c w U x o.val := by
    have a := blockMatch_of_earlier_prefix measured (T.tied x xm).1
    refine ⟨a,fun absent=>?_⟩
    have m : x ∈ sharpModelOpened A b M o := by rwa [full]
    apply (mem_sharpModelOpened.mp m).2
    have p := blockMatch_add_read a (blockMatch_smul_read (T.slope x) absent)
    rwa [sub_add_cancel] at p
  have cap : (E o).card ≤ 2 :=
    (Finset.card_le_card (clock_block_event_set_mono c U (sharpFixedOpeningEventData M T.slope w)
      measured)).trans T.fewAtBase
  exact ⟨⟨⟨i,o,step,measured.trans T.measured,full,T.slope,T.nonzero,tie,cap,T.enoughAtCut⟩,
    atClock,free,other,sharp_model_row_leaves_nonmodel_head_events (b:=b) step atClock⟩⟩

#print axioms select_actual_literal_fifth_opening
end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
