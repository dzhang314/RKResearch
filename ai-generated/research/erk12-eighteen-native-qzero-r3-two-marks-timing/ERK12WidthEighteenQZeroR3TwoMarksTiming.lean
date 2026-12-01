module
public import ERK12WidthEighteenQZeroR3FifthOpeningPayment

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen
open RKResearch Reverse Module Polynomial RKCert.Endpoint RKCert.OneEscape ERK11BudgetFive ERK12.CardinalPair
open scoped Matrix BigOperators Classical
noncomputable section
variable {K : Type*} [Field K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18 → K}

/-- The actual relative positions and exact literal mark sets
at the fourth model opening and the second head-only mark. -/
structure SharpRankThreeTwoMarksTiming {w : Fin 18 → K} {cut : Fin 18} {M : Finset K}
    (T : SharpRankThreeLiteralFifth A b w cut M) where
  fourthIn : Fin 18
  fourthOut : Fin 18
  markIn : Fin 18
  markOut : Fin 18
  fourthStep : fourthOut.val=fourthIn.val+1
  markStep : markOut.val=markIn.val+1
  fourthEarly : fourthOut ≤ T.frame.lastOpening
  markEarly : markOut ≤ T.frame.lastOpening
  fourthModel : nodes A fourthIn ∈ M.erase (nodes A T.frame.lastOpening)
  oldModels : sharpModelOpened A b M fourthIn=
    (M.erase (nodes A T.frame.lastOpening)).erase (nodes A fourthIn)
  newModels : sharpModelOpened A b M fourthOut=M.erase (nodes A T.frame.lastOpening)
  markNotModel : nodes A markIn ∉ M
  firstMarkCount : (sharpNonmodelMarked A b w M markIn).card=1
  freshMark : nodes A markIn ∉ sharpNonmodelMarked A b w M markIn
  secondMarkSet : sharpNonmodelMarked A b w M markOut=
    insert (nodes A markIn) (sharpNonmodelMarked A b w M markIn)
  completeAtMark : sharpNonmodelMarked A b w M markOut=sharpFifthOpeningMarkSet T
  chronology : markOut ≤ fourthIn ∨ fourthOut ≤ markIn

/-- Locate both events from the original physical row thresholds,
with no assumed model chronology on a compressed method. The
two thresholds cannot increase at the same row. -/
theorem actual_qzero_two_marks_relative_to_fourth
    {w : Fin 18 → K} {cut : Fin 18} {M : Finset K} (five : M.card=5)
    (T : SharpRankThreeLiteralFifth A b w cut M)
    (two : (sharpFifthOpeningMarkSet T).card=2) :
    Nonempty (SharpRankThreeTwoMarksTiming T) := by
  let c := nodes A
  let U := sharpRawAnchoredBalanced A b
  let j := T.frame.lastOpening
  let γ := c j
  let O := sharpModelOpened A b M
  let H := sharpNonmodelMarked A b w M
  let S := M.erase γ
  have four : S.card=4 := by
    dsimp only [S]
    rw [Finset.card_erase_of_mem T.clockMem,five]
  have beforeFifth : O j=S := by
    ext x
    change x ∈ sharpModelOpened A b M j ↔ x ∈ M.erase γ
    rw [mem_sharpModelOpened,Finset.mem_erase]
    constructor
    · rintro ⟨xm,visible⟩
      refine ⟨fun same=>?_,xm⟩
      rw [same] at visible
      exact visible T.freeBefore
    · rintro ⟨off,xm⟩
      exact ⟨xm,T.seenOthers x xm off⟩
  have room : 4 ≤ (O j).card := by rw [beforeFifth,four]
  obtain ⟨i,o,oj,step,_,card,fresh,gain⟩ :=
    literal_clock_block_event_threshold (c:=c) (U:=U) (v:=sharpModelOpeningData M)
      j (by decide : 0<4) room
  change (O o).card=4 at card
  change c i ∉ O i at fresh
  change O o=insert (c i) (O i) at gain
  have oeq : O o=S := by
    have sub : O o ⊆ O j := clock_block_event_set_mono c U (sharpModelOpeningData M) oj
    rw [beforeFifth] at sub
    exact Finset.eq_of_subset_of_card_le sub (by rw [card,four])
  have al : c i ∈ S := by
    rw [←oeq,gain]
    exact Finset.mem_insert_self _ _
  have ieq : O i=S.erase (c i) := by
    rw [←oeq,gain,Finset.erase_insert fresh]
  have rawMarks : H j=sharpFifthOpeningMarkSet T := T.sameForeign.symm
  have roomQ : 2 ≤ (H j).card := by rw [rawMarks,two]
  obtain ⟨p,q,qj,seq,qbefore,qafter,qfresh,qgain⟩ :=
    literal_clock_block_event_threshold (c:=c) (U:=U) (v:=sharpNonmodelMarkData M w)
      j (by decide : 0<2) roomQ
  change (H p).card+1=2 at qbefore
  change (H q).card=2 at qafter
  change c p ∉ H p at qfresh
  change H q=insert (c p) (H p) at qgain
  have nz : c p ∉ M := by
    have h : c p ∈ H q := by rw [qgain]; exact Finset.mem_insert_self _ _
    exact (mem_sharpNonmodelMarked.mp h).1
  have keep : H q=sharpFifthOpeningMarkSet T := by
    have sub : H q ⊆ H j := clock_block_event_set_mono c U (sharpNonmodelMarkData M w) qj
    rw [rawMarks] at sub
    exact Finset.eq_of_subset_of_card_le sub (by rw [qafter,two])
  have diff : i.val≠p.val := fun same=>nz (by
    rw [←Fin.ext same]
    exact Finset.mem_of_mem_erase al)
  have chron : q ≤ i ∨ o ≤ p := by
    change q.val ≤ i.val ∨ o.val ≤ p.val
    omega
  have one : (H p).card=1 := by omega
  exact ⟨⟨i,o,p,q,step,seq,oj,qj,al,ieq,oeq,nz,one,qfresh,qgain,keep,chron⟩⟩

#print axioms actual_qzero_two_marks_relative_to_fourth
end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
