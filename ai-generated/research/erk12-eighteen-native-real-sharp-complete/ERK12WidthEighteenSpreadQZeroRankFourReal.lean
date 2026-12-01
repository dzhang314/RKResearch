module
public import ERK12WidthEighteenSpreadQZeroCompletionAsEvent
public import ERK12WidthEighteenSpreadQZeroRankFourCompletionCount
public import ERK12WidthEighteenSpreadQZeroFirstModelCompletion
public import ERK12WidthEighteenSpreadQZeroModelOpeningTies
public import ERK12WidthEighteenQZeroRankFourReal
public import ERK12WidthEighteenClockEventGeometry
public import ERK12WidthEighteenSpreadQZeroRankFourPaidExits
public import ERK12WidthEighteenQZeroRealModels
import Mathlib.Tactic.NormNum

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen
open RKResearch Reverse Module Polynomial RKCert.Endpoint RKCert.OneEscape ERK11BudgetFive ERK12.CardinalPair
open scoped Matrix Classical
noncomputable section

/-- Actual real sharp true late-line width-18 zero-numerator head length
four is impossible. Every event is on the original measure;
head length, Q=0, and the genuine late frame remain explicit. -/
theorem actual_real_spread_qzero_rank_four_false
    {A : Matrix (Fin 18) (Fin 18) ℝ} {b : Fin 18→ℝ}
    (strict : ∀ i j,i ≤ j→A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=7)
    (Ret : SharpPaidRetraction A b) {cut : Fin 18} (C : SharpRetainedCut Ret.kept cut)
    (keepEarly : ∀ i : Fin 18,i<cut→i ∈ Ret.kept)
    {η : Fin 18→ℝ} (late : LateAt cut.val η)
    (line : zeroSpace A 6=sharpForwardClockSpread A ⊔ ℝ∙η)
    {w : Fin 18→ℝ}
    (pure : zeroSpace A 5=chain (diag (nodes A)) (sharpRawAnchoredBalanced A b) w 4)
    (head : sharpForwardClockSpread A=
      chain (diag (nodes A)) (sharpRawAnchoredBalanced A b) w (4+1))
    (rank : finrank ℝ (sharpRawAnchoredBalanced A b)+4=5)
    {g : Fin 18→ℝ} {α : ℝ} (core : g ∈ sharpRawAnchoredBalanced A b)
    (Qzero : unitSixModel A=sharpNormalizedTerminal b+g+α • η) :
    False := by
  obtain ⟨M,five,model⟩ := real_original_model_root_finset
  have x0 (x : ℝ) (xm : x ∈ M) : x ≠ 0 := by
    have r := (model x).mp xm
    intro e
    rw [e] at r
    norm_num [originalLobattoClockD] at r
  let c := nodes A
  let G := sharpRawAnchoredBalanced A b
  let Comp : Finset (ClockSite c) :=
    Finset.univ.filter (fun x=>(x:ℝ) ∈ M ∧ 2 ≤ sharpLocalNoncoreDebit A b cut x)
  have several : 3 ≤ Comp.card := actual_spread_qzero_rank_four_three_completed_models strict ho f6
    Ret C keepEarly late line head rank core Qzero M five model
  have atLeastOne : ∃ x : ClockSite c,(x:ℝ) ∈ M ∧ 2 ≤ sharpLocalNoncoreDebit A b cut x := by
    obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0<Comp.card by omega)
    exact ⟨x,(Finset.mem_filter.mp hx).2⟩
  obtain ⟨T⟩ := actual_spread_qzero_select_first_model_completion strict ho f6 late line head
    core Qzero M (fun x hx=>(model x).mp hx) atLeastOne
  have firstLE : T.inputStop ≤ T.outputStop := by
    change T.inputStop.val ≤ T.outputStop.val
    rw [T.successor]
    exact Nat.le_succ _
  have baseLE := firstLE.trans T.measured
  have ties := actual_spread_qzero_model_opening_ties_at_first_completion strict ho f6 late
    line head core Qzero (fun x hx=>(model x).mp hx) T
  choose ζ ζ0 headRead tie laterTie using ties
  let z (x : ℝ) : ℝ := if xM : x ∈ M then ζ x xM else 0
  have supp (x : ℝ) (hx : x ∈ M) : z x ≠ 0 := by simpa only [z,dif_pos hx] using ζ0 x hx
  have openings (x : ℝ) (hx : x ∈ M) :
      blockMatch c (1-z x • w) G x T.inputStop.val ∧ ¬blockMatch c w G x T.inputStop.val :=
    ⟨by simpa only [z,dif_pos hx] using tie x hx,headRead x hx⟩
  let B := sharpFixedOpeningEvents A b w M z
  have bound : (B T.inputStop).card ≤ 2 :=
    actual_rank_four_qzero_initial_event_count baseLE model rank core late Qzero
      (fun x hx=>(openings x hx).1)
  have noModel (x : ℝ) (hx : x ∈ M) : x ∉ B T.inputStop :=
    sharp_open_initial_events_avoid_models (fun x hx=>(openings x hx).1) x hx
  let a : ℝ := (T.completion:ℝ)
  have appear : a ∈ B T.outputStop := actual_spread_completed_model_is_sharp_event strict ho f6 T.outputStop (late.mono T.measured) line head z T.completion T.completionModel T.completes
  have changeFirst : B T.outputStop ≠ B T.inputStop := by
    intro eq
    exact noModel a T.completionModel (eq ▸ appear)
  let v := sharpFixedOpeningEventData M z w
  have changeAtNat : clockBlockEventSet c G v (T.inputStop.val+1) ≠ clockBlockEventSet c G v T.inputStop.val := by
    rw [←T.successor]
    exact changeFirst
  have first := (clock_block_event_set_grows_by_exactly_one T.inputStop changeAtNat).2
  have firstGrowth : B T.outputStop=insert a (B T.inputStop) := by
    change clockBlockEventSet c G v T.outputStop.val=insert a (clockBlockEventSet c G v T.inputStop.val)
    rw [T.successor,first]
    have label : c T.inputStop=a := T.physicalClock
    rw [label]
  by_cases empty : B T.inputStop=∅
  · have firstSmall : B T.outputStop=({a}:Finset ℝ) := by
      rw [firstGrowth,empty] <;> rfl
    have part : Comp.image (fun x : ClockSite c=>(x:ℝ)) ⊆ B cut := by
      intro y hy
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨xm,xd⟩ := (Finset.mem_filter.mp hx).2
      exact actual_spread_completed_model_is_sharp_event strict ho f6 cut late line head z x xm xd
    have more : B cut ≠ B T.outputStop := by
      intro eq
      have n := Finset.card_le_card part
      rw [Finset.card_image_of_injective _ Subtype.val_injective,eq,firstSmall,Finset.card_singleton] at n
      omega
    obtain ⟨i,o,after,measure,succ,beforeSame,fresh,now⟩ := sharp_fixed_event_next_literal_step T.measured more
    change B i=B T.outputStop at beforeSame
    change c i ∉ B i at fresh
    change B o=insert (c i) (B i) at now
    have one : B i=({a}:Finset ℝ) := beforeSame.trans firstSmall
    have two : B o=insert (c i) ({a}:Finset ℝ) := by rw [now,one]
    have iLEo : i ≤ o := by change i.val ≤ o.val; rw [succ]; exact Nat.le_succ _
    have stateOld := sharp_fixed_opening_state_at_later_prefix (firstLE.trans after) openings
    have stateNew := sharp_fixed_opening_state_at_later_prefix ((firstLE.trans after).trans iLEo) openings
    change SharpClockMarkState A b w i M (B i) z at stateOld
    change SharpClockMarkState A b w o M (B o) z at stateNew
    rw [one] at stateOld fresh
    rw [two] at stateNew
    exact actual_spread_qzero_rank_four_next_after_bare_first_false strict ho f6 (iLEo.trans measure)
      measure succ.le late line pure head core Qzero five model x0 supp T.completionModel fresh stateOld stateNew
  · have few : 1 ≤ (B T.inputStop).card ∧ (B T.inputStop).card ≤ 2 :=
      ⟨Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr empty),bound⟩
    have old := sharp_fixed_opening_state_at_later_prefix (show T.inputStop ≤ T.inputStop from le_rfl) openings
    have new := sharp_fixed_opening_state_at_later_prefix firstLE openings
    change SharpClockMarkState A b w T.outputStop M (B T.outputStop) z at new
    rw [firstGrowth] at new
    exact actual_spread_qzero_rank_four_marked_completion_false strict ho f6 baseLE
      T.measured T.successor.le late line pure head core Qzero five model x0 supp few noModel
      T.completionModel old new

#print axioms actual_real_spread_qzero_rank_four_false
end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
