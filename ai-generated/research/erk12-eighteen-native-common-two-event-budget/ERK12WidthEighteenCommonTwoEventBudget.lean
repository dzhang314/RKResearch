module
public import ERK12WidthEighteenCommonOrdinaryLocalDebit
public import ERKNativeCommonTwoEventClock
import Mathlib.Tactic.Abel

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen
open RKResearch Reverse Module Polynomial RKCert.Endpoint RKCert.OneEscape ERK11BudgetFive ERK12.CardinalPair
open scoped Matrix BigOperators Classical
noncomputable section
variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18 → K}

/-- Exact original rank budget with common roots. An actual
common block spends zero before its head opens, at most one
while its calibrated line survives, and at most two afterward.
Ordinary singleton detections and the origin scalar are still
charged separately. -/
theorem actual_common_split_event_budget
    (strict : ∀ i j,i ≤ j → A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=7)
    (allRaw : zeroSpace A 5 ≤ ghostSpace b)
    (Ret : SharpPaidRetraction A b) {cut : Fin 18} (C : SharpRetainedCut Ret.kept cut)
    (keepEarly : ∀ i : Fin 18,i<cut → i∈Ret.kept)
    {η : Fin 18 → K} (late : LateAt cut.val η)
    (line : zeroSpace A 6=sharpRawSextic A b ⊔ K∙η)
    {r : ℕ} {w : Fin 18 → K}
    (head : sharpForwardClockSpread A=
      chain (diag (nodes A)) (sharpRawAnchoredBalanced A b) w (r+1))
    (rank : finrank K (sharpRawAnchoredBalanced A b)+r=5)
    {g : Fin 18 → K} {α : K} {Q : K[X]} (core : g∈sharpRawAnchoredBalanced A b)
    (rel : SharpDelayedNumerator A b g w η α Q)
    (J : Finset K) (common : ∀ x : K,x∈J ↔ originalLobattoClockD x=0 ∧ Q.eval x=0)
    {z : K→K} (ties : ActualCommonFirstTies (nodes A) (sharpRawAnchoredBalanced A b) J w z) :
    let O := clockBlockEventSet (nodes A) (sharpRawAnchoredBalanced A b) (commonOpeningFeature J w) cut.val
    let B := clockBlockEventSet (nodes A) (sharpRawAnchoredBalanced A b)
      (commonResidualFeature J w z (sharpCoprimeNumeratorEventData Q w)) cut.val
    6+r≤O.card+B.card := by
  dsimp only
  let c := nodes A
  let G := sharpRawAnchoredBalanced A b
  let O := clockBlockEventSet c G (commonOpeningFeature J w) cut.val
  let B := clockBlockEventSet c G (commonResidualFeature J w z (sharpCoprimeNumeratorEventData Q w)) cut.val
  let d := sharpLocalNoncoreDebit A b cut
  have pointwise (x : ClockSite c) :
      d x≤(if (x:K)=0 then 1 else 0)+(if (x:K)∈O then 1 else 0)+(if (x:K)∈B then 1 else 0) := by
    let a := (x:K)
    change d x≤(if a=0 then 1 else 0)+(if a∈O then 1 else 0)+(if a∈B then 1 else 0)
    by_cases inJ : a∈J
    · let F := sharpPrefixFibreRead A cut x
      let U := G.map F
      let E := (treeSpace A 6).map F
      let I := F 1
      let W := F w
      have span : E≤(U⊔K∙I)⊔K∙W :=
        actual_all_raw_prefix_local_two_read_span strict ho f6 allRaw cut late line head x
      have eq : d x=finrank K E-finrank K U := rfl
      by_cases opened : a∈O
      · rw [ite_eq_left opened]
        by_cases completed : a∈B
        · rw [ite_eq_left completed]
          have cap := two_vector_capacity span
          rw [eq]
          omega
        · rw [ite_eq_right completed,add_zero]
          have lineRead : blockMatch c (1-z a • w) G a cut.val :=
            not_not.mp (fun h=>completed ((mem_common_residual_event inJ).mpr h))
          have v : I-z a • W∈U := by
            have m := (sharp_blockMatch_iff_fibre_read cut x G (1-z a • w)).mp lineRead
            simpa only [map_sub,map_smul] using m
          have rep : (1:K) • I=(I-z a • W)+z a • W := by rw [one_smul]; abel
          have cap := two_vector_capacity_of_scalar_relation span v one_ne_zero rep
          rw [eq]
          omega
      · have hidden : blockMatch c w G a cut.val :=
          not_not.mp (fun h=>opened (mem_common_opening_event.mpr ⟨inJ,h⟩))
        have scalar := common_head_clear_implies_scalar_clear ties inJ hidden
        have wU : W∈U := (sharp_blockMatch_iff_fibre_read cut x G w).mp hidden
        have iU : I∈U := (sharp_blockMatch_iff_fibre_read cut x G 1).mp scalar
        rw [eq,two_vector_capacity_of_both_clear span iU wU]
        exact Nat.zero_le _
    · have e : a∈B↔a∈sharpCoprimeNumeratorEvents A b w Q cut :=
        (mem_ordinary_residual_event inJ).trans mem_clock_block_event_set.symm
      have ordinaryCap := actual_noncommon_local_debit_bound strict ho f6 allRaw late line head core rel
        x (fun _ model root=>inJ ((common a).mpr ⟨model,root⟩))
      change d x≤(if a=0 then 1 else 0)+(if a∈sharpCoprimeNumeratorEvents A b w Q cut then 1 else 0) at ordinaryCap
      by_cases seen : a∈B
      · rw [ite_eq_left seen]
        rw [ite_eq_left (e.mp seen)] at ordinaryCap
        omega
      · rw [ite_eq_right seen]
        rw [ite_eq_right (fun h=>seen (e.mpr h))] at ordinaryCap
        omega
  have lower : 7+r≤∑ x : ClockSite c,d x := by
    have bound := sharp_original_prefix_noncore_budget Ret C keepEarly rank
    have total := sharp_local_noncore_debit_total strict ho f6 cut
    change (∑ x : ClockSite c,d x)=cut.val-finrank K (G.map (restrictStageColumns (Finset.Iio cut))) at total
    change (6+r)+finrank K (G.map (restrictStageColumns (Finset.Iio cut)))≤cut.val-1 at bound
    rw [total]
    omega
  have upper := Finset.sum_le_sum (s:=(Finset.univ:Finset (ClockSite c))) (fun x _=>pointwise x)
  have originCap : (∑ x : ClockSite c,if (x:K)=0 then (1:ℕ) else 0)≤1 := by
    simpa only [Finset.mem_singleton,Finset.card_singleton] using finite_injective_label_indicator_le
      (fun x : ClockSite c=>(x:K)) Subtype.val_injective ({0}:Finset K)
  have openCap := finite_injective_label_indicator_le (fun x : ClockSite c=>(x:K))
    Subtype.val_injective O
  have outCap := finite_injective_label_indicator_le (fun x : ClockSite c=>(x:K))
    Subtype.val_injective B
  simp only [Finset.sum_add_distrib] at upper
  change 6+r≤O.card+B.card
  omega

#print axioms actual_common_split_event_budget
end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
