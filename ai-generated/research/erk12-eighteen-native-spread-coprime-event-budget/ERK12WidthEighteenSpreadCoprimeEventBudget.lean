module
public import ERK12WidthEighteenNonzeroQLocalRead
public import ERK12WidthEighteenSpreadPrefixTwoReads
public import ERK12WidthEighteenQZeroRankFourCompletionCount
public import ERKNativeTwoReadCapacity
import Mathlib.Tactic.Abel

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen
open RKResearch Reverse Module Polynomial RKCert.Endpoint RKCert.OneEscape ERK11BudgetFive ERK12.CardinalPair
open scoped Matrix BigOperators Classical
noncomputable section
variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18 → K}

/-- The actual per-clock debit off the shared set. The guard is
needed only at this one original clock; no assumption is made about
the rest of the finite grid. The numeric-zero budget keeps a possible
separate actual head event, in addition to the anchored scalar. -/
theorem actual_spread_delayed_coprime_local_event_debit
    (ho : HasOrder 12 A b) (cut : Fin 18)
    {η : Fin 18 → K} (late : LateAt cut.val η)
    (line : zeroSpace A 6=sharpForwardClockSpread A ⊔ K∙η)
    {r : ℕ} {w : Fin 18 → K}
    (head : sharpForwardClockSpread A=
      chain (diag (nodes A)) (sharpRawAnchoredBalanced A b) w (r+1))
    {g : Fin 18 → K} {α : K} {Q : K[X]} (core : g ∈ sharpRawAnchoredBalanced A b)
    (rel : SharpDelayedNumerator A b g w η α Q)
    (x : ClockSite (nodes A))
    (noc : (x:K) ≠ 0 → originalLobattoClockD (x:K)=0 → Q.eval (x:K)≠0) :
    sharpLocalNoncoreDebit A b cut x≤(if (x:K)=0 then 1 else 0)+
      (if (x:K)∈sharpCoprimeNumeratorEvents A b w Q cut then 1 else 0) := by
  let c := nodes A
  let G := sharpRawAnchoredBalanced A b
  let D := sharpLocalNoncoreDebit A b cut
  let Marks := sharpCoprimeNumeratorEvents A b w Q cut
  let a := (x:K)
  let F := sharpPrefixFibreRead A cut x
  let U := G.map F
  let E := (treeSpace A 6).map F
  let I := F 1
  let W := F w
  let φ := a*originalLobattoClockD a
  let q := Q.eval a
  have bounds : E ≤ (U⊔K∙I)⊔K∙W :=
    actual_spread_prefix_local_two_read_span ho cut late line head x
  have cap2 : D x ≤ 2 := two_vector_capacity bounds
  have mark : a ∈ Marks ↔ ¬blockMatch c (sharpCoprimeNumeratorEventData Q w a) G a cut.val :=
    mem_clock_block_event_set
  have read := actual_delayed_original_block_relation core late rel a
  have pair : φ • I-q • W ∈ U := by
    have p := (sharp_blockMatch_iff_fibre_read cut x G ((a*originalLobattoClockD a) •
      (1:Fin 18 → K)-Q.eval a • w)).mp read
    simpa only [map_sub,map_smul] using p
  have pairRep : φ • I=(φ • I-q • W)+q • W := by abel
  have hideHead (h : φ • I ∈ U) (nz : q≠0) : W∈U := head_clear_of_paid_relation pair h nz pairRep
  have eq : D x=finrank K E-finrank K U := rfl
  change D x≤(if a=0 then 1 else 0)+(if a ∈ Marks then 1 else 0)
  by_cases pole : q=0
  · have hmark : a ∈ Marks ↔ ¬blockMatch c w G a cut.val := by
      simpa only [sharpCoprimeNumeratorEventData,ite_eq_left (show Q.eval a=0 from pole)] using mark
    have capPole (az : a≠0) : I∈U := by
      have φ0 : φ≠0 := mul_ne_zero az (fun hz=>noc az hz pole)
      have old := pair
      rw [pole,zero_smul,sub_zero] at old
      exact scalar_clear_of_paid_zero_head old φ0 rfl
    by_cases seen : a ∈ Marks
    · rw [ite_eq_left seen]
      by_cases az : a=0
      · rw [ite_eq_left az]
        exact cap2
      · rw [ite_eq_right az]
        exact two_vector_capacity_of_scalar_clear bounds (capPole az)
    · rw [ite_eq_right seen]
      have hide : blockMatch c w G a cut.val := not_not.mp (fun h=>seen (hmark.mpr h))
      have Whide : W ∈ U := (sharp_blockMatch_iff_fibre_read cut x G w).mp hide
      by_cases az : a=0
      · rw [ite_eq_left az]
        exact two_vector_capacity_of_head_clear bounds Whide
      · rw [ite_eq_right az]
        rw [eq,two_vector_capacity_of_both_clear bounds (capPole az) Whide]
  · have nq : Q.eval a≠0 := pole
    by_cases az : a=0
    · rw [ite_eq_left az]
      have φ0 : φ=0 := by dsimp only [φ]; rw [az,zero_mul]
      have head0 := hideHead (by rw [φ0,zero_smul]; exact U.zero_mem) pole
      exact (two_vector_capacity_of_head_clear bounds head0).trans (Nat.le_add_right 1 _)
    · rw [ite_eq_right az]
      have hmark : a ∈ Marks↔¬blockMatch c 1 G a cut.val := by
        simpa only [sharpCoprimeNumeratorEventData,ite_eq_right nq,ite_eq_right az] using mark
      by_cases seen : a ∈ Marks
      · rw [ite_eq_left seen]
        have swapped1 : E ≤ (U⊔K∙W)⊔K∙I := by
          simpa only [sup_assoc,sup_left_comm,sup_comm] using bounds
        have neg : -(φ • I-q • W)∈U := U.neg_mem pair
        have relate : q • W=-(φ • I-q • W)+φ • I := by abel
        exact two_vector_capacity_of_scalar_relation swapped1 neg pole relate
      · rw [ite_eq_right seen]
        have hide : blockMatch c 1 G a cut.val := not_not.mp (fun h=>seen (hmark.mpr h))
        have Ihide : I∈U := (sharp_blockMatch_iff_fibre_read cut x G 1).mp hide
        rw [eq,two_vector_capacity_of_both_clear bounds Ihide (hideHead (U.smul_mem _ Ihide) pole)]

/-- The literal noncommon delayed numerator has at most one
noncore debit per distinct sharp measured event; the genuine
origin scalar feature is charged separately. The bound includes
foreign Q-poles and a possible independent head peer at zero. -/
theorem actual_spread_delayed_coprime_event_budget
    (strict : ∀ i j,i ≤ j → A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=7)
    (Ret : SharpPaidRetraction A b) {cut : Fin 18} (C : SharpRetainedCut Ret.kept cut)
    (keepEarly : ∀ i : Fin 18,i<cut → i∈Ret.kept)
    {η : Fin 18 → K} (late : LateAt cut.val η)
    (line : zeroSpace A 6=sharpForwardClockSpread A ⊔ K∙η)
    {r : ℕ} {w : Fin 18 → K}
    (head : sharpForwardClockSpread A=
      chain (diag (nodes A)) (sharpRawAnchoredBalanced A b) w (r+1))
    (rank : finrank K (sharpRawAnchoredBalanced A b)+r=5)
    {g : Fin 18 → K} {α : K} {Q : K[X]} (core : g∈sharpRawAnchoredBalanced A b)
    (rel : SharpDelayedNumerator A b g w η α Q)
    (noc : ∀ x ≠ (0:K), originalLobattoClockD x=0 → Q.eval x ≠ 0) :
    6+r ≤ (sharpCoprimeNumeratorEvents A b w Q cut).card := by
  let c := nodes A
  let G := sharpRawAnchoredBalanced A b
  let D := sharpLocalNoncoreDebit A b cut
  let Marks := sharpCoprimeNumeratorEvents A b w Q cut
  have pointwise (x : ClockSite c) :
      D x≤(if (x:K)=0 then 1 else 0)+(if (x:K) ∈ Marks then 1 else 0) :=
    actual_spread_delayed_coprime_local_event_debit ho cut late line head core rel x (noc x)
  have lower : 7+r ≤ ∑ x : ClockSite c,D x := by
    have bound := sharp_original_prefix_noncore_budget Ret C keepEarly rank
    have total := sharp_local_noncore_debit_total strict ho f6 cut
    change (∑ x : ClockSite c,D x)=cut.val-finrank K (G.map
      (restrictStageColumns (Finset.Iio cut))) at total
    change (6+r)+finrank K (G.map (restrictStageColumns (Finset.Iio cut))) ≤ cut.val-1 at bound
    rw [total]
    omega
  have upper := Finset.sum_le_sum (s:=(Finset.univ:Finset (ClockSite c))) (fun x _=>pointwise x)
  have originCap : (∑ x : ClockSite c,if (x:K)=0 then (1:ℕ) else 0)≤1 := by
    simpa only [Finset.mem_singleton,Finset.card_singleton] using finite_injective_label_indicator_le
      (fun x : ClockSite c=>(x:K)) Subtype.val_injective ({0}:Finset K)
  have markCap := finite_injective_label_indicator_le (fun x : ClockSite c=>(x:K))
    Subtype.val_injective Marks
  simp only [Finset.sum_add_distrib] at upper
  change 6+r ≤ Marks.card
  omega

#print axioms actual_spread_delayed_coprime_local_event_debit
#print axioms actual_spread_delayed_coprime_event_budget
end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
