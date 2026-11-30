module
public import ERK12WidthEighteenClockMarkState
public import ERKNativeClockBlockEventSet
import Mathlib.Tactic.NormNum

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen
open RKResearch Reverse Module Polynomial RKCert.Endpoint RKCert.OneEscape ERK11BudgetFive
open ERK12.CardinalPair
open scoped Matrix Classical
noncomputable section
variable {K : Type*} [Field K]
variable {A : Matrix (Fin 18) (Fin 18) K} {b : Fin 18→K}

def sharpFixedOpeningEventData (M : Finset K) (z : K→K) (w : Fin 18→K)
    (a : K) : Fin 18→K := if a ∈ M then 1-z a • w else w

def sharpFixedOpeningEvents (A : Matrix (Fin 18) (Fin 18) K) (b w : Fin 18→K)
    (M : Finset K) (z : K→K) (n : Fin 18) : Finset K :=
  clockBlockEventSet (nodes A) (sharpRawAnchoredBalanced A b) (sharpFixedOpeningEventData M z w) n.val

theorem mem_sharp_fixed_opening_event_model
    {w : Fin 18→K} {M : Finset K} {z : K→K} {n : Fin 18} {a : K} (ha : a ∈ M) :
    a ∈ sharpFixedOpeningEvents A b w M z n ↔
      ¬blockMatch (nodes A) (1-z a • w) (sharpRawAnchoredBalanced A b) a n.val := by
  rw [sharpFixedOpeningEvents,mem_clock_block_event_set,sharpFixedOpeningEventData,if_pos ha]

theorem mem_sharp_fixed_opening_event_foreign
    {w : Fin 18→K} {M : Finset K} {z : K→K} {n : Fin 18} {a : K} (ha : a ∉ M) :
    a ∈ sharpFixedOpeningEvents A b w M z n ↔
      ¬blockMatch (nodes A) w (sharpRawAnchoredBalanced A b) a n.val := by
  rw [sharpFixedOpeningEvents,mem_clock_block_event_set,sharpFixedOpeningEventData,if_neg ha]

/-- One fixed measured opening supplies the same ratio for every
later prefix. By exact event definition, at any later prefix
either the tied model survives or its two reads are independent.
Nonmodel head marks include numeric zero literally. -/
theorem sharp_fixed_opening_state_at_later_prefix
    {w : Fin 18→K} {M : Finset K} {z : K→K} {base n : Fin 18} (le : base ≤ n)
    (opens : ∀ a ∈ M,
      blockMatch (nodes A) (1-z a • w) (sharpRawAnchoredBalanced A b) a base.val ∧
      ¬blockMatch (nodes A) w (sharpRawAnchoredBalanced A b) a base.val) :
    SharpClockMarkState A b w n M (sharpFixedOpeningEvents A b w M z n) z := by
  refine ⟨?_,?_,?_,?_⟩
  · intro a aM event
    obtain ⟨tie,read⟩ := opens a aM
    exact first_tie_failure_forces_independent_read le tie read
      ((mem_sharp_fixed_opening_event_model aM).mp event)
  · intro a aM no
    refine ⟨not_not.mp (fun bad=>no ((mem_sharp_fixed_opening_event_model aM).mpr bad)),?_⟩
    intro h
    exact (opens a aM).2 (blockMatch_of_earlier_prefix le h)
  · intro a event aM
    exact (mem_sharp_fixed_opening_event_foreign aM).mp event
  · intro a no aM
    exact not_not.mp (fun h=>no ((mem_sharp_fixed_opening_event_foreign aM).mpr h))

theorem sharp_open_initial_events_avoid_models
    {w : Fin 18→K} {M : Finset K} {z : K→K} {base : Fin 18}
    (opens : ∀ a ∈ M,blockMatch (nodes A) (1-z a • w) (sharpRawAnchoredBalanced A b) a base.val) :
    ∀ a ∈ M,a ∉ sharpFixedOpeningEvents A b w M z base :=
  fun a ha e=>(mem_sharp_fixed_opening_event_model ha).mp e (opens a ha)

theorem sharp_fixed_event_next_literal_step
    {w : Fin 18→K} {M : Finset K} {z : K→K} {base cut : Fin 18}
    (order : base ≤ cut)
    (more : sharpFixedOpeningEvents A b w M z cut ≠ sharpFixedOpeningEvents A b w M z base) :
    ∃ (i o : Fin 18),base ≤ i ∧ o ≤ cut ∧ o.val=i.val+1 ∧
      sharpFixedOpeningEvents A b w M z i=sharpFixedOpeningEvents A b w M z base ∧
      nodes A i ∉ sharpFixedOpeningEvents A b w M z i ∧
      sharpFixedOpeningEvents A b w M z o=insert (nodes A i) (sharpFixedOpeningEvents A b w M z i) :=
  clock_block_event_set_next_step order more

variable [CharZero K]

/-- The actual Q=0 bound charges at most one nonzero foreign mark.
The only additional possible initial mark is the genuine numeric
origin, even if the original head is dormant there. -/
theorem actual_rank_four_qzero_initial_event_count
    {w : Fin 18→K} {M : Finset K} {z : K→K} {base cut : Fin 18} (le : base ≤ cut)
    (model : ∀ a : K,a ∈ M ↔ originalLobattoClockD a=0)
    (rank : finrank K (sharpRawAnchoredBalanced A b)+4=5)
    {g η : Fin 18→K} {α : K} (core : g ∈ sharpRawAnchoredBalanced A b) (late : LateAt cut.val η)
    (Qzero : unitSixModel A=sharpNormalizedTerminal b+g+α • η)
    (opens : ∀ a ∈ M,blockMatch (nodes A) (1-z a • w) (sharpRawAnchoredBalanced A b) a base.val) :
    (sharpFixedOpeningEvents A b w M z base).card ≤ 2 := by
  let B := sharpFixedOpeningEvents A b w M z base
  have cap := actual_qzero_distinct_nonzero_foreign_le_core_rank core late Qzero (B.erase 0) (by
    intro a ha
    obtain ⟨a0,aB⟩ := Finset.mem_erase.mp ha
    have ma : a ∉ M := fun h=>sharp_open_initial_events_avoid_models opens a h aB
    have no := (mem_sharp_fixed_opening_event_foreign ma).mp aB
    obtain ⟨i,early,label⟩ := event_clock_has_actual_measured_row no
    exact ⟨a0,fun D=>ma ((model a).mpr D),i,early.trans_le le,label⟩)
  change (B.erase 0).card ≤ finrank K (sharpRawAnchoredBalanced A b) at cap
  change B.card ≤ 2
  by_cases z0 : (0:K) ∈ B
  · rw [Finset.card_erase_of_mem z0] at cap
    omega
  · rw [Finset.erase_eq_of_notMem z0] at cap
    omega

/-- At an actually completed measured model fibre, the old
opening tie fails even if it is tested with coefficient zero. -/
theorem actual_completed_model_is_sharp_event
    (strict : ∀ i j,i ≤ j→A i j=0) (ho : HasOrder 12 A b) (f6 : WidthPureRank A 6=7)
    (allRaw : zeroSpace A 5 ≤ ghostSpace b) (n : Fin 18)
    {η : Fin 18→K} (late : LateAt n.val η) (line : zeroSpace A 6=sharpRawSextic A b ⊔ K∙η)
    {r : ℕ} {w : Fin 18→K}
    (head : sharpForwardClockSpread A=
      chain (diag (nodes A)) (sharpRawAnchoredBalanced A b) w (r+1))
    {M : Finset K} (z : K→K)
    (x : ClockSite (nodes A)) (xm : (x:K) ∈ M) (complete : 2 ≤ sharpLocalNoncoreDebit A b n x) :
    (x:K) ∈ sharpFixedOpeningEvents A b w M z n := by
  apply (mem_sharp_fixed_opening_event_model xm).mpr
  intro tie
  have indep := (actual_all_raw_local_completion_iff strict ho f6 allRaw n late line head x).mp complete
  apply (one_ne_zero : (1:K) ≠ 0)
  apply (indep 1 (-z (x:K)) ?_).1
  rwa [one_smul,neg_smul,←sub_eq_add_neg]

#print axioms sharp_fixed_opening_state_at_later_prefix
#print axioms actual_rank_four_qzero_initial_event_count
#print axioms actual_completed_model_is_sharp_event
end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
