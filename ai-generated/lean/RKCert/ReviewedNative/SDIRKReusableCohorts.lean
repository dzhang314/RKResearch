module

public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Lean.Elab.Tactic.Omega

@[expose] public section

/-! # Selection from nonconsuming chronological cohorts

The lifetime and required number of copies can change from one lift
to the next. Different cohorts are disjoint, but selecting an old row
does not remove it from later eligibility windows.
-/

namespace RKResearch.Certified.SDIRKReusableCohorts

open scoped BigOperators

/-- Lifetime is paid at the birth step; eligibility also requires
that the cohort really belongs to the old tableau. -/
def eligibleCohorts (life : ℕ → ℕ) (start n : ℕ) : Finset ℕ :=
  (Finset.Ico start n).filter (fun birth => n ≤ birth+life birth)

theorem mem_eligibleCohorts {life : ℕ → ℕ} {start n birth : ℕ} :
    birth ∈ eligibleCohorts life start n ↔ start ≤ birth ∧ birth < n ∧ n ≤ birth+life birth := by
  simp only [eligibleCohorts, Finset.mem_filter, Finset.mem_Ico, and_assoc]

/-- A uniformly paid recent window is contained in the actual
eligibility set even when different cohorts have different lifetimes. -/
theorem recent_subset_eligible {life : ℕ → ℕ} {start n window : ℕ}
    (head : start+window ≤ n)
    (durable : ∀ m ∈ Finset.Ico (n-window) n, window ≤ life m) :
    Finset.Ico (n-window) n ⊆ eligibleCohorts life start n := by
  intro m hm
  have ⟨lo,hi⟩ := Finset.mem_Ico.mp hm
  have cap := durable m hm
  exact mem_eligibleCohorts.mpr ⟨by omega, hi, by omega⟩

/-- Uniformly many marked rows in a certified recent window pay at
least the window length times the per-cohort supply. This is only a
capacity count; distinctness is used separately to select rows. -/
theorem recent_eligible_capacity {ι : Type*} (mark : ℕ → Finset ι)
    {life : ℕ → ℕ} {start n window supply : ℕ}
    (head : start+window ≤ n)
    (durable : ∀ m ∈ Finset.Ico (n-window) n, window ≤ life m)
    (size : ∀ m ∈ Finset.Ico (n-window) n, supply ≤ (mark m).card) :
    window*supply ≤ ∑ m ∈ eligibleCohorts life start n, (mark m).card := by
  calc
    _ = ∑ _m ∈ Finset.Ico (n-window) n, supply := by
      rw [Finset.sum_const, Nat.nsmul_eq_mul, Nat.card_Ico,
        Nat.sub_sub_self (show window ≤ n by omega)]
    _ ≤ ∑ m ∈ Finset.Ico (n-window) n, (mark m).card := Finset.sum_le_sum size
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (recent_subset_eligible head durable)
      (fun _ _ _ => Nat.zero_le _)

/-- A finite eligible set may be chosen independently at every step.
The supplied capacities are checked for both warmup and steady steps
(take demand zero when no copies are wanted). There is no distinctness
requirement between choices made for different steps. -/
theorem exists_nonconsuming_schedule {Step Cohort Row : Type*} [DecidableEq Row]
    (mark : Cohort → Finset Row) (eligible : Step → Finset Cohort) (demand : Step → ℕ)
    (disjoint : ∀ n, (↑(eligible n) : Set Cohort).PairwiseDisjoint mark)
    (capacity : ∀ n, demand n ≤ ∑ m ∈ eligible n, (mark m).card) :
    ∃ choose : Step → Finset Row, ∀ n,
      choose n ⊆ (eligible n).biUnion mark ∧ (choose n).card = demand n := by
  classical
  have avail (n : Step) : ∃ chosen ⊆ (eligible n).biUnion mark, chosen.card = demand n := by
    apply Finset.exists_subset_card_eq
    rw [Finset.card_biUnion (disjoint n)]
    exact capacity n
  exact ⟨fun n => Classical.choose (avail n), fun n => Classical.choose_spec (avail n)⟩

/-- This count assumes the planned copies were removed literally. It
does not assert that the required tableau or local rows exist. -/
theorem retained_stage_increment {n fresh : ℕ} (room : fresh ≤ n) :
    2*n-(n-fresh) = n+fresh := by omega

end RKResearch.Certified.SDIRKReusableCohorts
