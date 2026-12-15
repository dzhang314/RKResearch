module

public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Lean.Elab.Tactic.Omega

public section

/-! # Disjoint grade intervals charge a monotone rank only once -/

namespace RKResearch.Certified.Graded.Chronological

open scoped BigOperators

private theorem sum_succ_sub_eq {D : ℕ → ℕ} (mono : Monotone D) {a b : ℕ} (ab : a ≤ b) :
    ∑ j ∈ Finset.Ico a b, (D (j+1) - D j) = D b - D a := by
  have cut : Finset.range b \ Finset.range a = Finset.Ico a b := by
    ext j
    simp [Finset.mem_Ico, and_comm]
  have sum := Finset.sum_sdiff (s₁ := Finset.range a)
    (f := fun j => D (j+1) - D j) (Finset.range_mono ab)
  rw [cut, Finset.sum_range_tsub mono, Finset.sum_range_tsub mono] at sum
  have lo := mono (Nat.zero_le a)
  have hi := mono ab
  omega

/-- A finite collection can charge intervals in any order, provided they
do not overlap. Endpoints of adjoining intervals may coincide. -/
theorem sum_interval_gains_le {I : Type*} {D : ℕ → ℕ} (mono : Monotone D)
    (T : Finset I) (lo hi : I → ℕ) {a b : ℕ} (ab : a ≤ b)
    (within : ∀ i ∈ T, a ≤ lo i ∧ lo i ≤ hi i ∧ hi i ≤ b)
    (separate : (↑T : Set I).Pairwise (fun i j => hi i ≤ lo j ∨ hi j ≤ lo i)) :
    (∑ i ∈ T, (D (hi i) - D (lo i))) ≤ D b - D a := by
  let S (i : I) := Finset.Ico (lo i) (hi i)
  have dis : (↑T : Set I).PairwiseDisjoint S := by
    intro i mi j mj ne
    have apart := separate mi mj ne
    apply Finset.disjoint_left.mpr
    intro k ik jk
    have l := Finset.mem_Ico.mp ik
    have r := Finset.mem_Ico.mp jk
    omega
  have sub : T.biUnion S ⊆ Finset.Ico a b := by
    intro j hj
    obtain ⟨i, hi, hj⟩ := Finset.mem_biUnion.mp hj
    have m := Finset.mem_Ico.mp hj
    have w := within i hi
    exact Finset.mem_Ico.mpr ⟨w.1.trans m.1, m.2.trans_le w.2.2⟩
  calc
    _ = ∑ i ∈ T, ∑ j ∈ S i, (D (j+1) - D j) := by
      apply Finset.sum_congr rfl
      intro i hi
      exact (sum_succ_sub_eq mono (within i hi).2.1).symm
    _ = ∑ j ∈ T.biUnion S, (D (j+1) - D j) := (Finset.sum_biUnion dis).symm
    _ ≤ ∑ j ∈ Finset.Ico a b, (D (j+1) - D j) :=
      Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)
    _ = _ := sum_succ_sub_eq mono ab

end RKResearch.Certified.Graded.Chronological
