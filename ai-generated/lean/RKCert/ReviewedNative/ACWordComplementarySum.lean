module

public import RKCert.ReviewedNative.ACWordComplementaryStep
public import RKCert.ReviewedNative.Chronological.IntervalRankCharge
import RKCert.ReviewedNative.NonsingularACWordStageFloor
import Lean.Elab.Tactic.Omega

public section

/-! # Sum complementary losses on disjoint physical grade intervals -/

namespace RKResearch.Certified.Graded

open Module Reverse Chronological
open scoped BigOperators

variable {K : Type*} [Field K] {s p z : ℕ}
    {A : Matrix (Fin s) (Fin s) K} {b : Fin s → K}

private theorem forward_rank_mono :
    Monotone (fun i => finrank K (acWordZeroSpace A i)) :=
  fun _ _ le => Submodule.finrank_mono (acWordZeroSpace_mono A le)

private theorem rear_rank_mono :
    Monotone (fun i => finrank K (reverseWordDefect A b i)) := by
  apply monotone_nat_of_le_succ
  intro n
  apply Submodule.finrank_mono
  cases n with
  | zero => exact bot_le
  | succ n => exact adjointFlag_le_succ (monomialCredit A b) n

/-- Add any simultaneous rank charges, provided their grade intervals
on each flag separately are disjoint. Neither schedule has to be sorted,
and either interval can be empty. -/
theorem HasACWordOrder.dirk_stage_lower_of_disjoint_charges {I : Type*}
    (ho : HasACWordOrder p A b) (ha : A.IsLowerTriangular) (hp : 4 ≤ p)
    (T : Finset I) (fl fu rl ru gain : I → ℕ)
    (front : ∀ i ∈ T, 2 ≤ fl i ∧ fl i ≤ fu i ∧ fu i ≤ p/2)
    (rear : ∀ i ∈ T, 1+p%2 ≤ rl i ∧ rl i ≤ ru i ∧ ru i ≤ (p-1)/2)
    (front_sep : (↑T : Set I).Pairwise (fun i j => fu i ≤ fl j ∨ fu j ≤ fl i))
    (rear_sep : (↑T : Set I).Pairwise (fun i j => ru i ≤ rl j ∨ ru j ≤ rl i))
    (paid : ∀ i ∈ T, gain i ≤
      (finrank K (acWordZeroSpace A (fu i)) - finrank K (acWordZeroSpace A (fl i))) +
      (finrank K (reverseWordDefect A b (ru i)) - finrank K (reverseWordDefect A b (rl i)))) :
    (p-1)/2+2 + ∑ i ∈ T, gain i ≤ s := by
  let v := (p-1)/2
  let F (i : ℕ) := finrank K (acWordZeroSpace A i)
  let R (i : ℕ) := finrank K (reverseWordDefect A b i)
  have fm : Monotone F := forward_rank_mono
  have rm : Monotone R := rear_rank_mono
  have tF := sum_interval_gains_le fm T fl fu (by omega : 2 ≤ p/2) front front_sep
  have tR := sum_interval_gains_le rm T rl ru (by unfold v; omega : 1+p%2 ≤ v) rear rear_sep
  have lower :
      (∑ i ∈ T, gain i) ≤ (∑ i ∈ T, (F (fu i) - F (fl i))) + ∑ i ∈ T, (R (ru i) - R (rl i)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum paid
  have mid := ho.physical_rank_budget (q:=p/2) (n:=v-1) (e:=0) (r:=p%2)
    (by decide) (fun i j h => ha (by simpa using h))
    (by omega) (by unfold v; omega) (by omega) (by omega)
  simp only [Nat.sub_zero, Nat.reduceAdd] at mid
  change p/2+1+p%2 + F (p/2) + R (v-1+1) ≤ s + F 2 + R (p%2+1) at mid
  rw [show v-1+1 = v by unfold v; omega, Nat.add_comm (p%2) 1] at mid
  have q0 := fm (by omega : 2 ≤ p/2)
  have v0 := rm (by unfold v; omega : 1+p%2 ≤ v)
  change v+2 + _ ≤ s
  unfold v at mid v0 tR ⊢
  omega

/-- Finite sum of clipped complementary credits. A pair can borrow at most
its two-grade interval on each flag, and the orders of the pairs in the two
flags may differ arbitrarily. -/
theorem HasACWordOrder.dirk_complementary_stage_sum {I : Type*}
    (ho : HasACWordOrder p A b) (ha : A.IsLowerTriangular) (hp : 4 ≤ p)
    (hz : (zeroDiagonalSites A Finset.univ).card ≤ z)
    (T : Finset I) (f r : I → ℕ)
    (front : ∀ i ∈ T, 2 ≤ f i ∧ f i+2 ≤ p/2)
    (rear : ∀ i ∈ T, 1+p%2 ≤ r i ∧ r i+2 ≤ (p-1)/2)
    (front_sep : (↑T : Set I).Pairwise (fun i j => f i+2 ≤ f j ∨ f j+2 ≤ f i))
    (rear_sep : (↑T : Set I).Pairwise (fun i j => r i+2 ≤ r j ∨ r j+2 ≤ r i))
    (pay : ∀ i ∈ T, f i+r i+max (f i) (r i)+2 ≤ p) :
    (p-1)/2+2 + ∑ i ∈ T, (f i+r i+2-z) ≤ s := by
  apply ho.dirk_stage_lower_of_disjoint_charges ha hp T f (fun i => f i+2)
    r (fun i => r i+2) (fun i => f i+r i+2-z)
    (fun i hi => ⟨(front i hi).1, Nat.le_add_right .., (front i hi).2⟩)
    (fun i hi => ⟨(rear i hi).1, Nat.le_add_right .., (rear i hi).2⟩) front_sep rear_sep
  intro i hi
  have joint := ho.complementary_two_grade_step ha (pay i hi)
  omega

/-- Pair consecutive two-grade increments in opposite orders. This closed
form is independent of any grid search or optimization. -/
theorem HasACWordOrder.dirk_complementary_pair_floor
    (ho : HasACWordOrder p A b) (ha : A.IsLowerTriangular) (hp : 4 ≤ p)
    (hz : (zeroDiagonalSites A Finset.univ).card ≤ z) :
    (p-1)/2+2 + ((p/2-2)/2) * ((p-1)/2+2-z) ≤ s := by
  let v := (p-1)/2
  let m := (p/2-2)/2
  let f (i : ℕ) := 2+2*i
  let r (i : ℕ) := v-2-2*i
  have fpay (i : ℕ) (hi : i ∈ Finset.range m) : 2 ≤ f i ∧ f i+2 ≤ p/2 := by
    have := Finset.mem_range.mp hi
    unfold f m at *
    omega
  have rpay (i : ℕ) (hi : i ∈ Finset.range m) : 1+p%2 ≤ r i ∧ r i+2 ≤ v := by
    have := Finset.mem_range.mp hi
    unfold r m v at *
    omega
  have equal (i : ℕ) (hi : i ∈ Finset.range m) : f i + r i = v := by
    have := Finset.mem_range.mp hi
    unfold f r m v at *
    omega
  have pF : (↑(Finset.range m) : Set ℕ).Pairwise (fun i j => f i+2 ≤ f j ∨ f j+2 ≤ f i) := by
    intro i _ j _ ne
    unfold f
    omega
  have pR : (↑(Finset.range m) : Set ℕ).Pairwise (fun i j => r i+2 ≤ r j ∨ r j+2 ≤ r i) := by
    intro i hi j hj ne
    have e := equal i hi
    have e' := equal j hj
    unfold f at e e'
    omega
  have h := ho.dirk_complementary_stage_sum ha hp hz (Finset.range m) f r fpay rpay pF pR
    (fun i hi => by
      rw [equal i hi]
      have m_le : max (f i) (r i) ≤ v-1 :=
        max_le (by have := (fpay i hi).2; unfold v; omega)
          (by have := (rpay i hi).2; omega)
      unfold v at *
      omega)
  have sum : (∑ i ∈ Finset.range m, (f i+r i+2-z)) = m*(v+2-z) := by
    calc
      _ = ∑ _i ∈ Finset.range m, (v+2-z) := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [equal i hi]
      _ = _ := by simp
  rw [sum] at h
  exact h

/-- The same fixed-schedule floor over rings, charging all possibly
nonunit sites. Merely bounding literal zeros in the ring is insufficient. -/
theorem HasACWordOrder.dirk_complementary_pair_floor_ring
    {R : Type*} [CommRing R] [Nontrivial R]
    {T : Matrix (Fin s) (Fin s) R} {w : Fin s → R}
    (ho : HasACWordOrder p T w) (ha : T.IsLowerTriangular) (hp : 4 ≤ p)
    (S : Finset (Fin s)) (units : ∀ i ∉ S, IsUnit (T i i)) (cap : S.card ≤ z) :
    (p-1)/2+2 + ((p/2-2)/2) * ((p-1)/2+2-z) ≤ s :=
  ho.of_fields_of_unit_diagonal_off ha S units
    (fun _ _ _ _ order tri zeros => order.dirk_complementary_pair_floor tri hp (zeros.trans cap))

end RKResearch.Certified.Graded
