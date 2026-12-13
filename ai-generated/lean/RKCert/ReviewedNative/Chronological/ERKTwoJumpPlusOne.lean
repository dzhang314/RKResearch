module

public import RKCert.ReviewedNative.Chronological.ERKTwoJumpConditional
public import RKCert.ReviewedNative.ReverseFlag

import RKCert.ReviewedNative.GradedPrefix
import RKCert.ReviewedNative.EndpointAdjoint
import Lean.Elab.Tactic.Omega

@[expose] public section

/-! # Structural extra stage from a paid six-dimensional reverse space

The zero-first-seed branch consumes a separate native backward lemma.
This file shares the forward defect count with the 2p−6 theorem.
-/
namespace RKResearch.Certified.Graded

open RKResearch Module Reverse

variable {K : Type*} [Field K] {s p : ℕ}

/-- Forward tree-space rank at the late cuts used by the ordinary extra-stage
argument. The same extra count is available at both ends of that window. -/
def LateForwardRankBound (A : Matrix (Fin s) (Fin s) K) (p extra : ℕ) : Prop :=
  ∀ q : ℕ, 5 ≤ q → q ≤ 7 →
    q+1+5+2*(p-q-5)+extra ≤ finrank K (treeSpace A (p-q))

/- Count four reverse rows at the later cut when the first seed is nonzero.
Otherwise use six reverse rows with the earlier, wider forward band. -/
private theorem order_two_mul_sub_five_add_le_stages_of_late_front_of_back_six
    {extra : ℕ} {A : Matrix (Fin (s+1)) (Fin (s+1)) K} {b : Fin (s+1) → K}
    (strict : ∀ i j, i ≤ j → A i j = 0) (ho : HasOrder p A b) (hp : 14 ≤ p)
    (front : LateForwardRankBound A p extra)
    (d6 : firstSeed A b = 0 →
      ∃ D6 : Submodule K (Fin (s+1) → K),
        6 ≤ finrank K D6 ∧ D6 ≤ annih (treeSpace A (p-7))) :
    2*p-5+extra ≤ s+1 := by
  by_cases first : firstSeed A b = 0
  · obtain ⟨D6, rd6, paid⟩ := d6 first
    have f := front 7 (by decide) (by decide)
    have back := Submodule.finrank_mono paid
    have card := finrank_annih (treeSpace A (p-7))
    rw [Fintype.card_fin] at card
    omega
  · have f := front 5 (by decide) (by decide)
    have back := backward_count strict ho (p-5) 3 (by omega)
    rw [first_dim_one first] at back
    omega

private theorem lateForwardRankBound_of_base
    {A : Matrix (Fin (s+1)) (Fin (s+1)) K} {b : Fin (s+1) → K}
    (strict : ∀ i j, i ≤ j → A i j = 0) (ho : HasOrder p A b) (hp : 14 ≤ p)
    (base : 5 ≤ finrank K (zeroSpace A 5)) : LateForwardRankBound A p 0 := by
  intro q q5 q7
  simpa only [Nat.add_zero] using treeSpace_two_jump_count strict ho (by omega) base
    (q:=q) (j:=p-q) (by omega) (by omega) (by omega) (by omega) (by omega)

/-- Count four reverse rows at the later cut when the first seed is nonzero.
Otherwise use six reverse rows with the earlier, wider forward band. -/
theorem order_two_mul_sub_five_le_stages_of_base_of_back_six
    {A : Matrix (Fin (s+1)) (Fin (s+1)) K} {b : Fin (s+1) → K}
    (strict : ∀ i j, i ≤ j → A i j = 0) (ho : HasOrder p A b) (hp : 14 ≤ p)
    (base : 5 ≤ finrank K (zeroSpace A 5))
    (d6 : firstSeed A b = 0 →
      ∃ D6 : Submodule K (Fin (s+1) → K),
        6 ≤ finrank K D6 ∧ D6 ≤ annih (treeSpace A (p-7))) :
    2*p-5 ≤ s+1 := by
  simpa only [Nat.add_zero] using
    order_two_mul_sub_five_add_le_stages_of_late_front_of_back_six strict ho hp
      (lateForwardRankBound_of_base strict ho hp base) d6

/-- Apply the shared late-cut count at the last nonzero output. -/
theorem order_two_mul_sub_five_add_le_stages_of_late_front
    {extra : ℕ} {A : Matrix (Fin s) (Fin s) K} {b : Fin s → K}
    (strict : ∀ i j, i ≤ j → A i j = 0) (ho : HasOrder p A b) (hp : 14 ≤ p)
    (front : ∀ {n : ℕ} {B : Matrix (Fin (n+1)) (Fin (n+1)) K}
      {w : Fin (n+1) → K}, (∀ i j, i ≤ j → B i j = 0) →
      HasOrder p B w → LateForwardRankBound B p extra)
    (d6 : ∀ {n : ℕ} {B : Matrix (Fin (n+1)) (Fin (n+1)) K}
      {w : Fin (n+1) → K}, (∀ i j, i ≤ j → B i j = 0) →
      HasOrder p B w → w (Fin.last n) ≠ 0 → firstSeed B w = 0 →
      ∃ D6 : Submodule K (Fin (n+1) → K),
        6 ≤ finrank K D6 ∧ D6 ≤ annih (treeSpace B (p-7))) :
    2*p-5+extra ≤ s := by
  obtain ⟨t, last⟩ := exists_lastActive ho (by omega)
  let hk : t.val+1 ≤ s := Nat.succ_le_of_lt t.isLt
  have st := prefix_strict_lower strict hk
  have ord := hasOrder_prefix_of_suffix_zero strict ho hk
    (fun i hi => last.after i (by change t.val < i.val; omega))
  have live : (b ∘ Fin.castLE hk) (Fin.last t.val) ≠ 0 := by
    change b (Fin.castLE hk (Fin.last t.val)) ≠ 0
    have eq : Fin.castLE hk (Fin.last t.val) = t := Fin.ext rfl
    exact eq.symm ▸ last.live
  exact (order_two_mul_sub_five_add_le_stages_of_late_front_of_back_six st ord hp
    (front st ord) (d6 st ord live)).trans hk

/-- Terminate at the last nonzero output before invoking the backward
lemma. Strictness and order pass to the prefix; neither the first seed
nor the grade-five rank has to be transferred from the original tableau. -/
theorem order_two_mul_sub_five_le_stages_of_paid
    {A : Matrix (Fin s) (Fin s) K} {b : Fin s → K}
    (strict : ∀ i j, i ≤ j → A i j = 0) (ho : HasOrder p A b) (hp : 14 ≤ p)
    (base : ∀ {n : ℕ} {B : Matrix (Fin (n+1)) (Fin (n+1)) K}
      {w : Fin (n+1) → K}, (∀ i j, i ≤ j → B i j = 0) →
      HasOrder p B w → 5 ≤ finrank K (zeroSpace B 5))
    (d6 : ∀ {n : ℕ} {B : Matrix (Fin (n+1)) (Fin (n+1)) K}
      {w : Fin (n+1) → K}, (∀ i j, i ≤ j → B i j = 0) →
      HasOrder p B w → w (Fin.last n) ≠ 0 → firstSeed B w = 0 →
      ∃ D6 : Submodule K (Fin (n+1) → K),
        6 ≤ finrank K D6 ∧ D6 ≤ annih (treeSpace B (p-7))) :
    2*p-5 ≤ s := by
  simpa only [Nat.add_zero] using
    order_two_mul_sub_five_add_le_stages_of_late_front strict ho hp
      (fun st ord => lateForwardRankBound_of_base st ord hp (base st ord)) d6

end RKResearch.Certified.Graded
