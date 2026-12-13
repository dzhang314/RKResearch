module

public import RKCert.ReviewedNative.Chronological.ERKTwoJumpConditional
public import RKCert.ReviewedNative.ReverseFlag

import RKCert.ReviewedNative.TerminalCapacity
import Lean.Elab.Tactic.Omega

@[expose] public section

/-! # Structural extra stage from a paid six-dimensional reverse space

The zero-first-seed branch consumes a separate native backward lemma.
This file shares the forward defect count with the 2p−6 theorem.
-/
namespace RKResearch.Certified.Graded

open RKResearch Module Reverse

variable {K : Type*} [Field K] {s p : ℕ}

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
  by_cases first : firstSeed A b = 0
  · obtain ⟨D6, rd6, paid⟩ := d6 first
    have front := treeSpace_two_jump_count strict ho (by omega) base (q:=7) (j:=p-7)
      (by omega) (by omega) (by omega) (by omega) (by omega)
    have back := Submodule.finrank_mono paid
    have card := finrank_annih (treeSpace A (p-7))
    rw [Fintype.card_fin] at card
    omega
  · have front := treeSpace_two_jump_count strict ho (by omega) base (q:=5) (j:=p-5)
      (by omega) (by omega) (by omega) (by omega) (by omega)
    have back := backward_count strict ho (p-5) 3 (by omega)
    rw [first_dim_one first] at back
    omega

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
  obtain ⟨t, last⟩ := exists_lastActive ho (by omega)
  let hk : t.val+1 ≤ s := Nat.succ_le_of_lt t.isLt
  have st := prefix_strict_lower strict hk
  have ord := prefix_hasOrder_of_suffix_zero strict ho hk
    (fun i hi => last.after i (by change t.val < i.val; omega))
  have live : (b ∘ Fin.castLE hk) (Fin.last t.val) ≠ 0 := by
    change b (Fin.castLE hk (Fin.last t.val)) ≠ 0
    have eq : Fin.castLE hk (Fin.last t.val) = t := Fin.ext rfl
    exact eq.symm ▸ last.live
  exact (order_two_mul_sub_five_le_stages_of_base_of_back_six st ord hp
    (base st ord) (d6 st ord live)).trans hk

end RKResearch.Certified.Graded
