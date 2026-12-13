module

public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-! Consecutive blocks for the square chronological window. -/

@[expose] public section

namespace RKResearch.Certified.Graded.Chronological.LargeWindow

/-- Cut number zero starts at zero; cut number 2*k ends at the window size.
Interior cuts step by 2*k+1 after the initial block of size k+1. -/
def blockCut (k j : ℕ) : ℕ :=
  min (4 * k * k) ((2 * k + 1) * j - k)

@[simp] theorem blockCut_zero (k : ℕ) : blockCut k 0 = 0 := by
  simp [blockCut]

private theorem mul_final (k : ℕ) :
    (2 * k + 1) * (2 * k) = 4 * k * k + 2 * k := by ring

@[simp] theorem blockCut_final (k : ℕ) : blockCut k (2 * k) = 4 * k * k := by
  unfold blockCut
  rw [mul_final]
  apply Nat.min_eq_left
  omega

theorem blockCut_mono (k : ℕ) : Monotone (blockCut k) := by
  intro i j hij
  unfold blockCut
  exact min_le_min le_rfl (Nat.sub_le_sub_right (Nat.mul_le_mul_left _ hij) _)

private theorem blockCut_interior {k j : ℕ} (hj : j < 2 * k) :
    blockCut k j = (2 * k + 1) * j - k := by
  unfold blockCut
  apply Nat.min_eq_right
  have h := Nat.mul_le_mul_left (2 * k + 1) (Nat.succ_le_of_lt hj)
  rw [Nat.mul_succ, mul_final] at h
  omega

/-- The block length, including both end blocks in the two-block window. -/
def blockSize (k : ℕ) (b : Fin (2 * k)) : ℕ :=
  if b.val = 0 ∨ b.val + 1 = 2 * k then k + 1 else 2 * k + 1

theorem blockCut_succ {k : ℕ} (hk : 0 < k) (b : Fin (2 * k)) :
    blockCut k (b.val + 1) = blockCut k b.val + blockSize k b := by
  have hb := b.isLt
  by_cases hz : b.val = 0
  · have hn : b.val + 1 < 2 * k := by omega
    rw [blockCut_interior hn]
    simp [blockSize, hz]
    omega
  · have hlo := Nat.mul_le_mul_left (2 * k + 1) (show 1 ≤ b.val by omega)
    rw [Nat.mul_one] at hlo
    by_cases hl : b.val + 1 = 2 * k
    · have h := congrArg ((2 * k + 1) * ·) hl
      rw [Nat.mul_add, Nat.mul_one, mul_final] at h
      rw [blockCut_interior hb, hl, blockCut_final]
      simp [blockSize, hl]
      omega
    · have hn : b.val + 1 < 2 * k := by omega
      rw [blockCut_interior hb, blockCut_interior hn, Nat.mul_add, Nat.mul_one]
      simp [blockSize, hz, hl]
      omega

/-- The half-open interval of coordinates for the given physical block. -/
def windowBlock (k : ℕ) (b : Fin (2 * k)) : Finset (Fin (4 * k * k)) :=
  Finset.univ.filter (fun i => blockCut k b.val ≤ i.val ∧ i.val < blockCut k (b.val + 1))

@[simp] theorem mem_windowBlock {k : ℕ} {b : Fin (2 * k)} {i : Fin (4 * k * k)} :
    i ∈ windowBlock k b ↔ blockCut k b.val ≤ i.val ∧ i.val < blockCut k (b.val + 1) := by
  simp [windowBlock]

theorem map_windowBlock (k : ℕ) (b : Fin (2 * k)) :
    (windowBlock k b).map Fin.valEmbedding =
      Finset.Ico (blockCut k b.val) (blockCut k (b.val + 1)) := by
  ext x
  simp only [Finset.mem_map, mem_windowBlock, Fin.valEmbedding_apply, Finset.mem_Ico]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact hi
  · intro hx
    have hcut : blockCut k (b.val + 1) ≤ 4 * k * k := min_le_left _ _
    exact ⟨⟨x, hx.2.trans_le hcut⟩, hx, rfl⟩

theorem card_windowBlock {k : ℕ} (hk : 0 < k) (b : Fin (2 * k)) :
    (windowBlock k b).card = blockSize k b := by
  have h := congrArg Finset.card (map_windowBlock k b)
  simpa only [Finset.card_map, Nat.card_Ico, blockCut_succ hk, Nat.add_sub_cancel_left] using h

/-- The same cardinality in the subtype used as a matrix index. -/
theorem card_windowBlock_subtype {k : ℕ} (hk : 0 < k) (b : Fin (2 * k)) :
    Fintype.card (windowBlock k b) = blockSize k b := by
  rw [Fintype.card_coe, card_windowBlock hk]

/-- An earlier block lies strictly before a later block in physical order. -/
theorem windowBlock_separated {k : ℕ} {a b : Fin (2 * k)} (hab : a < b)
    {i j : Fin (4 * k * k)} (hi : i ∈ windowBlock k a) (hj : j ∈ windowBlock k b) :
    i < j := by
  have hcut := blockCut_mono k (Nat.succ_le_of_lt (Fin.lt_def.mp hab))
  exact Fin.lt_def.mpr <|
    (mem_windowBlock.mp hi).2.trans_le (hcut.trans (mem_windowBlock.mp hj).1)

theorem windowBlock_disjoint {k : ℕ} {a b : Fin (2 * k)} (hab : a ≠ b) :
    Disjoint (windowBlock k a) (windowBlock k b) := by
  refine Finset.disjoint_left.mpr ?_
  intro i hai hbi
  rcases lt_or_gt_of_ne hab with h | h
  · exact (lt_irrefl i) (windowBlock_separated h hai hbi)
  · exact (lt_irrefl i) (windowBlock_separated h hbi hai)

/-- Every coordinate is in one and only one of the consecutive blocks. -/
theorem windowBlock_partition {k : ℕ} (i : Fin (4 * k * k)) :
    ∃! b : Fin (2 * k), i ∈ windowBlock k b := by
  have hex : ∃ j, i.val < blockCut k j :=
    ⟨2 * k, by simpa only [blockCut_final] using i.isLt⟩
  have hs := Nat.find_spec hex
  have hu := Nat.find_min' hex (show i.val < blockCut k (2 * k) by
    simpa only [blockCut_final] using i.isLt)
  have hp : 0 < Nat.find hex := by
    by_contra! hn
    rw [Nat.eq_zero_of_le_zero hn, blockCut_zero] at hs
    omega
  let b : Fin (2 * k) := ⟨Nat.find hex - 1, by omega⟩
  have hm : i ∈ windowBlock k b := by
    rw [mem_windowBlock]
    change blockCut k (Nat.find hex - 1) ≤ i.val ∧
        i.val < blockCut k (Nat.find hex - 1 + 1)
    refine ⟨le_of_not_gt (Nat.find_min hex (by omega)), ?_⟩
    simpa only [show Nat.find hex - 1 + 1 = Nat.find hex by omega] using hs
  refine ⟨b, hm, ?_⟩
  intro c hc
  by_contra hn
  exact (Finset.disjoint_left.mp (windowBlock_disjoint hn)) hc hm

end RKResearch.Certified.Graded.Chronological.LargeWindow
