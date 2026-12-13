module

public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-! Consecutive or separated blocks for a chronological window. -/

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

/-- The half-open interval of physical coordinates, shared by both layouts. -/
def coordinateInterval (n a b : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun i => a ≤ i.val ∧ i.val < b)

@[simp] theorem mem_coordinateInterval {n a b : ℕ} {i : Fin n} :
    i ∈ coordinateInterval n a b ↔ a ≤ i.val ∧ i.val < b := by
  simp [coordinateInterval]

theorem map_coordinateInterval {n a b : ℕ} (hb : b ≤ n) :
    (coordinateInterval n a b).map Fin.valEmbedding = Finset.Ico a b := by
  ext x
  simp only [Finset.mem_map, mem_coordinateInterval, Fin.valEmbedding_apply, Finset.mem_Ico]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact hi
  · intro hx
    exact ⟨⟨x, hx.2.trans_le hb⟩, hx, rfl⟩

theorem card_coordinateInterval {n a b : ℕ} (hb : b ≤ n) :
    (coordinateInterval n a b).card = b - a := by
  have h := congrArg Finset.card (map_coordinateInterval (a := a) hb)
  simpa only [Finset.card_map, Nat.card_Ico] using h

/-- The half-open interval of coordinates for the given physical block. -/
def windowBlock (k : ℕ) (b : Fin (2 * k)) : Finset (Fin (4 * k * k)) :=
  coordinateInterval (4 * k * k) (blockCut k b.val) (blockCut k (b.val + 1))

@[simp] theorem mem_windowBlock {k : ℕ} {b : Fin (2 * k)} {i : Fin (4 * k * k)} :
    i ∈ windowBlock k b ↔ blockCut k b.val ≤ i.val ∧ i.val < blockCut k (b.val + 1) :=
  mem_coordinateInterval

theorem map_windowBlock (k : ℕ) (b : Fin (2 * k)) :
    (windowBlock k b).map Fin.valEmbedding =
      Finset.Ico (blockCut k b.val) (blockCut k (b.val + 1)) :=
  map_coordinateInterval (min_le_left _ _)

theorem card_windowBlock {k : ℕ} (hk : 0 < k) (b : Fin (2 * k)) :
    (windowBlock k b).card = blockSize k b := by
  have hu : blockCut k (b.val + 1) ≤ 4 * k * k := min_le_left _ _
  rw [windowBlock, card_coordinateInterval hu, blockCut_succ hk, Nat.add_sub_cancel_left]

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

/-- Adjacent block starts are separated by one interior block and its gap. -/
def packedStride (q h : ℕ) : ℕ := 2 * q + 1 + h

/-- Width for two endpoint blocks, 2*k-2 interior blocks, and 2*k-1 gaps. -/
def requiredWidth (k q h : ℕ) : ℕ := packedStride q h * (2 * k - 1) + 1

/-- The beginning of block j. Natural subtraction gives the initial zero. -/
def packedStart (q h j : ℕ) : ℕ := packedStride q h * j - q

/-- The final block can absorb any extra width; other blocks leave a gap. -/
def packedStop (n k q h : ℕ) (b : Fin (2 * k)) : ℕ :=
  if b.val + 1 = 2 * k then n else packedStart q h (b.val + 1) - h

/-- The packed blocks are disjoint; gaps are deliberately not included. -/
def packedBlock (n k q h : ℕ) (b : Fin (2 * k)) : Finset (Fin n) :=
  coordinateInterval n (packedStart q h b.val) (packedStop n k q h b)

@[simp] theorem packedStart_zero (q h : ℕ) : packedStart q h 0 = 0 := by
  simp [packedStart]

theorem packedStart_mono (q h : ℕ) : Monotone (packedStart q h) := by
  intro i j hij
  exact Nat.sub_le_sub_right (Nat.mul_le_mul_left _ hij) _

private theorem packed_mul_ge {q h j : ℕ} (hj : 0 < j) :
    q + h ≤ packedStride q h * j := by
  have hmul := Nat.mul_le_mul_left (packedStride q h) (Nat.succ_le_of_lt hj)
  rw [Nat.mul_one] at hmul
  unfold packedStride at hmul ⊢
  omega

theorem packedStart_ge_gap {q h j : ℕ} (hj : 0 < j) : h ≤ packedStart q h j := by
  have hp := packed_mul_ge (q := q) (h := h) hj
  unfold packedStart
  omega

theorem packedStart_le_width {n k q h j : ℕ}
    (hn : requiredWidth k q h ≤ n) (hj : j < 2 * k) :
    packedStart q h j ≤ n := by
  have hm := Nat.mul_le_mul_left (packedStride q h) (show j ≤ 2 * k - 1 by omega)
  unfold requiredWidth at hn
  unfold packedStart
  omega

theorem packedStop_add_gap_nonlast {n k q h : ℕ} {b : Fin (2 * k)}
    (hl : b.val + 1 ≠ 2 * k) :
    packedStop n k q h b + h = packedStart q h (b.val + 1) := by
  unfold packedStop
  rw [ite_eq_right hl]
  exact Nat.sub_add_cancel (packedStart_ge_gap (Nat.succ_pos _))

theorem packedStop_add_gap_le {n k q h : ℕ} (hn : requiredWidth k q h ≤ n)
    {b : Fin (2 * k)} (hl : b.val + 1 ≠ 2 * k) :
    packedStop n k q h b + h ≤ n := by
  rw [packedStop_add_gap_nonlast hl]
  exact packedStart_le_width hn (by have hb := b.isLt; omega)

theorem packedStop_le {n k q h : ℕ} (hn : requiredWidth k q h ≤ n)
    (b : Fin (2 * k)) : packedStop n k q h b ≤ n := by
  by_cases hl : b.val + 1 = 2 * k
  · simp [packedStop, hl]
  · have hs := packedStop_add_gap_le hn hl
    omega

/-- An earlier block's stop plus the full gap is at most a later start. -/
theorem packedStop_gap_le_start {n k q h : ℕ} {a b : Fin (2 * k)} (hab : a < b) :
    packedStop n k q h a + h ≤ packedStart q h b.val := by
  have hab' := Fin.lt_def.mp hab
  have hb := b.isLt
  have ha : a.val + 1 ≠ 2 * k := by omega
  rw [packedStop_add_gap_nonlast ha]
  exact packedStart_mono q h (Nat.succ_le_of_lt hab')

@[simp] theorem mem_packedBlock {n k q h : ℕ} {b : Fin (2 * k)} {i : Fin n} :
    i ∈ packedBlock n k q h b ↔ packedStart q h b.val ≤ i.val ∧
      i.val < packedStop n k q h b :=
  mem_coordinateInterval

theorem packedBlock_separated {n k q h : ℕ} {a b : Fin (2 * k)} (hab : a < b)
    {i j : Fin n} (hi : i ∈ packedBlock n k q h a) (hj : j ∈ packedBlock n k q h b) :
    i < j := by
  have hgap := packedStop_gap_le_start (n := n) (q := q) (h := h) hab
  have hv := (mem_packedBlock.mp hi).2
  have hw := (mem_packedBlock.mp hj).1
  exact Fin.lt_def.mpr (by omega)

theorem card_packedBlock_subtype {n k q h : ℕ} (hn : requiredWidth k q h ≤ n)
    (b : Fin (2 * k)) :
    Fintype.card (packedBlock n k q h b) = packedStop n k q h b - packedStart q h b.val := by
  rw [Fintype.card_coe, packedBlock, card_coordinateInterval (packedStop_le hn b)]

private theorem packedStop_first {n k q h : ℕ} (_hk : 0 < k) {b : Fin (2 * k)}
    (hf : b.val = 0) : packedStop n k q h b = q + 1 := by
  have hnlast : b.val + 1 ≠ 2 * k := by omega
  unfold packedStop
  rw [ite_eq_right hnlast, hf]
  simp only [Nat.zero_add, packedStart, Nat.mul_one, packedStride]
  omega

private theorem packedStop_interior {n k q h : ℕ} {b : Fin (2 * k)}
    (hf : b.val ≠ 0) (hl : b.val + 1 ≠ 2 * k) :
    packedStop n k q h b = packedStart q h b.val + (2 * q + 1) := by
  have hp := packed_mul_ge (q := q) (h := h) (Nat.pos_of_ne_zero hf)
  unfold packedStop
  rw [ite_eq_right hl]
  simp only [packedStart, Nat.mul_succ]
  unfold packedStride at hp ⊢
  omega

/-- The one constrained kernel at each endpoint has more than q coordinates. -/
theorem card_packedBlock_subtype_endpoint {n k q h : ℕ}
    (hk : 0 < k) (hn : requiredWidth k q h ≤ n) (b : Fin (2 * k))
    (hend : b.val = 0 ∨ b.val + 1 = 2 * k) :
    q + 1 ≤ Fintype.card (packedBlock n k q h b) := by
  rw [card_packedBlock_subtype hn]
  rcases hend with hf | hl
  · rw [packedStop_first hk hf, hf, packedStart_zero, Nat.sub_zero]
  · have hb : b.val = 2 * k - 1 := by omega
    have hp : q + h ≤ packedStride q h * b.val :=
      packed_mul_ge (by omega)
    have hw : packedStride q h * b.val + 1 ≤ n := by
      simpa only [requiredWidth, hb] using hn
    unfold packedStop packedStart
    rw [ite_eq_left hl]
    omega

/-- Both constrained kernels in an interior block share 2*q+1 coordinates. -/
theorem card_packedBlock_subtype_interior {n k q h : ℕ}
    (hn : requiredWidth k q h ≤ n) (b : Fin (2 * k))
    (hf : b.val ≠ 0) (hl : b.val + 1 ≠ 2 * k) :
    Fintype.card (packedBlock n k q h b) = 2 * q + 1 := by
  rw [card_packedBlock_subtype hn, packedStop_interior hf hl, Nat.add_sub_cancel_left]

/-- The original adjacent-cut width is the zero-gap specialization. -/
theorem requiredWidth_adjacent {k : ℕ} (hk : 0 < k) :
    requiredWidth k k 0 = 4 * k * k := by
  have hw : 0 < 4 * k * k := Nat.mul_pos (Nat.mul_pos (by decide) hk) hk
  simp only [requiredWidth, packedStride, Nat.add_zero, Nat.mul_sub_left_distrib,
    Nat.mul_one, mul_final]
  omega

/-- Lowering the cut rank by one and leaving one unused coordinate per cut. -/
theorem requiredWidth_one_gap {k : ℕ} (hk : 0 < k) :
    requiredWidth k (k - 1) 1 = 4 * k * k - 2 * k + 1 := by
  have hs : packedStride (k - 1) 1 = 2 * k := by unfold packedStride; omega
  have hp : (2 * k) * (2 * k) = 4 * k * k := by ring
  simp only [requiredWidth, hs, Nat.mul_sub_left_distrib, Nat.mul_one, hp]

/-- At the original exact width the zero-gap blocks agree with the old API. -/
theorem packedBlock_adjacent_eq_windowBlock (k : ℕ) (b : Fin (2 * k)) :
    packedBlock (4 * k * k) k k 0 b = windowBlock k b := by
  have hleft : packedStart k 0 b.val = blockCut k b.val := by
    rw [blockCut_interior b.isLt]
    simp only [packedStart, packedStride, Nat.add_zero]
  have hright : packedStop (4 * k * k) k k 0 b = blockCut k (b.val + 1) := by
    by_cases hl : b.val + 1 = 2 * k
    · simp [packedStop, hl]
    · rw [blockCut_interior (show b.val + 1 < 2 * k by have hb := b.isLt; omega)]
      simp [packedStop, hl, packedStart, packedStride]
  simp only [packedBlock, windowBlock, hleft, hright]

end RKResearch.Certified.Graded.Chronological.LargeWindow
