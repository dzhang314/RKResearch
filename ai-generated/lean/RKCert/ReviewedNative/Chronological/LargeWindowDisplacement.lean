module

public import RKCert.ReviewedNative.Chronological.GroupedDisplacementRank
public import RKCert.ReviewedNative.Chronological.KernelPair
public import RKCert.ReviewedNative.Chronological.LargeWindowBlocks

import RKCert.ReviewedNative.Chronological.DisplacementCut
import Lean.Elab.Tactic.Omega

@[expose] public section

/-! # Lower bound for the displacement rank of a packed chronological window

Only the assembly is new: the verified intervals give the sizes of the
two opposing kernel constraints, and zero-extension supplies the inputs
to the polynomial pairing theorem. -/

namespace RKResearch.Certified.Graded.Chronological

open LargeWindow

private def extendBlock {K ι : Type*} [Zero K] [DecidableEq ι]
    (S : Finset ι) (u : S → K) (i : ι) : K :=
  if h : i ∈ S then u ⟨i, h⟩ else 0

private theorem sum_extendBlock {K ι : Type*} [AddCommMonoid K]
    [Fintype ι] [DecidableEq ι]
    (S : Finset ι) (u : S → K) (f : ι → K → K) (hzero : ∀ i, f i 0 = 0) :
    (∑ i, f i (extendBlock S u i)) = ∑ i : S, f i (u i) := by
  symm
  refine Fintype.sum_of_injective (Subtype.val : S → ι) Subtype.val_injective _ _ ?_ ?_
  · intro i hi
    have hn : i ∉ S := fun hh => hi ⟨⟨i, hh⟩, rfl⟩
    simp [extendBlock, hn, hzero]
  · intro i
    simp [extendBlock, i.property]

private abbrev Before (n a : ℕ) := {i : Fin n // i.val < a}
private abbrev After (n a : ℕ) := {i : Fin n // a ≤ i.val}

/-- A gap of h coordinates in each cut allows the cut-rank bound q
on the packed layout. No assumption is made about the clocks. -/
theorem displacement_rank_of_packed_cuts
    {K : Type*} [Field K] {n k q h : ℕ} (hk : 0 < k)
    (hn : requiredWidth k q h ≤ n)
    (T : Matrix (Fin n) (Fin n) K) (x : Fin n → K)
    (hcut : ∀ a : ℕ, a + h ≤ n →
      (T.submatrix (Subtype.val : {i : Fin n // i.val < a} → _)
        (Subtype.val : {i : Fin n // a + h ≤ i.val} → _)).rank ≤ q) :
    2 * k ≤ (1 + Matrix.diagonal x * T - T * Matrix.diagonal x).rank := by
  classical
  let P (b : Fin (2 * k)) :
      Matrix (packedBlock n k q h b) (After n (packedStop n k q h b + h)) K :=
    T.submatrix Subtype.val Subtype.val
  let Q (b : Fin (2 * k)) :
      Matrix (Before n (packedStart q h b.val - h)) (packedBlock n k q h b) K :=
    T.submatrix Subtype.val Subtype.val
  have hP_last (b : Fin (2 * k)) (hl : b.val + 1 = 2 * k) : (P b).rank ≤ 0 := by
    have : IsEmpty (After n (packedStop n k q h b + h)) := ⟨fun i => by
      have hs : packedStop n k q h b = n := by simp [packedStop, hl]
      have hle : n ≤ packedStop n k q h b + h := by omega
      exact (Nat.not_le_of_lt i.val.isLt) (hle.trans i.property)⟩
    simpa using (Matrix.rank_le_card_width (P b))
  have hQ_first (b : Fin (2 * k)) (hf : b.val = 0) : (Q b).rank ≤ 0 := by
    have : IsEmpty (Before n (packedStart q h b.val - h)) := ⟨fun i => by
      have hs : packedStart q h b.val - h = 0 := by simp [hf]
      exact Nat.not_lt_zero _ (i.property.trans_le hs.le)⟩
    simpa using (Matrix.rank_le_card_height (Q b))
  have hP (b : Fin (2 * k)) : (P b).rank ≤ q := by
    by_cases hl : b.val + 1 = 2 * k
    · exact (hP_last b hl).trans (Nat.zero_le _)
    · let c := packedStop n k q h b
      let f : packedBlock n k q h b → Before n c :=
        fun i => ⟨i.val, (mem_packedBlock.mp i.property).2⟩
      let M : Matrix (Before n c) (After n (c + h)) K :=
        T.submatrix Subtype.val Subtype.val
      have he : M.submatrix f id = P b := rfl
      rw [← he]
      exact (Matrix.rank_submatrix_le M f id).trans (hcut c (packedStop_add_gap_le hn hl))
  have hQ (b : Fin (2 * k)) : (Q b).rank ≤ q := by
    by_cases hf : b.val = 0
    · exact (hQ_first b hf).trans (Nat.zero_le _)
    · let c := packedStart q h b.val - h
      have hc : c + h = packedStart q h b.val :=
        Nat.sub_add_cancel (packedStart_ge_gap (Nat.pos_of_ne_zero hf))
      let f : packedBlock n k q h b → After n (c + h) :=
        fun i => ⟨i.val, hc.le.trans (mem_packedBlock.mp i.property).1⟩
      let M : Matrix (Before n c) (After n (c + h)) K :=
        T.submatrix Subtype.val Subtype.val
      have he : M.submatrix id f = Q b := rfl
      rw [← he]
      exact (Matrix.rank_submatrix_le M id f).trans
        (hcut c (hc.le.trans (packedStart_le_width hn b.isLt)))
  have hpairs (b : Fin (2 * k)) :
      ∃ (u v : packedBlock n k q h b → K),
        (P b).vecMul u = 0 ∧ (Q b).mulVec v = 0 ∧ dotProduct u v ≠ 0 := by
    apply exists_kernel_pair_of_rank_add_lt_card
    by_cases hf : b.val = 0
    · have hsize := card_packedBlock_subtype_endpoint hk hn b (Or.inl hf)
      have h₁ := hP b
      have h₂ := hQ_first b hf
      omega
    · by_cases hl : b.val + 1 = 2 * k
      · have hsize := card_packedBlock_subtype_endpoint hk hn b (Or.inr hl)
        have h₁ := hP_last b hl
        have h₂ := hQ b
        omega
      · rw [card_packedBlock_subtype_interior hn b hf hl]
        have h₁ := hP b
        have h₂ := hQ b
        omega
  choose u v hleft hright hpair using hpairs
  let l (b : Fin (2 * k)) := extendBlock (packedBlock n k q h b) (u b)
  let r (b : Fin (2 * k)) := extendBlock (packedBlock n k q h b) (v b)
  have hRank := card_le_displacement_rank_of_grouped_pairs x T l r ?_ ?_ ?_ ?_
  · simpa only [Fintype.card_fin] using hRank
  · intro b
    change (∑ i, extendBlock (packedBlock n k q h b) (u b) i * r b i) ≠ 0
    rw [sum_extendBlock (packedBlock n k q h b) (u b) (fun i z => z * r b i) (fun _ => zero_mul _)]
    simpa [dotProduct, r, extendBlock] using hpair b
  · intro a b hab i
    by_cases hi : i ∈ packedBlock n k q h a
    · have hn' : i ∉ packedBlock n k q h b := fun hj => (lt_irrefl i) (packedBlock_separated hab hi hj)
      simp [r, extendBlock, hn']
    · simp [l, extendBlock, hi]
  · intro a b hab j hj
    have hm : j ∈ packedBlock n k q h b := by
      by_contra hn'
      exact hj (by simp [r, extendBlock, hn'])
    have hgap := packedStop_gap_le_start (n := n) (q := q) (h := h) hab
    let j' : After n (packedStop n k q h a + h) :=
      ⟨j, hgap.trans (mem_packedBlock.mp hm).1⟩
    have hj' := congrFun (hleft a) j'
    change (∑ i, extendBlock (packedBlock n k q h a) (u a) i * T i j) = 0
    rw [sum_extendBlock (packedBlock n k q h a) (u a) (fun i z => z * T i j) (fun _ => zero_mul _)]
    simpa only [P, Matrix.vecMul_apply, dotProduct, Matrix.col, Matrix.transpose_apply,
      Matrix.submatrix_apply, Pi.zero_apply, j'] using hj'
  · intro a b hab i hi
    have hm : i ∈ packedBlock n k q h a := by
      by_contra hn'
      exact hi (by simp [l, extendBlock, hn'])
    have hgap := packedStop_gap_le_start (n := n) (q := q) (h := h) hab
    let i' : Before n (packedStart q h b.val - h) := ⟨i, by
      have hs := (mem_packedBlock.mp hm).2
      omega⟩
    have hi' := congrFun (hright b) i'
    change (∑ j, T i j * extendBlock (packedBlock n k q h b) (v b) j) = 0
    rw [sum_extendBlock (packedBlock n k q h b) (v b) (fun j z => T i j * z) (fun _ => mul_zero _)]
    simpa only [Q, Matrix.mulVec_apply, dotProduct, Matrix.row, Matrix.submatrix_apply,
      Pi.zero_apply, i'] using hi'

/-- The original adjacent-cut bound is the zero-gap specialization. -/
theorem displacement_rank_of_upper_cuts
    {K : Type*} [Field K] {n k : ℕ} (hk : 0 < k) (hn : 4 * k * k ≤ n)
    (T : Matrix (Fin n) (Fin n) K) (x : Fin n → K)
    (hcut : ∀ a : ℕ, (T.submatrix (Subtype.val : {i : Fin n // i.val < a} → _)
      (Subtype.val : {i : Fin n // a ≤ i.val} → _)).rank ≤ k) :
    2 * k ≤ (1 + Matrix.diagonal x * T - T * Matrix.diagonal x).rank := by
  exact displacement_rank_of_packed_cuts (q := k) (h := 0) hk
    (by simpa only [requiredWidth_adjacent hk] using hn) T x
    (fun a _ => by simpa only [Nat.add_zero] using hcut a)

/-- The original exact square window. -/
theorem displacement_rank_of_upper_cuts_square
    {K : Type*} [Field K] {k : ℕ} (hk : 0 < k)
    (T : Matrix (Fin (4 * k * k)) (Fin (4 * k * k)) K)
    (x : Fin (4 * k * k) → K)
    (hcut : ∀ a : ℕ, (T.submatrix (Subtype.val : {i : Fin (4 * k * k) // i.val < a} → _)
      (Subtype.val : {i : Fin (4 * k * k) // a ≤ i.val} → _)).rank ≤ k) :
    2 * k ≤ (1 + Matrix.diagonal x * T - T * Matrix.diagonal x).rank :=
  displacement_rank_of_upper_cuts hk le_rfl T x hcut

/-- With a weak triangular primitive, the adjacent window of length
at least 4k² already forces k residual directions. No gap or clock
distinctness is used. -/
theorem weak_window_rank_jump
    {K : Type*} [Field K] {n k g : ℕ} (hk : 0 < k) (width : 4 * k * k ≤ n)
    (B T : Matrix (Fin n) (Fin n) K) (x : Fin n → K)
    (weak : ∀ i j, i < j → B i j = 0)
    (prim : (1 - B * T).rank ≤ g + 1)
    (disp : (1 + Matrix.diagonal x * T - T * Matrix.diagonal x).rank ≤ 2 * g + 1) :
    k ≤ g := by
  by_contra hn
  have budget : g + 1 ≤ k := by omega
  have low := displacement_rank_of_upper_cuts hk width T x (fun a =>
    ((displacement_upper_cut_rank_le_of_weak B T weak a).trans prim).trans budget)
  omega

end RKResearch.Certified.Graded.Chronological
