module

public import RKCert.ReviewedNative.Chronological.GroupedDisplacementRank
public import RKCert.ReviewedNative.Chronological.KernelPair
public import RKCert.ReviewedNative.Chronological.LargeWindowBlocks

import Lean.Elab.Tactic.Omega

@[expose] public section

/-! # Lower bound for the displacement rank of a square chronological window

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

private abbrev Before (k a : ℕ) := {i : Fin (4 * k * k) // i.val < a}
private abbrev After (k a : ℕ) := {i : Fin (4 * k * k) // a ≤ i.val}

/-- The exact square window used by the large-band stage argument. -/
theorem displacement_rank_of_upper_cuts_square
    {K : Type*} [Field K] {k : ℕ} (hk : 0 < k)
    (T : Matrix (Fin (4 * k * k)) (Fin (4 * k * k)) K)
    (x : Fin (4 * k * k) → K)
    (hcut : ∀ a : ℕ, (T.submatrix (Subtype.val : {i : Fin (4 * k * k) // i.val < a} → _)
      (Subtype.val : {i : Fin (4 * k * k) // a ≤ i.val} → _)).rank ≤ k) :
    2 * k ≤ (1 + Matrix.diagonal x * T - T * Matrix.diagonal x).rank := by
  classical
  let P (b : Fin (2 * k)) :
      Matrix (windowBlock k b) (After k (blockCut k (b.val + 1))) K :=
    T.submatrix Subtype.val Subtype.val
  let Q (b : Fin (2 * k)) :
      Matrix (Before k (blockCut k b.val)) (windowBlock k b) K :=
    T.submatrix Subtype.val Subtype.val
  have hP (b : Fin (2 * k)) : (P b).rank ≤ k := by
    let c := blockCut k (b.val + 1)
    let f : windowBlock k b → Before k c :=
      fun i => ⟨i, (mem_windowBlock.mp i.property).2⟩
    let M : Matrix (Before k c) (After k c) K := T.submatrix Subtype.val Subtype.val
    have he : M.submatrix f id = P b := rfl
    rw [← he]
    exact (Matrix.rank_submatrix_le M f id).trans (hcut c)
  have hQ (b : Fin (2 * k)) : (Q b).rank ≤ k := by
    let c := blockCut k b.val
    let f : windowBlock k b → After k c :=
      fun i => ⟨i, (mem_windowBlock.mp i.property).1⟩
    let M : Matrix (Before k c) (After k c) K := T.submatrix Subtype.val Subtype.val
    have he : M.submatrix id f = Q b := rfl
    rw [← he]
    exact (Matrix.rank_submatrix_le M id f).trans (hcut c)
  have hpairs (b : Fin (2 * k)) :
      ∃ (u v : windowBlock k b → K),
        (P b).vecMul u = 0 ∧ (Q b).mulVec v = 0 ∧ dotProduct u v ≠ 0 := by
    apply exists_kernel_pair_of_rank_add_lt_card
    rw [card_windowBlock_subtype hk, blockSize]
    by_cases hfirst : b.val = 0
    · have : IsEmpty (Before k (blockCut k b.val)) := ⟨fun i => by
        have hc : blockCut k b.val = 0 := by simp [hfirst]
        exact Nat.not_lt_zero _ (i.property.trans_le hc.le)⟩
      have hq : (Q b).rank ≤ 0 := by
        simpa using (Matrix.rank_le_card_height (Q b))
      rw [ite_eq_left (Or.inl hfirst)]
      have hp := hP b
      omega
    · by_cases hlast : b.val + 1 = 2 * k
      · have : IsEmpty (After k (blockCut k (b.val + 1))) := ⟨fun i => by
          have hc : blockCut k (b.val + 1) = 4 * k * k := by simp [hlast]
          exact (Nat.not_le_of_lt i.val.isLt) (hc.ge.trans i.property)⟩
        have hp : (P b).rank ≤ 0 := by
          simpa using (Matrix.rank_le_card_width (P b))
        rw [ite_eq_left (Or.inr hlast)]
        have hq := hQ b
        omega
      · rw [ite_eq_right (not_or_intro hfirst hlast)]
        have hp := hP b
        have hq := hQ b
        omega
  choose u v hleft hright hpair using hpairs
  let l (b : Fin (2 * k)) := extendBlock (windowBlock k b) (u b)
  let r (b : Fin (2 * k)) := extendBlock (windowBlock k b) (v b)
  have h := card_le_displacement_rank_of_grouped_pairs x T l r ?_ ?_ ?_ ?_
  · simpa only [Fintype.card_fin] using h
  · intro b
    change (∑ i, extendBlock (windowBlock k b) (u b) i * r b i) ≠ 0
    rw [sum_extendBlock (windowBlock k b) (u b) (fun i z => z * r b i) (fun _ => zero_mul _)]
    simpa [dotProduct, r, extendBlock] using hpair b
  · intro a b hab i
    by_cases hi : i ∈ windowBlock k a
    · have hn : i ∉ windowBlock k b := fun hj => (lt_irrefl i) (windowBlock_separated hab hi hj)
      simp [r, extendBlock, hn]
    · simp [l, extendBlock, hi]
  · intro a b hab j hj
    have hm : j ∈ windowBlock k b := by
      by_contra hn
      exact hj (by simp [r, extendBlock, hn])
    have hmono := blockCut_mono k (Nat.succ_le_of_lt (Fin.lt_def.mp hab))
    let j' : After k (blockCut k (a.val + 1)) :=
      ⟨j, hmono.trans (mem_windowBlock.mp hm).1⟩
    have hj' := congrFun (hleft a) j'
    change (∑ i, extendBlock (windowBlock k a) (u a) i * T i j) = 0
    rw [sum_extendBlock (windowBlock k a) (u a) (fun i z => z * T i j) (fun _ => zero_mul _)]
    simpa only [P, Matrix.vecMul_apply, dotProduct, Matrix.col, Matrix.transpose_apply, Matrix.submatrix_apply,
      Pi.zero_apply, j'] using hj'
  · intro a b hab i hi
    have hm : i ∈ windowBlock k a := by
      by_contra hn
      exact hi (by simp [l, extendBlock, hn])
    have hmono := blockCut_mono k (Nat.succ_le_of_lt (Fin.lt_def.mp hab))
    let i' : Before k (blockCut k b.val) := ⟨i, (mem_windowBlock.mp hm).2.trans_le hmono⟩
    have hi' := congrFun (hright b) i'
    change (∑ j, T i j * extendBlock (windowBlock k b) (v b) j) = 0
    rw [sum_extendBlock (windowBlock k b) (v b) (fun j z => T i j * z) (fun _ => mul_zero _)]
    simpa only [Q, Matrix.mulVec_apply, dotProduct, Matrix.row, Matrix.submatrix_apply,
      Pi.zero_apply, i'] using hi'

/-- Take the leading square window when more physical coordinates are available. -/
theorem displacement_rank_of_upper_cuts
    {K : Type*} [Field K] {n k : ℕ} (hk : 0 < k) (hn : 4 * k * k ≤ n)
    (T : Matrix (Fin n) (Fin n) K) (x : Fin n → K)
    (hcut : ∀ a : ℕ, (T.submatrix (Subtype.val : {i : Fin n // i.val < a} → _)
      (Subtype.val : {i : Fin n // a ≤ i.val} → _)).rank ≤ k) :
    2 * k ≤ (1 + Matrix.diagonal x * T - T * Matrix.diagonal x).rank := by
  let f : Fin (4 * k * k) → Fin n := Fin.castLE hn
  let T₀ := T.submatrix f f
  have hcut₀ (a : ℕ) : (T₀.submatrix (Subtype.val : Before k a → _)
      (Subtype.val : After k a → _)).rank ≤ k := by
    let g : Before k a → {i : Fin n // i.val < a} := fun i => ⟨f i, i.property⟩
    let h : After k a → {i : Fin n // a ≤ i.val} := fun i => ⟨f i, i.property⟩
    let M : Matrix {i : Fin n // i.val < a} {i : Fin n // a ≤ i.val} K :=
      T.submatrix Subtype.val Subtype.val
    have he : M.submatrix g h = T₀.submatrix Subtype.val Subtype.val := rfl
    rw [← he]
    exact (Matrix.rank_submatrix_le M g h).trans (hcut a)
  have hsmall := displacement_rank_of_upper_cuts_square hk T₀ (x ∘ f) hcut₀
  have hsub :
      (1 + Matrix.diagonal (x ∘ f) * T₀ - T₀ * Matrix.diagonal (x ∘ f)) =
        (1 + Matrix.diagonal x * T - T * Matrix.diagonal x).submatrix f f := by
    ext i j
    simp only [Matrix.submatrix_apply, Matrix.sub_apply, Matrix.add_apply,
      Matrix.diagonal_mul, Matrix.mul_diagonal, Function.comp_apply, T₀, Matrix.one_apply]
    simp only [show (f i = f j) ↔ i = j from (Fin.castLEEmb hn).injective.eq_iff]
  rw [hsub] at hsmall
  exact hsmall.trans (Matrix.rank_submatrix_le _ f f)

end RKResearch.Certified.Graded.Chronological
