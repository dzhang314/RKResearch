module

public import RKCert.ReviewedNative.NewtonTailSuffixSolve
public import RKCert.ReviewedNative.TailMatrixReceipts
public import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

@[expose] public section

/-! # Old-feed correction for paid reflected adjoints -/

namespace RKResearch.Certified.NewtonTail

open FiniteRootedTree TwoDonorDense TwoOrderMomentTail
open scoped Matrix FiniteRootedTree

variable {ι η K : Type*} [Field K] {a p q : ℕ}

/-- Coefficients of the reflected primitive of each monomial:
(1-X^(j+1))/(j+1). -/
def reflectedTarget (a : ℕ) : Matrix (Fin a) (Fin (a+1)) K :=
  fun j k => (if k = 0 then 1 / ((j.val+1 : ℕ) : K) else 0) -
    (if k = j.succ then 1 / ((j.val+1 : ℕ) : K) else 0)

theorem reflectedTarget_scalar_of_paid_casts (j : Fin a) (m : ℕ) (pos : 0<m)
    (paid : ∀ k, 0<k → k≤m+j.val+1 → (k : K) ≠ 0) :
    (m : K) * (∑ k : Fin (a+1), reflectedTarget (K:=K) a j k *
      (1 / ((m+k.val : ℕ) : K))) = 1 / ((m+j.val+1 : ℕ) : K) := by
  have oneTerm (u : Fin (a+1)) (s : K) :
      (∑ k : Fin (a+1), (if k = u then s else 0) * (1 / ((m+k.val : ℕ) : K))) =
        s * (1 / ((m+u.val : ℕ) : K)) := by
    rw [Finset.sum_eq_single u]
    · simp
    · intro k _ h; simp [h]
    · simp
  simp only [reflectedTarget, sub_mul, Finset.sum_sub_distrib]
  rw [oneTerm, oneTerm]
  simp only [Fin.val_zero, Nat.add_zero, Fin.val_succ]
  rw [show m+(j.val+1)=m+j.val+1 by omega]
  have mn : (m : K) ≠ 0 := paid m pos (by omega)
  have jn : (((j.val+1 : ℕ) : K)) ≠ 0 := paid _ (by omega) (by omega)
  have sn : (((m+j.val+1 : ℕ) : K)) ≠ 0 := paid _ (by omega) le_rfl
  field_simp [mn, jn, sn]
  push_cast
  ring

theorem reflectedTarget_scalar [CharZero K] (j : Fin a) (m : ℕ) (pos : 0<m) :
    (m : K) * (∑ k : Fin (a+1), reflectedTarget (K:=K) a j k *
      (1 / ((m+k.val : ℕ) : K))) = 1 / ((m+j.val+1 : ℕ) : K) :=
  reflectedTarget_scalar_of_paid_casts j m pos (fun _ positive _ => Nat.cast_ne_zero.mpr positive.ne')

theorem reflected_scalar_of_sum_of_paid_casts
    {G H : Matrix (Fin a) (Fin (a+1)) K} (full : G+H = reflectedTarget a)
    (j : Fin a) (m : ℕ) (pos : 0<m)
    (paid : ∀ k, 0<k → k≤m+j.val+1 → (k : K) ≠ 0) :
    (m : K) * ((∑ k : Fin (a+1), G j k * (1 / ((m+k.val : ℕ) : K))) +
      (∑ k : Fin (a+1), H j k * (1 / ((m+k.val : ℕ) : K)))) =
      1 / ((m+j.val+1 : ℕ) : K) := by
  simpa only [← full, Matrix.add_apply, add_mul, Finset.sum_add_distrib] using
    (reflectedTarget_scalar_of_paid_casts (K:=K) j m pos paid)

theorem reflected_scalar_of_sum [CharZero K]
    {G H : Matrix (Fin a) (Fin (a+1)) K} (full : G+H = reflectedTarget a)
    (j : Fin a) (m : ℕ) (pos : 0<m) :
    (m : K) * ((∑ k : Fin (a+1), G j k * (1 / ((m+k.val : ℕ) : K))) +
      (∑ k : Fin (a+1), H j k * (1 / ((m+k.val : ℕ) : K)))) =
      1 / ((m+j.val+1 : ℕ) : K) :=
  reflected_scalar_of_sum_of_paid_casts full j m pos
    (fun _ positive _ => Nat.cast_ne_zero.mpr positive.ne')

/-- The suffix moment bank is literally a transposed Vandermonde
times the diagonal of its physical pivot weights. -/
theorem momentRows_suffix_unit (w c : η ⊕ Fin a → K)
    (distinct : Function.Injective (c ∘ Sum.inr))
    (nonzero : ∀ i, w (Sum.inr i) ≠ 0) :
    IsUnit (suffixBlock (momentRows a w c)).det := by
  have fact : suffixBlock (momentRows a w c) =
      (Matrix.vandermonde (c ∘ Sum.inr))ᵀ * Matrix.diagonal (w ∘ Sum.inr) := by
    ext i j
    rw [Matrix.mul_diagonal, Matrix.transpose_apply, Matrix.vandermonde_apply]
    change w (Sum.inr j)*c (Sum.inr j)^i.val = c (Sum.inr j)^i.val*w (Sum.inr j)
    exact mul_comm _ _
  rw [fact, Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal]
  exact (isUnit_iff_ne_zero.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr distinct)).mul
    (isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ => nonzero i))

section Actual

variable [CharZero K] [Fintype ι] [Fintype η]

/-- Evaluation through degree q at each prescribed new clock. -/
def evaluationBank (q : ℕ) (c : η → K) : Matrix η (Fin (q+1)) K :=
  fun i k => c i ^ k.val

/-- Evaluation of the zero-constant primitive at each prescribed new clock. -/
def primitiveBank (q : ℕ) (c : η → K) : Matrix η (Fin (q+1)) K :=
  fun i k => c i ^ (k.val+1) / ((k.val+1 : ℕ) : K)

/-- Strict old feed from the actual rooted decoder and the new block. -/
def decodedBaseFeed (c : η → K) (B : Matrix η η K) (D : Matrix (Fin (q+1)) ι K) :
    Matrix η ι K := (primitiveBank q c - B * evaluationBank q c) * D

omit [CharZero K] in
theorem decodedBaseFeed_hits_column {A : Matrix ι ι K} {D : Matrix (Fin (q+1)) ι K}
    (decode : IsDecoder A q D) (B : Matrix η η K) (c : η → K)
    (t : FiniteRootedTree) (ht : (t.order : ℕ) ≤ q+1) :
    decodedBaseFeed c B D *ᵥ normalized A t + B *ᵥ (c^((t.order : ℕ)-1)) =
      ((1 / (t.order : K)) : K) • c^(t.order : ℕ) := by
  classical
  let k : Fin (q+1) := ⟨(t.order : ℕ)-1, by have := t.order.pos; omega⟩
  have paid : D *ᵥ normalized A t = Pi.single k 1 := decode t ht
  have ev : evaluationBank q c *ᵥ Pi.single k 1 = c^((t.order : ℕ)-1) := by
    funext i
    simp only [Matrix.mulVec, dotProduct_single_one, evaluationBank, Pi.pow_apply, k]
  have integ : primitiveBank q c *ᵥ Pi.single k 1 =
      ((1 / (t.order : K)) : K) • c^(t.order : ℕ) := by
    funext i
    simp only [Matrix.mulVec, dotProduct_single_one, primitiveBank, Pi.smul_apply,
      Pi.pow_apply, smul_eq_mul, k]
    rw [show (t.order : ℕ)-1+1=(t.order : ℕ) by have := t.order.pos; omega,
      div_eq_mul_inv, one_div, mul_comm]
  rw [decodedBaseFeed, ← Matrix.mulVec_mulVec, paid, Matrix.sub_mulVec,
    ← Matrix.mulVec_mulVec, ev, integ, sub_add_cancel]

end Actual

section Correction

variable [CharZero K] [Fintype ι] [Fintype η]
    {A : Matrix ι ι K} {b : ι → K} {B : Matrix (η ⊕ Fin a) (η ⊕ Fin a) K}
    {w c : η ⊕ Fin a → K} {G H : Matrix (Fin a) (Fin (a+1)) K}

omit [CharZero K] in
/-- A provisional old feed with the correct low action already is
read correctly by the weighted adjoint on every paid old tree. -/
theorem weighted_feed_agrees_on_paid_columns
    (hold : HasOrder (p-2) A b) (width : q+a < p)
    (den : ∀ k, 0<k → k≤p → (k : K) ≠ 0)
    (quad : ∀ j : ℕ, j < p → read w c j 1 = 1 / ((j+1 : ℕ) : K))
    (hG : momentRows a w c * B = G * momentRows (a+1) w c)
    (gbound : ∀ j k, j.val+1 < k.val → G j k = 0)
    (hbound : ∀ j k, j.val ≤ k.val → H j k = 0)
    (full : G+H = reflectedTarget a)
    (U : Matrix (η ⊕ Fin a) ι K)
    (low : ∀ t : FiniteRootedTree, (t.order : ℕ) ≤ q+1 →
      U *ᵥ normalized A t + B *ᵥ (c^((t.order : ℕ)-1)) =
        ((1 / (t.order : K)) : K) • c^(t.order : ℕ))
    (t : FiniteRootedTree) (ht : (t.order : ℕ) ≤ q+1) :
    momentRows a w c *ᵥ (U *ᵥ normalized A t) =
      (H * momentRows (a+1) b (clocks A)) *ᵥ normalized A t := by
  funext j
  have pos := t.order.pos
  have ja := j.isLt
  let m : ℕ := t.order
  have hm : 0 < m := pos
  have hm1 : m ≤ q+1 := ht
  have cast : (m : K) ≠ 0 := den m hm (by omega)
  have powRead (h k : ℕ) (perm : h+k < p) :
      read w c h (c^k) = 1 / ((h+k+1 : ℕ) : K) := by
    calc
      _ = read w c h ((1 : (η ⊕ Fin a) → K) * c^k) := by rw [one_mul]
      _ = _ := by rw [read_times_power_of_field, quad (h+k) perm]
  have eqG : read w c j.val (B *ᵥ (c^(m-1))) =
      ∑ k : Fin (a+1), G j k * (1 / ((m+k.val : ℕ) : K)) := by
    change (momentRows a w c *ᵥ (B *ᵥ (c^(m-1)))) j = _
    rw [Matrix.mulVec_mulVec, hG, ← Matrix.mulVec_mulVec]
    change (∑ k : Fin (a+1), G j k * read w c k.val (c^(m-1))) = _
    apply Finset.sum_congr rfl
    intro k _
    by_cases time : j.val+1 < k.val
    · rw [gbound j k time, zero_mul, zero_mul]
    · rw [powRead k.val (m-1) (by omega), show k.val+(m-1)+1=m+k.val by omega]
  have eqH : ((H * momentRows (a+1) b (clocks A)) *ᵥ normalized A t) j =
      ∑ k : Fin (a+1), H j k * (1 / ((m+k.val : ℕ) : K)) := by
    rw [← Matrix.mulVec_mulVec]
    change (∑ k : Fin (a+1), H j k * read b (clocks A) k.val (normalized A t)) = _
    apply Finset.sum_congr rfl
    intro k _
    by_cases time : j.val ≤ k.val
    · rw [hbound j k time, zero_mul, zero_mul]
    · rw [read_eq_moment_of_field]
      have oldBudget : (t.order : ℕ)+k.val ≤ p-2 := by change m+k.val≤p-2; omega
      have unit : ((m+k.val : ℕ) : K) ≠ 0 := den _ (by omega) (by omega)
      congr 1
      exact (eq_div_iff unit).mpr
        (by simpa only [mul_comm] using cleared_moment hold t k.val oldBudget)
  have eqJ : read w c j.val (U *ᵥ normalized A t + B *ᵥ c^(m-1)) =
      (1/(m : K)) * (1 / ((m+j.val+1 : ℕ) : K)) := by
    rw [low t ht]
    simp only [TwoOrderMomentTail.read, dotProduct_smul, smul_eq_mul]
    change (1/(m : K)) * read w c j.val (c^m) = _
    rw [powRead j.val m (by omega), Nat.add_comm j.val m]
  have actual : read w c j.val (U *ᵥ normalized A t) +
        ∑ k : Fin (a+1), G j k * (1 / ((m+k.val : ℕ) : K)) =
      (1/(m : K)) * (1 / ((m+j.val+1 : ℕ) : K)) := by
    rw [← eqG, ← eqJ]
    simp only [TwoOrderMomentTail.read, dotProduct_add]
  have predicted := congrArg (fun x : K => (1/(m : K))*x)
    (reflected_scalar_of_sum_of_paid_casts full j m hm
      (fun k positive bound => den k positive (by omega)))
  rw [← mul_assoc, one_div, inv_mul_cancel₀ cast, one_mul] at predicted
  change read w c j.val (U *ᵥ normalized A t) = _
  rw [eqH]
  apply add_left_cancel (a := ∑ k : Fin (a+1), G j k * (1 / ((m+k.val : ℕ) : K)))
  rw [add_comm _ (read w c j.val (U *ᵥ normalized A t)), actual]
  simpa only [one_div] using predicted.symm

omit [CharZero K] in
/-- Construct the actual matrix old feed and its weighted adjoints.
The correction preserves the specified head rows and all paid old
rooted columns. Only the suffix pivot weights and clocks need be
nonzero/distinct. The reverse Newton constructor supplies the new
block and reflected power adjoints separately. -/
theorem exists_corrected_feed_of_paid_casts
    (hold : HasOrder (p-2) A b) (width : q+a < p)
    (den : ∀ k, 0<k → k≤p → (k : K) ≠ 0)
    (quad : ∀ j : ℕ, j < p → read w c j 1 = 1 / ((j+1 : ℕ) : K))
    (distinct : Function.Injective (c ∘ Sum.inr))
    (nonzero : ∀ i, w (Sum.inr i) ≠ 0)
    (hG : momentRows a w c * B = G * momentRows (a+1) w c)
    (gbound : ∀ j k, j.val+1 < k.val → G j k = 0)
    (hbound : ∀ j k, j.val ≤ k.val → H j k = 0)
    (full : G+H = reflectedTarget a)
    (U₀ : Matrix (η ⊕ Fin a) ι K)
    (low : ∀ t : FiniteRootedTree, (t.order : ℕ) ≤ q+1 →
      U₀ *ᵥ normalized A t + B *ᵥ (c^((t.order : ℕ)-1)) =
        ((1 / (t.order : K)) : K) • c^(t.order : ℕ)) :
    ∃ U : Matrix (η ⊕ Fin a) ι K,
      (∀ i k, U (Sum.inl i) k = U₀ (Sum.inl i) k) ∧
      (∀ t : FiniteRootedTree, (t.order : ℕ) ≤ q+1 →
        U *ᵥ normalized A t + B *ᵥ (c^((t.order : ℕ)-1)) =
          ((1 / (t.order : K)) : K) • c^(t.order : ℕ)) ∧
      Nonempty (GradedAdjoints p (q+1) a A b U B w c) := by
  let L := momentRows a w c
  let T := H * momentRows (a+1) b (clocks A)
  let U := suffixCorrection L U₀ T
  refine ⟨U, suffixCorrection_keeps_head L U₀ T, ?_, ?_⟩
  · intro t ht
    have agree := weighted_feed_agrees_on_paid_columns hold width den quad hG gbound hbound full U₀ low t ht
    rw [suffixCorrection_keeps_column L U₀ T _ agree, low t ht]
  · have hH := suffixCorrection_reads L (momentRows_suffix_unit w c distinct nonzero) U₀ T
    exact ⟨⟨G, H, gbound, hbound, adjoint_rows_from_matrices G H hG hH,
      fun j m big h => reflected_scalar_of_sum_of_paid_casts full j m (by omega)
        (fun k positive bound => den k positive (bound.trans h))⟩⟩

theorem exists_corrected_feed
    (hold : HasOrder (p-2) A b) (width : q+a < p)
    (quad : ∀ j : ℕ, j < p → read w c j 1 = 1 / ((j+1 : ℕ) : K))
    (distinct : Function.Injective (c ∘ Sum.inr))
    (nonzero : ∀ i, w (Sum.inr i) ≠ 0)
    (hG : momentRows a w c * B = G * momentRows (a+1) w c)
    (gbound : ∀ j k, j.val+1 < k.val → G j k = 0)
    (hbound : ∀ j k, j.val ≤ k.val → H j k = 0)
    (full : G+H = reflectedTarget a)
    (U₀ : Matrix (η ⊕ Fin a) ι K)
    (low : ∀ t : FiniteRootedTree, (t.order : ℕ) ≤ q+1 →
      U₀ *ᵥ normalized A t + B *ᵥ (c^((t.order : ℕ)-1)) =
        ((1 / (t.order : K)) : K) • c^(t.order : ℕ)) :
    ∃ U : Matrix (η ⊕ Fin a) ι K,
      (∀ i k, U (Sum.inl i) k = U₀ (Sum.inl i) k) ∧
      (∀ t : FiniteRootedTree, (t.order : ℕ) ≤ q+1 →
        U *ᵥ normalized A t + B *ᵥ (c^((t.order : ℕ)-1)) =
          ((1 / (t.order : K)) : K) • c^(t.order : ℕ)) ∧
      Nonempty (GradedAdjoints p (q+1) a A b U B w c) :=
  exists_corrected_feed_of_paid_casts hold width (fun _ positive _ => Nat.cast_ne_zero.mpr positive.ne')
    quad distinct nonzero hG gbound hbound full U₀ low

end Correction
end RKResearch.Certified.NewtonTail
