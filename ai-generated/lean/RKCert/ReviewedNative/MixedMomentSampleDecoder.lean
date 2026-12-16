module

public import RKCert.ReviewedNative.TailMatrixReceipts
public import Mathlib.Algebra.Polynomial.OfFn
public import Mathlib.LinearAlgebra.Matrix.ToLin
import Lean.Elab.Tactic.Omega

@[expose] public section

/-! # Mixed banks from actual moment and stage observations -/

namespace RKResearch.Certified.MixedMomentSampleDecoder

open FiniteRootedTree TwoDonorDense TwoOrderMomentTail Polynomial
open scoped Matrix FiniteRootedTree

section Matrices

variable {K ι η σ : Type*} [Field K] {q r : ℕ}

/-- The scalar responses of the first r moments and the selected point
evaluations to monomials through degree q. -/
def scalarBank (q r : ℕ) (x : σ → K) : Matrix (Fin r ⊕ σ) (Fin (q+1)) K :=
  fun row k => Sum.elim (fun j : Fin r => 1 / ((j.val+k.val+1 : ℕ) : K))
    (fun i => x i ^ k.val) row

/-- Moment rows followed by individual actual stage coordinates. -/
def observationBank [DecidableEq ι] (M : Matrix (Fin r) ι K) (sample : σ → ι) :
    Matrix (Fin r ⊕ σ) ι K :=
  fun j => Sum.elim M (fun i => Pi.single (sample i) 1) j

/-- Old moment rows in the full old-plus-tail coordinate type. The
moment rows ignore all new coordinates, but the separate selected
samples may come from either block. -/
def prefixMomentRows [Fintype ι] (r : ℕ) (A : Matrix ι ι K) (b : ι → K) :
    Matrix (Fin r) (ι ⊕ η) K :=
  fun j => Sum.elim (momentRows r b (clocks A) j) 0

/-- Left multiplication cannot create a tap on an unselected new
coordinate. In particular, selecting only already assigned new rows
makes every decoded row independent of later new coordinates. -/
theorem prefix_bank_zero_on_unselected_tail [Fintype ι] [Fintype σ] [DecidableEq (ι ⊕ η)]
    (A : Matrix ι ι K) (b : ι → K) (sample : σ → ι ⊕ η)
    (L : Matrix (Fin (q+1)) (Fin r ⊕ σ) K) (j : η)
    (unselected : ∀ k, sample k ≠ Sum.inr j) (i : Fin (q+1)) :
    (L * observationBank (prefixMomentRows r A b) sample) i (Sum.inr j) = 0 := by
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  have z : observationBank (prefixMomentRows r A b) sample k (Sum.inr j)=0 := by
    cases k with
    | inl k => rfl
    | inr k =>
      change (Pi.single (sample k) 1 : (ι ⊕ η) → K) (Sum.inr j) = 0
      exact Pi.single_eq_of_ne (M := fun _ : ι ⊕ η => K) (Ne.symm (unselected k)) 1
  rw [z,mul_zero]

/-- The physical observations come from actual normalization and
local stage purity, with no sign or inverse hypothesis. -/
theorem observationBank_column [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι K} (M : Matrix (Fin r) ι K) (sample : σ → ι)
    (moments : ∀ (t : FiniteRootedTree), (t.order : ℕ) ≤ q+1 →
      ∀ j : Fin r, (M *ᵥ normalized A t) j = 1 / (((t.order : ℕ)+j.val : ℕ) : K))
    (pure : ∀ i, PureAt A (sample i) (q+1))
    (t : FiniteRootedTree) (ht : (t.order : ℕ) ≤ q+1) :
    observationBank M sample *ᵥ normalized A t =
      (scalarBank q r (fun i => clocks A (sample i))).col
        ⟨(t.order : ℕ)-1, by have := t.order.pos; omega⟩ := by
  funext i
  cases i with
  | inl j =>
    change (M *ᵥ normalized A t) j = 1 / ((j.val+((t.order : ℕ)-1)+1 : ℕ) : K)
    rw [moments t ht j, show j.val+((t.order : ℕ)-1)+1=(t.order : ℕ)+j.val by
      have := t.order.pos; omega]
  | inr j =>
    change (Pi.single (sample j) 1) ⬝ᵥ normalized A t =
      clocks A (sample j) ^ ((t.order : ℕ)-1)
    rw [single_dotProduct, one_mul, pure j t ht]

/-- A supplied scalar inverse gives the native coefficient decoder on
the actual tree columns. A left inverse suffices. -/
theorem decoder_of_observationBank [Fintype ι] [DecidableEq ι] [Fintype σ]
    {A : Matrix ι ι K} (M : Matrix (Fin r) ι K) (sample : σ → ι)
    (moments : ∀ (t : FiniteRootedTree), (t.order : ℕ) ≤ q+1 →
      ∀ j : Fin r, (M *ᵥ normalized A t) j = 1 / (((t.order : ℕ)+j.val : ℕ) : K))
    (pure : ∀ i, PureAt A (sample i) (q+1))
    (L : Matrix (Fin (q+1)) (Fin r ⊕ σ) K)
    (inverse : L * scalarBank q r (fun i => clocks A (sample i)) = 1) :
    IsDecoder A q (L * observationBank M sample) :=
  decoder_of_observed_columns _ _ L (observationBank_column M sample moments pure) inverse

/-- A coefficient decoder as a linear polynomial-valued map. -/
noncomputable def polynomialDecoder [Fintype ι] (D : Matrix (Fin (q+1)) ι K) : (ι → K) →ₗ[K] K[X] := by
  classical
  exact (ofFn (q+1)).comp D.mulVecLin

theorem polynomialDecoder_normalized [Fintype ι]
    {A : Matrix ι ι K} {D : Matrix (Fin (q+1)) ι K} (h : IsDecoder A q D)
    (t : FiniteRootedTree) (ht : (t.order : ℕ) ≤ q+1) :
    polynomialDecoder D (normalized A t) = X^((t.order : ℕ)-1) := by
  classical
  let j : Fin (q+1) := ⟨(t.order : ℕ)-1, by have := t.order.pos; omega⟩
  have hj : D *ᵥ normalized A t = Pi.single j 1 := h t ht
  change ofFn (q+1) (D *ᵥ normalized A t) = X^j.val
  rw [hj, ofFn_eq_sum_monomial, ← monomial_one_right_eq_X_pow]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ ij
    simp [Pi.single_eq_of_ne ij]
  · simp

end Matrices

section Ordinary

variable {K ι η σ : Type*} [Field K] [CharZero K] [Fintype ι] [Fintype σ] {p q r : ℕ}

/-- Use any number of actual selected rows on a single tableau.
The moment condition is vacuous for an empty moment block. -/
theorem decoder_of_single_bank [DecidableEq ι]
    {A : Matrix ι ι K} {b : ι → K} (hold : HasOrder p A b)
    (pay : ∀ j : Fin r, q+1+j.val ≤ p) (sample : σ → ι)
    (pure : ∀ i, PureAt A (sample i) (q+1))
    (L : Matrix (Fin (q+1)) (Fin r ⊕ σ) K)
    (inverse : L * scalarBank q r (fun i => clocks A (sample i)) = 1) :
    IsDecoder A q (L * observationBank (momentRows r b (clocks A)) sample) := by
  refine decoder_of_observationBank _ _ ?_ pure L inverse
  intro t ht j
  rw [momentRows_apply, read_eq_moment]
  exact moment hold t j.val (by have := pay j; omega)

variable [Fintype η] [DecidableEq (ι ⊕ η)]

omit [DecidableEq (ι ⊕ η)] in
private theorem prefixMomentRows_on_tree
    (A : Matrix ι ι K) (b : ι → K) (U : Matrix η ι K) (B : Matrix η η K)
    (t : FiniteRootedTree) (j : Fin r) :
    (prefixMomentRows r A b *ᵥ normalized (tableau A U B) t) j =
      read b (clocks A) j.val (normalized A t) := by
  simp only [prefixMomentRows, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
    Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
  change read b (clocks A) j.val (head (normalized (tableau A U B) t)) = _
  rw [head_normalized]

/-- Borrow old samples or samples in an already prescribed head.
The ordinary moment channels still use exactly the old tableau and
its old output weights, without a moment assumption on the new rows. -/
theorem decoder_of_prefix_bank {A : Matrix ι ι K} {b : ι → K}
    {U : Matrix η ι K} {B : Matrix η η K} (hold : HasOrder p A b)
    (pay : ∀ j : Fin r, q+1+j.val ≤ p) (sample : σ → ι ⊕ η)
    (pure : ∀ i, PureAt (tableau A U B) (sample i) (q+1))
    (L : Matrix (Fin (q+1)) (Fin r ⊕ σ) K)
    (inverse : L * scalarBank q r (fun i => clocks (tableau A U B) (sample i)) = 1) :
    IsDecoder (tableau A U B) q (L * observationBank (prefixMomentRows r A b) sample) := by
  refine decoder_of_observationBank _ _ ?_ pure L inverse
  intro t ht j
  rw [prefixMomentRows_on_tree, read_eq_moment]
  exact moment hold t j.val (by have := pay j; omega)

end Ordinary

end RKResearch.Certified.MixedMomentSampleDecoder
