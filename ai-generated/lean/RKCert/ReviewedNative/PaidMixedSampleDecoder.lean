module

public import RKCert.ReviewedNative.MixedMomentSampleAlgebra
public import RKCert.ReviewedNative.PaidSampleGramGate
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

@[expose] public section

/-! # Actual rooted mixed decoding over paid fields -/

namespace RKResearch.Certified.MixedMomentSampleDecoder

open Polynomial FiniteRootedTree TwoDonorDense TwoOrderMomentTail ParametricNodalMoments
open scoped Matrix FiniteRootedTree Polynomial

variable {σ ι K : Type*} [Field K] [Fintype σ] {q r : ℕ}

/-- The actual sampled quotient is detected by its chosen
invertible Gram matrix, not by a definite square form. -/
theorem sampleGram_quotient_kernel (x : σ → K)
    (unit : IsUnit (sampleGram Finset.univ x r).det)
    (Q : K[X]) (degree : Q.natDegree < r+1)
    (test : ∀ i : Fin (r+1),
      inverseIndexMass (X^i.val*(Lagrange.nodal Finset.univ x*Q)) = 0) :
    Q = 0 := by
  classical
  let W := Lagrange.nodal Finset.univ x
  let M := sampleGram Finset.univ x r
  let v : Fin (r+1) → K := fun j => Q.coeff j.val
  have reconstructed : Q = ∑ j : Fin (r+1), C (v j)*X^j.val := by
    rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => C (Q.coeff j)*X^j)]
    exact Q.as_sum_range_C_mul_X_pow' degree
  have rows : M *ᵥ v = 0 := by
    funext i
    change (∑ j : Fin (r+1), inverseIndexMass (X^(i.val+j.val)*W)*v j) = 0
    calc
      _ = inverseIndexMass (X^i.val*(W*Q)) := by
        rw [congrArg (fun P : K[X] => inverseIndexMass (X^i.val*(W*P))) reconstructed,
          Finset.mul_sum, Finset.mul_sum, map_sum]
        apply Finset.sum_congr rfl
        intro j _
        have form : X^i.val*(W*(C (v j)*X^j.val)) = C (v j)*(X^(i.val+j.val)*W) := by
          rw [pow_add]
          ring
        rw [form, ← Polynomial.smul_eq_C_mul, map_smul, smul_eq_mul, mul_comm]
      _ = 0 := test i
  have inj : Function.Injective M.mulVec :=
    Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det M).mpr unit)
  have zero : v=0 := inj (rows.trans (Matrix.mulVec_zero M).symm)
  rw [reconstructed,zero]
  simp

/-- The existing mixed scalar matrix has a left inverse from the
paid functional and actual chosen Gram, without any characteristic
zero or sign hypothesis. The moment block has r+1 rows. -/
theorem scalarBank_leftInverse_of_sampleGram (x : σ → K)
    (distinct : Function.Injective x) (size : q+1 ≤ (r+1)+Fintype.card σ)
    (unit : IsUnit (sampleGram Finset.univ x r).det) :
    ∃ L : Matrix (Fin (q+1)) (Fin (r+1) ⊕ σ) K, L * scalarBank q (r+1) x = 1 := by
  apply scalarBank_leftInverse_of_injective
  exact scalarBank_injective_of_nodal_functional x inverseIndexMass
    (fun j _ => inverseIndexMass_X_pow j) distinct size (sampleGram_quotient_kernel x unit)

section Actual

variable [Fintype ι] {A : Matrix ι ι K} {b : ι → K} {p : ℕ}

/-- Recover the real normalized rooted moment from the existing
cleared equation, with precisely the paid factorial supplied. -/
theorem moment_of_paid_factorial (hold : HasOrder p A b) (paid : (p.factorial : K) ≠ 0)
    (t : FiniteRootedTree) (j : ℕ) (hpaid : (t.order : ℕ)+j ≤ p) :
    b ⬝ᵥ (normalized A t * (clocks A)^j) = 1 / ((((t.order : ℕ)+j : ℕ) : K)) := by
  have pos := t.order.pos
  have unit := natCast_ne_zero_of_paid_factorial paid (by omega) hpaid
  exact (eq_div_iff unit).mpr (by simpa only [mul_comm] using cleared_moment hold t j hpaid)

/-- The literal old moment row on a paid normalized rooted column. -/
theorem momentRows_on_paid_column (hold : HasOrder p A b) (paid : (p.factorial : K) ≠ 0)
    (t : FiniteRootedTree) (j : Fin (r+1)) (limit : (t.order : ℕ)+j.val ≤ p) :
    (momentRows (r+1) b (clocks A) *ᵥ normalized A t) j =
      1 / (((t.order : ℕ)+j.val : ℕ) : K) := by
  rw [momentRows_apply]
  have read : TwoOrderMomentTail.read b (clocks A) j.val (normalized A t) =
      b ⬝ᵥ (normalized A t * (clocks A)^j.val) := by
    unfold TwoOrderMomentTail.read row dotProduct
    apply Finset.sum_congr rfl
    intro i _
    simp only [Pi.mul_apply]
    ac_rfl
  rw [read]
  exact moment_of_paid_factorial hold paid t j.val limit

/-- Build the actual coefficient decoder on the original selected
stage coordinates. All moments come from true ordinary order; the
only scalar kernel condition is the paid chosen Gram determinant. -/
theorem exists_paid_decoder_of_sampleGram [DecidableEq ι]
    (hold : HasOrder p A b) (paid : (p.factorial : K) ≠ 0)
    (pay : ∀ j : Fin (r+1), q+1+j.val ≤ p) (sample : σ → ι)
    (pure : ∀ i, PureAt A (sample i) (q+1))
    (distinct : Function.Injective (clocks A ∘ sample))
    (size : q+1 ≤ (r+1)+Fintype.card σ)
    (unit : IsUnit (sampleGram Finset.univ (clocks A ∘ sample) r).det) :
    ∃ D : Matrix (Fin (q+1)) ι K, IsDecoder A q D := by
  obtain ⟨L,inverse⟩ := scalarBank_leftInverse_of_sampleGram (clocks A ∘ sample) distinct size unit
  refine ⟨_,decoder_of_observationBank (momentRows (r+1) b (clocks A)) sample ?_ pure L inverse⟩
  intro t ht j
  exact momentRows_on_paid_column hold paid t j (by have := pay j; omega)

variable {η : Type*} [Fintype η]

private theorem field_head_normalized
    (U : Matrix η ι K) (B : Matrix η η K) (t : FiniteRootedTree) :
    head (normalized (tableau A U B) t) = normalized A t := by
  have action (y : ι ⊕ η → K) : head (tableau A U B *ᵥ y) = A *ᵥ head y := by
    funext i
    simp [head,tableau,Matrix.mulVec,dotProduct,Fintype.sum_sum_type]
  induction t with
  | leaf => simp [normalized_leaf]; rfl
  | butcherProduct t u ht hu =>
    rw [normalized_join,normalized_join]
    change head (normalized (tableau A U B) t) *
      ((u.order : K) • head (tableau A U B *ᵥ normalized (tableau A U B) u)) = _
    rw [action, ht, hu]

/-- The padded old moment rows ignore every new coordinate, also in
positive characteristic. Only the structural fixed-head identity is
needed, not a paid order claim for the enlarged tableau. -/
theorem prefixMomentRows_on_paid_field_column
    (U : Matrix η ι K) (B : Matrix η η K) (t : FiniteRootedTree) (j : Fin (r+1)) :
    (prefixMomentRows (r+1) A b *ᵥ normalized (tableau A U B) t) j =
      (momentRows (r+1) b (clocks A) *ᵥ normalized A t) j := by
  simp only [prefixMomentRows, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
    Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
  change (momentRows (r+1) b (clocks A) *ᵥ head (normalized (tableau A U B) t)) j = _
  rw [field_head_normalized U B t]
  rfl

/-- The same paid decoder on an old-plus-head tableau admits
already prescribed actual mixed samples, but cannot see any
unselected new coordinate. -/
theorem exists_paid_prefix_decoder_of_sampleGram [DecidableEq (ι ⊕ η)]
    {U : Matrix η ι K} {B : Matrix η η K}
    (hold : HasOrder p A b) (paid : (p.factorial : K) ≠ 0)
    (pay : ∀ j : Fin (r+1), q+1+j.val ≤ p) (sample : σ → ι ⊕ η)
    (pure : ∀ i, PureAt (tableau A U B) (sample i) (q+1))
    (distinct : Function.Injective (clocks (tableau A U B) ∘ sample))
    (size : q+1 ≤ (r+1)+Fintype.card σ)
    (unit : IsUnit (sampleGram Finset.univ (clocks (tableau A U B) ∘ sample) r).det) :
    ∃ D : Matrix (Fin (q+1)) (ι ⊕ η) K, IsDecoder (tableau A U B) q D ∧
      ∀ j : η, (∀ i, sample i ≠ Sum.inr j) → ∀ k, D k (Sum.inr j) = 0 := by
  obtain ⟨L,inverse⟩ := scalarBank_leftInverse_of_sampleGram _ distinct size unit
  refine ⟨_,decoder_of_observationBank (prefixMomentRows (r+1) A b) sample ?_ pure L inverse,
    fun j no k => prefix_bank_zero_on_unselected_tail A b sample L j no k⟩
  intro t ht j
  rw [prefixMomentRows_on_paid_field_column]
  exact momentRows_on_paid_column hold paid t j (by have := pay j; omega)

end Actual

end RKResearch.Certified.MixedMomentSampleDecoder
