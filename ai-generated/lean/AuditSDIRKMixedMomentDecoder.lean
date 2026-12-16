module

import RKCert.ReviewedNative.SignedSampleMomentBank
import RKCert.ReviewedNative.ProtectedTail
import Lean.Elab.Tactic.Omega

open RKResearch RKResearch.Certified RKResearch.Certified.TwoDonorDense
  RKResearch.Certified.TwoOrderMomentTail RKResearch.Certified.MixedMomentSampleDecoder
  RKCert.ReviewedNative.UnitBetaSquareMass FiniteRootedTree Polynomial
open scoped Matrix FiniteRootedTree

variable {K ι η : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [Fintype ι] [Fintype η] {n k : ℕ}
    {A : Matrix ι ι K} {b : ι → K} {U : Matrix η ι K} {B : Matrix η η K}

/-- The base q=n decoder for high rows through size n+1, using the
actual old tableau only. There is no supplied scalar inverse. -/
private theorem base_two_donor_bank [DecidableEq ι] (size : 1 ≤ n)
    (hold : HasOrder (2*n-1) A b) (sample : Fin 2 → ι)
    (pure : ∀ i, PureAt A (sample i) (n+1))
    (distinct : Function.Injective (clocks A ∘ sample))
    (negative : ∀ i, clocks A (sample i) < 0) :
    ∃ D : Matrix (Fin (n+1)) ι K, IsDecoder A n D := by
  have pay (j : Fin (n-1)) : n+1+j.val ≤ 2*n-1 := by
    have := j.isLt
    omega
  have enough : n+1 ≤ n-1+Fintype.card (Fin 2) := by
    rw [Fintype.card_fin]
    omega
  exact exists_decoder_of_nonpositive_bank hold pay sample pure distinct
    (fun i => (negative i).le) enough

/-- The literal mixed bank for size n+k combines n−k old weighted
moments and 2k individual stages that may lie on either side of the
old/head split. This also covers k=1 without another inversion proof. -/
private theorem borrowed_prefix_polynomial_decoder [DecidableEq (ι ⊕ η)]
    (size : 1 ≤ n) (cap : k ≤ n)
    (hold : HasOrder (2*n-1) A b) (sample : Fin (2*k) → ι ⊕ η)
    (pure : ∀ i, PureAt (tableau A U B) (sample i) (n+k))
    (distinct : Function.Injective (clocks (tableau A U B) ∘ sample))
    (negative : ∀ i, clocks (tableau A U B) (sample i) < 0) :
    ∃ D : (ι ⊕ η → K) →ₗ[K] K[X],
      ∀ t : FiniteRootedTree, (t.order : ℕ) ≤ n+k →
        D (normalized (tableau A U B) t) = X^((t.order : ℕ)-1) := by
  have eq : n+k-1+1=n+k := by omega
  have pay (j : Fin (n-k)) : n+k-1+1+j.val≤2*n-1 := by
    have := j.isLt
    omega
  have enough : n+k-1+1 ≤ n-k+Fintype.card (Fin (2*k)) := by
    rw [Fintype.card_fin]
    omega
  obtain ⟨D,hD,_⟩ := exists_decoder_of_nonpositive_prefix hold pay sample
    (fun i => by rw [eq]; exact pure i) distinct (fun i => (negative i).le) enough
  refine ⟨polynomialDecoder D, fun t ht => polynomialDecoder_normalized hD t ?_⟩
  simpa only [eq] using ht

#check @twoDonorDecoder
#check @decoder_of_observed_columns
#check @decoder_of_prefix_bank
#check @prefix_bank_zero_on_unselected_tail
#check @polynomialDecoder_normalized
#check @mass_nonpositive_nodal_square_pos
#check @scalarBank_injective_of_nodal_square
#check @scalarBank_leftInverse_of_nonpositive
#check @exists_decoder_of_nonpositive_bank
#check @exists_decoder_of_nonpositive_prefix
#check @base_two_donor_bank
#check @borrowed_prefix_polynomial_decoder
#check @pureAt_of_decoded_predecessor

#print axioms twoDonorDecoder
#print axioms decoder_of_observed_columns
#print axioms decoder_of_prefix_bank
#print axioms prefix_bank_zero_on_unselected_tail
#print axioms polynomialDecoder_normalized
#print axioms mass_nonpositive_nodal_square_pos
#print axioms scalarBank_injective_of_nodal_square
#print axioms scalarBank_leftInverse_of_nonpositive
#print axioms exists_decoder_of_nonpositive_bank
#print axioms exists_decoder_of_nonpositive_prefix
#print axioms base_two_donor_bank
#print axioms borrowed_prefix_polynomial_decoder
