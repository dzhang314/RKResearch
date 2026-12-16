module

public import RKCert.ReviewedNative.MixedMomentSampleAlgebra
public import RKCert.ReviewedNative.UnitBetaSquareMass
import Mathlib.Tactic.Ring

@[expose] public section

/-! # Negative sample banks have exact algebraic inverses

A kernel column gives a polynomial with the sample roots. Divide by
their nodal product and test against the quotient. The last condition
is a formal square-mass statement, not an analytic integral.
-/

namespace RKResearch.Certified.MixedMomentSampleDecoder

open Polynomial FiniteRootedTree TwoDonorDense TwoOrderMomentTail
  RKCert.ReviewedNative.UnitBetaSquareMass
open scoped Matrix

section Algebra

variable {σ K : Type*} [Fintype σ] [Field K] [CharZero K] {r q : ℕ}
    (x : σ → K)

/-- Distinct sample sites reduce nonsingularity to a single definite
nodal square mass. The number of moments plus samples must cover the
coefficient dimension, including rectangular banks with extra rows. -/
theorem scalarBank_injective_of_nodal_square
    (distinct : Function.Injective x) (size : q+1 ≤ r+Fintype.card σ)
    (definite : ∀ Q : K[X], Q ≠ 0 → Q.natDegree < r →
      mass (Lagrange.nodal Finset.univ x * Q^2) ≠ 0) :
    Function.Injective (scalarBank q r x).mulVecLin := by
  have mono (j : ℕ) (_ : j < q+r) : mass (X^j : K[X]) = 1 / ((j+1 : ℕ) : K) := by
    rw [mass_X_pow, Nat.cast_add, Nat.cast_one, one_div]
  apply scalarBank_injective_of_nodal_functional x mass mono distinct size
  intro Q degree moments
  by_contra nonzero
  let W := Lagrange.nodal Finset.univ x
  have lift := congrArg (fun P : K[X] => mass (P*(W*Q)))
    (Q.as_sum_range_C_mul_X_pow' degree)
  have paid : mass (Q*(W*Q)) = 0 := by
    rw [lift, Finset.sum_mul, map_sum]
    apply Finset.sum_eq_zero
    intro j hj
    rw [mul_assoc, mass_C_mul, moments ⟨j,Finset.mem_range.mp hj⟩, mul_zero]
  have same : Q*(W*Q) = W*Q^2 := by ring
  exact definite Q nonzero degree (same ▸ paid)

end Algebra

section Ordered

variable {σ K : Type*} [Fintype σ] [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Nonpositive distinct sites pay every mixed bank of sufficient
size, by the algebraic unit square mass. In particular this covers
distinct negative samples in the rational borrowed-depth construction. -/
theorem scalarBank_leftInverse_of_nonpositive {q r : ℕ} (x : σ → K)
    (distinct : Function.Injective x) (nonpos : ∀ i, x i ≤ 0)
    (size : q+1 ≤ r+Fintype.card σ) :
    ∃ L : Matrix (Fin (q+1)) (Fin r ⊕ σ) K, L * scalarBank q r x = 1 := by
  classical
  apply scalarBank_leftInverse_of_injective
  apply scalarBank_injective_of_nodal_square x distinct size
  intro Q hQ _
  have pos := mass_nonpositive_nodal_square_pos (Finset.univ : Finset σ) x
    (fun i _ => nonpos i) 0 hQ
  exact ne_of_gt (by simpa only [Lagrange.nodal_eq, pow_zero, mul_one] using pos)

end Ordered

section Actual

variable {ι η σ K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [Fintype ι] [Fintype σ] {p q r : ℕ}

/-- The actual one-tableau decoder, obtained without a supplied
inverse. The sample clocks are those of the actual stage indices. -/
theorem exists_decoder_of_nonpositive_bank [DecidableEq ι]
    {A : Matrix ι ι K} {b : ι → K} (hold : HasOrder p A b)
    (pay : ∀ j : Fin r, q+1+j.val ≤ p) (sample : σ → ι)
    (pure : ∀ i, PureAt A (sample i) (q+1))
    (distinct : Function.Injective (clocks A ∘ sample))
    (nonpos : ∀ i, clocks A (sample i) ≤ 0) (size : q+1 ≤ r+Fintype.card σ) :
    ∃ D : Matrix (Fin (q+1)) ι K, IsDecoder A q D := by
  obtain ⟨L, inverse⟩ := scalarBank_leftInverse_of_nonpositive (clocks A ∘ sample) distinct nonpos size
  exact ⟨_, decoder_of_single_bank hold pay sample pure L inverse⟩

variable [Fintype η] [DecidableEq (ι ⊕ η)]

/-- Borrow from any selected pure rows on the actual enlarged
tableau. No inverse is supplied: distinct nonpositive clocks and the
number of paid channels already give it. -/
theorem exists_decoder_of_nonpositive_prefix {A : Matrix ι ι K} {b : ι → K}
    {U : Matrix η ι K} {B : Matrix η η K} (hold : HasOrder p A b)
    (pay : ∀ j : Fin r, q+1+j.val ≤ p) (sample : σ → ι ⊕ η)
    (pure : ∀ i, PureAt (tableau A U B) (sample i) (q+1))
    (distinct : Function.Injective (clocks (tableau A U B) ∘ sample))
    (nonpos : ∀ i, clocks (tableau A U B) (sample i) ≤ 0) (size : q+1 ≤ r+Fintype.card σ) :
    ∃ D : Matrix (Fin (q+1)) (ι ⊕ η) K, IsDecoder (tableau A U B) q D ∧
      ∀ j : η, (∀ i, sample i ≠ Sum.inr j) → ∀ k, D k (Sum.inr j) = 0 := by
  obtain ⟨L, inverse⟩ := scalarBank_leftInverse_of_nonpositive
    (clocks (tableau A U B) ∘ sample) distinct nonpos size
  exact ⟨_, decoder_of_prefix_bank hold pay sample pure L inverse,
    fun j unselected k => prefix_bank_zero_on_unselected_tail A b sample L j unselected k⟩

end Actual

end RKResearch.Certified.MixedMomentSampleDecoder
