module

public import RKCert.ReviewedNative.MixedMomentSampleDecoder
public import RKCert.ReviewedNative.UnitBetaSquareMass
public import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Lean.Elab.Tactic.Omega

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

omit [Fintype σ] in
private theorem bank_moment [DecidableEq K] (v : Fin (q+1) → K) (j : Fin r) :
    mass (X^j.val*ofFn (q+1) v) = (scalarBank q r x *ᵥ v) (Sum.inl j) := by
  rw [ofFn_eq_sum_monomial, Finset.mul_sum, map_sum]
  change (∑ k : Fin (q+1), mass (X^j.val * monomial k.val (v k))) =
    ∑ k : Fin (q+1), (1/((j.val+k.val+1 : ℕ) : K))*v k
  apply Finset.sum_congr rfl
  intro k _
  rw [X_pow_mul_monomial, ← C_mul_X_pow_eq_monomial, mass_C_mul, mass_X_pow]
  rw [Nat.add_comm k.val j.val]
  simp only [Nat.cast_add, Nat.cast_one, one_div, mul_comm]

omit [CharZero K] [Fintype σ] in
private theorem bank_evaluation [DecidableEq K] (v : Fin (q+1) → K) (i : σ) :
    (ofFn (q+1) v).eval (x i) = (scalarBank q r x *ᵥ v) (Sum.inr i) := by
  rw [ofFn_eq_sum_monomial, eval_finsetSum]
  change (∑ k : Fin (q+1), (monomial k.val (v k)).eval (x i)) =
    ∑ k : Fin (q+1), x i ^ k.val * v k
  simp only [eval_monomial, mul_comm]

/-- Distinct sample sites reduce nonsingularity to a single definite
nodal square mass. The number of moments plus samples must cover the
coefficient dimension, including rectangular banks with extra rows. -/
theorem scalarBank_injective_of_nodal_square
    (distinct : Function.Injective x) (size : q+1 ≤ r+Fintype.card σ)
    (definite : ∀ Q : K[X], Q ≠ 0 → Q.natDegree < r →
      mass (Lagrange.nodal Finset.univ x * Q^2) ≠ 0) :
    Function.Injective (scalarBank q r x).mulVecLin := by
  classical
  apply (injective_iff_map_eq_zero _).mpr
  intro v kernel
  apply (injective_ofFn (q+1))
  rw [map_zero]
  let P := ofFn (q+1) v
  change P = 0
  by_contra nonzero
  have bank0 : scalarBank q r x *ᵥ v = 0 := kernel
  have roots (i : σ) : P.eval (x i) = 0 := by
    rw [show P = ofFn (q+1) v from rfl, bank_evaluation (r:=r) x v i, bank0, Pi.zero_apply]
  let W := Lagrange.nodal Finset.univ x
  have factor : W ∣ P := Fintype.prod_dvd_of_coprime (pairwise_coprime_X_sub_C distinct)
    (fun i => dvd_iff_isRoot.mpr (roots i))
  obtain ⟨Q, hQ⟩ := factor
  have Qne : Q ≠ 0 := by rintro rfl; exact nonzero (hQ.trans (mul_zero W))
  have top : P.natDegree < q+1 := ofFn_natDegree_lt (Nat.succ_pos _) _
  have Wdeg : W.natDegree = Fintype.card σ := by simp [W]
  have Wne : W ≠ 0 := Lagrange.nodal_ne_zero
  rw [hQ, natDegree_mul Wne Qne, Wdeg] at top
  have degree : Q.natDegree < r := by omega
  have moments (j : Fin r) : mass (X^j.val*P) = 0 := by
    rw [show P = ofFn (q+1) v from rfl, bank_moment x v j, bank0, Pi.zero_apply]
  have paid : mass (Q*P) = 0 := by
    conv_lhs => rw [Q.as_sum_range_C_mul_X_pow' degree]
    rw [Finset.sum_mul, map_sum]
    apply Finset.sum_eq_zero
    intro j hj
    rw [mul_assoc, mass_C_mul, moments ⟨j,Finset.mem_range.mp hj⟩, mul_zero]
  have same : Q*P = W*Q^2 := by rw [hQ,pow_two]; ring
  exact definite Q Qne degree (same ▸ paid)

omit [CharZero K] in
private theorem exists_matrix_leftInverse {κ ρ : Type*} [Fintype κ] [Fintype ρ]
    [DecidableEq κ] [DecidableEq ρ]
    (M : Matrix ρ κ K) (injective : Function.Injective M.mulVecLin) :
    ∃ L : Matrix κ ρ K, L*M=1 := by
  classical
  obtain ⟨f,hf⟩ := M.mulVecLin.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr injective)
  refine ⟨LinearMap.toMatrix' f, ?_⟩
  have eq := congrArg (fun g : (κ → K) →ₗ[K] κ → K => LinearMap.toMatrix' g) hf
  rw [LinearMap.toMatrix'_comp, ← Matrix.toLin'_apply' M, LinearMap.toMatrix'_toLin',
    LinearMap.toMatrix'_id] at eq
  exact eq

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
  apply exists_matrix_leftInverse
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
