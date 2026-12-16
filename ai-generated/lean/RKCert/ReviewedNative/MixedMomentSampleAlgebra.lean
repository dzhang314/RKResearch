module

public import RKCert.ReviewedNative.MixedMomentSampleDecoder
public import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Lean.Elab.Tactic.Omega

@[expose] public section

/-! # The common sample-kernel reduction

The functional need only match the paid monomials. The quotient
condition is nondegeneracy of its moment pairing, which need not
be a definite square mass in an unordered field.
-/

namespace RKResearch.Certified.MixedMomentSampleDecoder

open Polynomial
open scoped Matrix

variable {σ K : Type*} [Fintype σ] [Field K] {r q : ℕ} (x : σ → K)

omit [Fintype σ] in
private theorem functional_bank_moment [DecidableEq K] (I : K[X] →ₗ[K] K)
    (monomialMoments : ∀ j < q+r, I (X^j) = 1 / ((j+1 : ℕ) : K))
    (v : Fin (q+1) → K) (j : Fin r) :
    I (X^j.val*ofFn (q+1) v) = (scalarBank q r x *ᵥ v) (Sum.inl j) := by
  rw [ofFn_eq_sum_monomial, Finset.mul_sum, map_sum]
  change (∑ k : Fin (q+1), I (X^j.val * monomial k.val (v k))) =
    ∑ k : Fin (q+1), (1/((j.val+k.val+1 : ℕ) : K))*v k
  apply Finset.sum_congr rfl
  intro k _
  rw [X_pow_mul_monomial, ← C_mul_X_pow_eq_monomial,
    ← Polynomial.smul_eq_C_mul, map_smul, smul_eq_mul, Nat.add_comm k.val j.val]
  rw [monomialMoments _ (by have := j.isLt; have := k.isLt; omega),mul_comm]

omit [Fintype σ] in
private theorem functional_bank_evaluation [DecidableEq K] (v : Fin (q+1) → K) (i : σ) :
    (ofFn (q+1) v).eval (x i) = (scalarBank q r x *ᵥ v) (Sum.inr i) := by
  rw [ofFn_eq_sum_monomial, eval_finsetSum]
  change (∑ k : Fin (q+1), (monomial k.val (v k)).eval (x i)) =
    ∑ k : Fin (q+1), x i ^ k.val * v k
  simp only [eval_monomial, mul_comm]

/-- Once the samples force a nodal factor, the moment equations
become exactly the lower-degree pairing against that nodal weight.
Triviality of this pairing's kernel pays the original mixed bank. -/
theorem scalarBank_injective_of_nodal_functional (I : K[X] →ₗ[K] K)
    (monomialMoments : ∀ j < q+r, I (X^j) = 1 / ((j+1 : ℕ) : K))
    (distinct : Function.Injective x) (size : q+1 ≤ r+Fintype.card σ)
    (nondegenerate : ∀ Q : K[X], Q.natDegree < r →
      (∀ j : Fin r, I (X^j.val * (Lagrange.nodal Finset.univ x * Q)) = 0) → Q = 0) :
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
    rw [show P = ofFn (q+1) v from rfl, functional_bank_evaluation (r:=r) x v i, bank0, Pi.zero_apply]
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
  apply Qne (nondegenerate Q degree ?_)
  intro j
  change I (X^j.val*(W*Q)) = 0
  rw [← hQ,show P = ofFn (q+1) v from rfl,
    functional_bank_moment x I monomialMoments v j, bank0, Pi.zero_apply]

/-- A functional proof of injectivity gives a coefficient matrix
inverse of the existing scalar bank, even if the bank is rectangular. -/
theorem scalarBank_leftInverse_of_injective
    (injective : Function.Injective (scalarBank q r x).mulVecLin) :
    ∃ L : Matrix (Fin (q+1)) (Fin r ⊕ σ) K, L * scalarBank q r x = 1 := by
  classical
  let M := scalarBank q r x
  obtain ⟨f,hf⟩ := M.mulVecLin.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr injective)
  refine ⟨LinearMap.toMatrix' f, ?_⟩
  have eq := congrArg (fun g : (Fin (q+1) → K) →ₗ[K] Fin (q+1) → K => LinearMap.toMatrix' g) hf
  rw [LinearMap.toMatrix'_comp, ← Matrix.toLin'_apply' M, LinearMap.toMatrix'_toLin',
    LinearMap.toMatrix'_id] at eq
  exact eq

end RKResearch.Certified.MixedMomentSampleDecoder
