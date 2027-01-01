module
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.ExtrapolationPrincipalMoment
open Polynomial
open scoped Polynomial BigOperators
variable {R : Type*} [CommRing R] [Nontrivial R]

/-- The weighted polynomial functional is controlled by the monomial
moments through the polynomial's degree. -/
theorem weighted_eval (m : ℕ) (x w : Fin m → R) (f : R[X]) (hf : f.natDegree ≤ m) :
    (∑ i, w i*f.eval (x i)) =
      ∑ k ∈ Finset.range (m+1), f.coeff k*(∑ i, w i*x i^k) := by
  simp_rw [eval_eq_sum_range' (Nat.lt_succ_of_le hf), Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Exactness for degree less than m leaves only the degree-m
coefficient in the error for a polynomial of degree at most m. -/
theorem residual (m : ℕ) (hm : 0 < m) (x w : Fin m → R) (f : R[X])
    (hf : f.natDegree ≤ m)
    (h : ∀ k < m, ∑ i, w i*x i^k = if k=0 then 1 else 0) :
    (∑ i, w i*f.eval (x i))-f.eval 0 =
      f.coeff m*(∑ i, w i*x i^m) := by
  rw [weighted_eval m x w f hf, Finset.sum_range_succ]
  have hl : (∑ k ∈ Finset.range m, f.coeff k*(∑ i, w i*x i^k)) = f.coeff 0 := by
    rw [Finset.sum_eq_single 0]
    · rw [h 0 hm]; simp
    · intro k hk hn
      simp [h k (Finset.mem_range.mp hk), hn]
    · simp [hm]
  rw [hl, ← coeff_zero_eq_eval_zero]
  ring

/-- The first unpaid monomial moment has an exact product formula,
with no need for field operations or distinct-node assumptions beyond
the given moment identities. -/
theorem first_unpaid (m : ℕ) (hm : 0 < m) (x w : Fin m → R)
    (h : ∀ k < m, ∑ i, w i*x i^k = if k=0 then 1 else 0) :
    (∑ i, w i*x i^m) = -(∏ i, -x i) := by
  classical
  let f : R[X] := ∏ i, (X-C (x i))
  have hmon : f.Monic := monic_prod_X_sub_C x Finset.univ
  have hd : f.natDegree=m := by
    dsimp [f]
    rw [natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C (x i))]
    simp
  have hc : f.coeff m=1 := by rw [← hd, ← leadingCoeff, hmon.leadingCoeff]
  have hz : ∀ i, f.eval (x i)=0 := by
    intro i
    dsimp [f]
    rw [eval_prod]
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp
  have he := residual m hm x w f hd.le h
  simp only [hz, mul_zero, Finset.sum_const_zero, zero_sub, hc, one_mul] at he
  rw [← he]
  simp [f, eval_prod]

/-- For any family of grade-m error polynomials with fixed leading
coefficients the complete signed error profile is a common product
multiple, regardless of the normalization of its coordinates. -/
theorem polynomial_error (m : ℕ) (hm : 0 < m) (x w : Fin m → R)
    (f : R[X]) (hf : f.natDegree ≤ m)
    (h : ∀ k < m, ∑ i, w i*x i^k = if k=0 then 1 else 0) :
    (∑ i, w i*f.eval (x i))-f.eval 0 = -(∏ i, -x i)*f.coeff m := by
  rw [residual m hm x w f hf h, first_unpaid m hm x w h, mul_comm]

end RKResearch.Certified.ExtrapolationPrincipalMoment
