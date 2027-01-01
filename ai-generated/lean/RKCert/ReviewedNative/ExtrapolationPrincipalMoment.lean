module
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

@[expose] public section
namespace RKResearch.Certified.ExtrapolationPrincipalMoment
open Polynomial
open scoped Polynomial BigOperators
variable {R : Type*} [CommRing R] [Nontrivial R]

/-- The weighted polynomial functional is controlled by the monomial
moments through the polynomial's degree. -/
theorem weighted_eval_degree (m n : ℕ) (x w : Fin m → R) (f : R[X]) (hf : f.natDegree ≤ n) :
    (∑ i, w i*f.eval (x i)) =
      ∑ k ∈ Finset.range (n+1), f.coeff k*(∑ i, w i*x i^k) := by
  simp_rw [eval_eq_sum_range' (Nat.lt_succ_of_le hf), Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem weighted_eval (m : ℕ) (x w : Fin m → R) (f : R[X]) (hf : f.natDegree ≤ m) :
    (∑ i, w i*f.eval (x i)) =
      ∑ k ∈ Finset.range (m+1), f.coeff k*(∑ i, w i*x i^k) :=
  weighted_eval_degree m m x w f hf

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

/-- Every moment beyond the paid range satisfies the recurrence of the
monic node polynomial. This needs neither distinct nodes nor divisions. -/
theorem moment_recurrence (m n : ℕ) (x w : Fin m→R) :
    ∑ k ∈ Finset.range (m+1), (∏ i, (X-C (x i))).coeff k *
      (∑ i,w i*x i^(n+k))=0 := by
  classical
  let f : R[X] := ∏ i, (X-C (x i))
  have hd : f.natDegree=m := by
    dsimp [f]
    rw [natDegree_prod_of_monic _ _ (fun i _=>monic_X_sub_C (x i))]
    simp
  have hz (i : Fin m) : f.eval (x i)=0 := by
    dsimp [f]
    rw [eval_prod]
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp
  have hh := weighted_eval_degree m m x (fun i=>w i*x i^n) f hd.le
  simp only [hz,mul_zero,Finset.sum_const_zero] at hh
  simp_rw [mul_assoc,← pow_add] at hh
  exact hh.symm

/-- The second unpaid moment is the first multiplied by the sum of
the nodes. -/
theorem second_unpaid (m : ℕ) (hm : 0<m) (x w : Fin m→R)
    (h : ∀ k<m, ∑ i,w i*x i^k=if k=0 then 1 else 0) :
    (∑ i,w i*x i^(m+1))= -(∏ i,-x i)*(∑ i,x i) := by
  classical
  let f : R[X] := ∏ i, (X-C (x i))
  have hmon : f.Monic := monic_prod_X_sub_C x Finset.univ
  have hd : f.natDegree=m := by
    dsimp [f]
    rw [natDegree_prod_of_monic _ _ (fun i _=>monic_X_sub_C (x i))]
    simp
  have hc : f.coeff m=1 := by rw [← hd,← leadingCoeff,hmon.leadingCoeff]
  have hnext : f.coeff (m-1)= -(∑ i,x i) := by
    change f.coeff (m-1)=_
    have hh : f.nextCoeff= -(∑ i,x i) := by
      dsimp [f]
      rw [Monic.nextCoeff_prod _ _ (fun i _=>monic_X_sub_C (x i))]
      simp [nextCoeff_X_sub_C,Finset.sum_neg_distrib]
    simpa [nextCoeff,hd,Nat.ne_of_gt hm] using hh
  have hh := moment_recurrence m 1 x w
  change (∑ k∈Finset.range (m+1), f.coeff k*(∑ i,w i*x i^(1+k)))=0 at hh
  rw [Finset.sum_range_succ,hc,one_mul] at hh
  have he : (∑ k∈Finset.range m, f.coeff k*(∑ i,w i*x i^(1+k))) =
      f.coeff (m-1)*(∑ i,w i*x i^m) := by
    rw [Finset.sum_eq_single (m-1)]
    · rw [show 1+(m-1)=m by omega]
    · intro k hk hne
      rw [h (1+k) (by have := Finset.mem_range.mp hk; omega)]
      simp
    · intro hnot
      exact False.elim (hnot (Finset.mem_range.mpr (by omega)))
  rw [he,hnext,first_unpaid m hm x w h,add_comm 1 m] at hh
  linear_combination hh

/-- Through the second unpaid moment, the error has only two
grid invariants: the nodal product and sum. -/
theorem polynomial_error_next (m : ℕ) (hm : 0<m) (x w : Fin m→R)
    (P : R[X]) (hP : P.natDegree≤m+1)
    (h : ∀ k<m, ∑ i,w i*x i^k=if k=0 then 1 else 0) :
    (∑ i,w i*P.eval (x i))-P.eval 0 =
      -(∏ i,-x i)*(P.coeff m+P.coeff (m+1)*(∑ i,x i)) := by
  rw [weighted_eval_degree m (m+1) x w P hP, Finset.sum_range_succ, Finset.sum_range_succ]
  have hl : (∑ k∈Finset.range m,P.coeff k*(∑ i,w i*x i^k))=P.coeff 0 := by
    rw [Finset.sum_eq_single 0]
    · rw [h 0 hm]; simp
    · intro k hk hn
      simp [h k (Finset.mem_range.mp hk),hn]
    · simp [hm]
  rw [hl,← coeff_zero_eq_eval_zero,first_unpaid m hm x w h,second_unpaid m hm x w h]
  ring

end RKResearch.Certified.ExtrapolationPrincipalMoment
