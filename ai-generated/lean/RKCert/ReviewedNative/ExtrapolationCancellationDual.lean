module
public import RKCert.ReviewedNative.ExtrapolationPrincipalMoment
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

@[expose] public section
namespace RKResearch.Certified.ExtrapolationCancellationDual
open Polynomial
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Every bounded polynomial of paid degree gives a lower certificate for
the absolute weight sum of an extrapolation rule. -/
theorem certificate (m : ℕ) (hm : 0<m) (x w : Fin m→K) (P : K[X])
    (hP : P.natDegree < m)
    (h : ∀ k<m, ∑ i,w i*x i^k=if k=0 then 1 else 0)
    (hb : ∀ i, |P.eval (x i)|≤1) : |P.eval 0| ≤ ∑ i,|w i| := by
  have he := ExtrapolationPrincipalMoment.residual m hm x w P hP.le h
  rw [coeff_eq_zero_of_natDegree_lt hP,zero_mul,sub_eq_zero] at he
  rw [← he]
  calc
    _ ≤ ∑ i, |w i*P.eval (x i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, |w i| := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left (hb i) (abs_nonneg _)).trans_eq (mul_one _)

variable {I : Type*} [Fintype I]

/-- Combining contributions to one shared stage cannot erase more of
the negative weight mass than the maximal fraction assigned to that stage. -/
theorem merge_gap (w a : I→K) (alpha : K)
    (hw : ∑ i,w i=1) (ha : ∀ i,a i≤alpha) :
    1+(1-alpha)*((∑ i,|w i|)-1) ≤
      (∑ i,(1-a i)*|w i|)+|∑ i,a i*w i| := by
  calc
    _ = 1+(1-alpha)*(∑ i,(|w i|-w i)) := by
      rw [Finset.sum_sub_distrib,hw]
    _ ≤ 1+∑ i,(1-a i)*(|w i|-w i) := by
      apply add_le_add (le_refl _)
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      exact mul_le_mul_of_nonneg_right (by linarith [ha i])
        (sub_nonneg.mpr (le_abs_self _))
    _ = (∑ i,(1-a i)*|w i|)+∑ i,a i*w i := by
      simp_rw [mul_sub,Finset.sum_sub_distrib,sub_mul,one_mul]
      simp_rw [Finset.sum_sub_distrib]
      rw [hw]
      ring
    _ ≤ _ := add_le_add (le_refl _) (le_abs_self _)

end RKResearch.Certified.ExtrapolationCancellationDual
