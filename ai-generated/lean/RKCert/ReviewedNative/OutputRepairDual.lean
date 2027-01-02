module
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Ring.Abs

@[expose] public section
namespace RKResearch.Certified.OutputRepairDual
open scoped BigOperators
variable {I J K : Type*} [Fintype I] [Fintype J]
variable [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]

/-- The linear order constraints and an absolute dual bound certify a
lower bound on the cost of a signed output correction. -/
theorem dual_bound (M : J→I→K) (r y : J→K) (d : I→K)
    (h : ∀ j, ∑ i,M j i*d i=r j)
    (hy : ∀ i, |∑ j,y j*M j i| ≤ 1) :
    ∑ j,y j*r j ≤ ∑ i,|d i| := by
  classical
  calc
    ∑ j,y j*r j = ∑ j,∑ i,y j*(M j i*d i) := by
      simp only [← Finset.mul_sum,h]
    _ = ∑ i,(∑ j,y j*M j i)*d i := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      simp only [Finset.sum_mul,mul_assoc]
    _ ≤ ∑ i,|d i| := by
      apply Finset.sum_le_sum
      intro i _
      calc
        _ ≤ |(∑ j,y j*M j i)*d i| := le_abs_self _
        _ = |∑ j,y j*M j i| * |d i| := abs_mul _ _
        _ ≤ 1 * |d i| := mul_le_mul_of_nonneg_right (hy i) (abs_nonneg _)
        _ = _ := one_mul _

theorem dual_optimal (M : J→I→K) (r y : J→K) (d e : I→K)
    (h : ∀ j, ∑ i,M j i*e i=r j)
    (hy : ∀ i, |∑ j,y j*M j i| ≤ 1)
    (he : ∑ j,y j*r j=∑ i,|d i|) :
    ∑ i,|d i| ≤ ∑ i,|e i| := by
  rw [← he]
  exact dual_bound M r y e h hy

end RKResearch.Certified.OutputRepairDual
