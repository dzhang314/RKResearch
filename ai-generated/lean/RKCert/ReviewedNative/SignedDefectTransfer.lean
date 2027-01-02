module
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

@[expose] public section
namespace RKResearch.Certified.SignedDefectTransfer
open scoped BigOperators
variable {I R : Type*} [Fintype I] [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

/-- A vanishing signed square transfers the negative output mass bound
to the positive output's squared defects. -/
theorem positive_square_bound (u v x : I → R)
    (hv : ∀ i, 0 ≤ v i) (hx : ∀ i, |x i| ≤ 1)
    (he : ∑ i, u i * x i^2 = ∑ i, v i * x i^2) :
    ∑ i, u i * x i^2 ≤ ∑ i, v i := by
  rw [he]
  apply Finset.sum_le_sum
  intro i _
  have h := mul_le_mul_of_nonneg_left
    (show x i ^ 2 ≤ 1 by
      have hh := mul_le_mul_of_nonneg_right (hx i) (abs_nonneg (x i))
      rw [one_mul, ← abs_mul, ← pow_two, abs_of_nonneg (sq_nonneg _)] at hh
      exact hh.trans (hx i)) (hv i)
  simpa using h

/-- A square-free form of the weighted Cauchy bound, valid without
square roots, division or field completeness. -/
theorem positive_abs_young (u v x : I → R) (t : R)
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i)
    (hx : ∀ i, |x i| ≤ 1)
    (he : ∑ i, u i * x i^2 = ∑ i, v i * x i^2) :
    2*t*(∑ i,u i*|x i|) ≤ t^2*(∑ i,u i) + ∑ i,v i := by
  have h := positive_square_bound u v x hv hx he
  calc
    _ = ∑ i, 2*t*(u i*|x i|) := Finset.mul_sum _ _ _
    _ ≤ ∑ i, (t^2*u i + u i*x i^2) := by
      apply Finset.sum_le_sum
      intro i _
      have hh : 0 ≤ u i * (t - |x i|)^2 := mul_nonneg (hu i) (sq_nonneg _)
      have ha : |x i|^2 = x i^2 := by rw [pow_two, ← abs_mul, ← pow_two, abs_of_nonneg (sq_nonneg _)]
      calc
        2*t*(u i*|x i|) ≤ t^2*u i + u i*|x i|^2 := by nlinarith only [hh]
        _ = _ := by rw [ha]
    _ = t^2*(∑ i,u i)+∑ i,u i*x i^2 := by
      rw [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ _ := add_le_add_right h _

/-- Abstract rational gap implied by a quantitative signed-defect
bound. The hypotheses are the squared, division-free version. -/
theorem cancellation_gap (L H d : R) (hL : 0 ≤ L) (hH : 0 ≤ H)
    (hd : 0 ≤ d)
    (hs : L ≤ (1+H)*d ∨ (L-(1+H)*d)^2 ≤ H^2*d*(1+d)) :
    L^2 ≤ (H^2+2*L*(1+H))*d := by
  rcases hs with h | h
  · have hh := mul_le_mul_of_nonneg_left h hL
    have h1 : 0 ≤ L*(1+H)*d := mul_nonneg (mul_nonneg hL (by positivity)) hd
    have h2 : 0 ≤ H^2*d := mul_nonneg (sq_nonneg _) hd
    nlinarith only [hh,h1,h2]
  · have h1 : 0 ≤ d^2 := sq_nonneg _
    have h2 : 0 ≤ H*d^2 := mul_nonneg hH h1
    nlinarith only [h,h1,h2]
end RKResearch.Certified.SignedDefectTransfer
