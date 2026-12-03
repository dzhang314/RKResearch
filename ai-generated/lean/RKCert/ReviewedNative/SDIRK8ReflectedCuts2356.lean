module

public import RKCert.ReviewedNative.GradedReflectedCutSchedule
public import RKCert.ReviewedNative.SDIRK8FiveCutRows
import Mathlib.Tactic.LinearCombination

@[expose] public section
namespace RKResearch.Certified.Graded.ShiftedWords.Mirror
variable {K : Type*} [Field K] [CharZero K]

/-- Reverse the five actual scalar incidences, including both triple marks.
All four original clocks remain free and all axis-map ranks are allowed. -/
theorem cuts2356 (g x y z w : K)
    (rows : FiveCuts g 2 3 5 6 x y z w) :
    FiveCuts g 1 2 4 5 (1-w) (1-z) (1-y) (1-x) := by
  constructor
  · have original:=rows.bd
    have full:=scale_reverse g 1 [(3,y)] [(6,w)] [(1,1-w)] [(4,1-y)] rfl (by change (-(-(1:K)))=1;simp)
    have left:=scale_reverse g (-1) [(3,y)] [] [] [(4,1-y)] rfl (rfl)
    have right:=scale_reverse g (-1) [] [(6,w)] [(1,1-w)] [] rfl (rfl)
    unfold covariance at original ⊢
    rw [full,left,right] at original
    linear_combination original
  · have original:=rows.ad
    have full:=scale_reverse g 1 [(2,x)] [(6,w)] [(1,1-w)] [(5,1-x)] rfl (by change (-(-(1:K)))=1;simp)
    have left:=scale_reverse g (-1) [(2,x)] [] [] [(5,1-x)] rfl (rfl)
    have right:=scale_reverse g (-1) [] [(6,w)] [(1,1-w)] [] rfl (rfl)
    unfold covariance at original ⊢
    rw [full,left,right] at original
    linear_combination original
  · have original:=rows.ac
    have full:=scale_reverse g 1 [(2,x)] [(5,z)] [(2,1-z)] [(5,1-x)] rfl (by change (-(-(1:K)))=1;simp)
    have left:=scale_reverse g (-1) [(2,x)] [] [] [(5,1-x)] rfl (rfl)
    have right:=scale_reverse g (-1) [] [(5,z)] [(2,1-z)] [] rfl (rfl)
    unfold covariance at original ⊢
    rw [full,left,right] at original
    linear_combination original
  · have original:=rows.abd
    have full:=scale_reverse g (-1) [(2,x),(3,y)] [(6,w)] [(1,1-w)] [(4,1-y),(5,1-x)] rfl (by change (-(-(-(1:K))))=(-1);simp)
    have left:=scale_reverse g 1 [(2,x),(3,y)] [] [] [(4,1-y),(5,1-x)] rfl (by change (-(-(1:K)))=1;simp)
    have right:=scale_reverse g (-1) [] [(6,w)] [(1,1-w)] [] rfl (rfl)
    unfold covariance at original ⊢
    rw [full,left,right] at original
    linear_combination -original
  · have original:=rows.acd
    have full:=scale_reverse g (-1) [(2,x)] [(5,z),(6,w)] [(1,1-w),(2,1-z)] [(5,1-x)] rfl (by change (-(-(-(1:K))))=(-1);simp)
    have left:=scale_reverse g (-1) [(2,x)] [] [] [(5,1-x)] rfl (rfl)
    have right:=scale_reverse g 1 [] [(5,z),(6,w)] [(1,1-w),(2,1-z)] [] rfl (by change (-(-(1:K)))=1;simp)
    unfold covariance at original ⊢
    rw [full,left,right] at original
    linear_combination -original

end RKResearch.Certified.Graded.ShiftedWords.Mirror
