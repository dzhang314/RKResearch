module

public import RKTwoEndedBackwardProjection
public import RKTwoEndedHankelMoments

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-! # Exact small alternatives at the two-ended Hankel edge.
The printed rational coefficients are checked as polynomial identities. -/
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen
open Polynomial
open scoped Classical

noncomputable section
variable {K : Type*} [Field K] [CharZero K]

private theorem zero_slope_moment0 (y u : K) (e : y^2-7*y+1=0) (row : (35/2:K)*y*u+(80*y-10)=0) :
    (35/2:K)*y*twoEndedHankelMoment (twoEndedForwardCubic ((5/6:K)*(y+1)) u) ((5/6:K)*(y+1)) y 0=((-1569769/96:K)*y+(38171/16:K)) := by
  rw [two_ended_cubic_hankel_moment]
  norm_num [twoEndedUnitMonomial]
  linear_combination ((25/288:K)*y^4+(-125/864:K)*y^3+(1/9:K)*y^2+(-31/1440:K)*y+(11/4320:K))*row+((-625/1296:K)*y^4+(-33625/3888:K)*y^3+(-386125/7776:K)*y^2+(-1354105/3888:K)*y+(-515303/216:K))*e

private theorem zero_slope_moment1 (y u : K) (e : y^2-7*y+1=0) (row : (35/2:K)*y*u+(80*y-10)=0) :
    (35/2:K)*y*twoEndedHankelMoment (twoEndedForwardCubic ((5/6:K)*(y+1)) u) ((5/6:K)*(y+1)) y 1=((-2756057/288:K)*y+(402103/288:K)) := by
  rw [two_ended_cubic_hankel_moment]
  norm_num [twoEndedUnitMonomial]
  linear_combination ((25/432:K)*y^4+(-25/192:K)*y^3+(281/2880:K)*y^2+(-187/8640:K)*y+(1/448:K))*row+((-625/1944:K)*y^4+(-10625/1944:K)*y^3+(-223525/7776:K)*y^2+(-528557/2592:K)*y+(-703669/504:K))*e

private theorem zero_slope_moment2 (y u : K) (e : y^2-7*y+1=0) (row : (35/2:K)*y*u+(80*y-10)=0) :
    (35/2:K)*y*twoEndedHankelMoment (twoEndedForwardCubic ((5/6:K)*(y+1)) u) ((5/6:K)*(y+1)) y 2=((-317545/48:K)*y+(277975/288:K)) := by
  rw [two_ended_cubic_hankel_moment]
  norm_num [twoEndedUnitMonomial]
  linear_combination ((25/576:K)*y^4+(-65/576:K)*y^3+(17/192:K)*y^2+(-85/4032:K)*y+(1/504:K))*row+((-625/2592:K)*y^4+(-3425/864:K)*y^3+(-50975/2592:K)*y^2+(-852965/6048:K)*y+(-648595/672:K))*e

private theorem zero_slope_moment3 (y u : K) (e : y^2-7*y+1=0) (row : (35/2:K)*y*u+(80*y-10)=0) :
    (35/2:K)*y*twoEndedHankelMoment (twoEndedForwardCubic ((5/6:K)*(y+1)) u) ((5/6:K)*(y+1)) y 3=((-135179/27:K)*y+(631115/864:K)) := by
  rw [two_ended_cubic_hankel_moment]
  norm_num [twoEndedUnitMonomial]
  linear_combination ((5/144:K)*y^4+(-85/864:K)*y^3+(163/2016:K)*y^2+(-41/2016:K)*y+(11/6048:K))*row+((-125/648:K)*y^4+(-6025/1944:K)*y^3+(-401425/27216:K)*y^2+(-1453045/13608:K)*y+(-490855/672:K))*e

private theorem zero_slope_moment4 (y u : K) (e : y^2-7*y+1=0) (row : (35/2:K)*y*u+(80*y-10)=0) :
    (35/2:K)*y*twoEndedHankelMoment (twoEndedForwardCubic ((5/6:K)*(y+1)) u) ((5/6:K)*(y+1)) y 4=((-76185427/19008:K)*y+(505241/864:K)) := by
  rw [two_ended_cubic_hankel_moment]
  norm_num [twoEndedUnitMonomial]
  linear_combination ((25/864:K)*y^4+(-25/288:K)*y^3+(299/4032:K)*y^2+(-59/3024:K)*y+(103/60480:K))*row+((-625/3888:K)*y^4+(-9875/3888:K)*y^3+(-1275625/108864:K)*y^2+(-775795/9072:K)*y+(-442073/756:K))*e

private theorem scale_hankel (m : ℕ→K) (a : K) (j : ℕ) :
    twoEndedHankelMinor (fun k=>a*m k) j=a^3*twoEndedHankelMinor m j := by
  simp only [twoEndedHankelMinor]
  ring

theorem two_ended_zero_slope_hankel_false {x y u : K} (y1 : y≠1)
    (zero : (paidBackwardPolynomial (twoEndedForwardCubic x u)).eval y=0)
    (one : (paidBackwardPolynomial (X*(twoEndedForwardCubic x u))).eval y=0)
    (slope : twoEndedBackSlope x y=0)
    (h : twoEndedHankelMinor (twoEndedHankelMoment (twoEndedForwardCubic x u) x y) 2=0) : False := by
  obtain ⟨L,_,B⟩ := two_ended_cubic_backward_project y1 zero one
  obtain ⟨fit,e,row⟩ := two_ended_cubic_backward_zero_slope slope L B
  rw [fit] at h
  have z : twoEndedHankelMinor (fun k=>((35/2:K)*y)*twoEndedHankelMoment (twoEndedForwardCubic ((5/6:K)*(y+1)) u) ((5/6:K)*(y+1)) y k) 2=0 := by
    rw [scale_hankel,h,mul_zero]
  simp only [twoEndedHankelMinor,Nat.reduceAdd,zero_slope_moment0 y u e row,zero_slope_moment1 y u e row,zero_slope_moment2 y u e row,zero_slope_moment3 y u e row,zero_slope_moment4 y u e row] at z
  have rowZero : ((-12258141361237087133/262766592:K)*y+(1788438722037906377/262766592:K))=0 := by linear_combination z-((-1634418746513051875/1576599552:K)*y+(-5362778231585127515/788299776:K))*e
  have root : y=(1788438722037906377/12258141361237087133:K) := by linear_combination (-262766592/12258141361237087133:K)*rowZero
  rw [root] at e
  norm_num at e

#print axioms two_ended_zero_slope_hankel_false

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
