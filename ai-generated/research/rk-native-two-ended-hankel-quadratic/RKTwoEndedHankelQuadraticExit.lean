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

private theorem quadratic_moment0 (y : K) (e : y^2-6*y+1=0) :
    twoEndedHankelMoment (twoEndedForwardQuadratic ((5/6:K)*(y+1))) ((5/6:K)*(y+1)) y 0=((14353/1080:K)*y+(-2461/1080:K)) := by
  rw [two_ended_quadratic_hankel_moment]
  norm_num [twoEndedUnitMonomial]
  linear_combination ((25/288:K)*y^2+(325/864:K)*y+(73/32:K))*e

private theorem quadratic_moment1 (y : K) (e : y^2-6*y+1=0) :
    twoEndedHankelMoment (twoEndedForwardQuadratic ((5/6:K)*(y+1))) ((5/6:K)*(y+1)) y 1=((8437/1080:K)*y+(-10127/7560:K)) := by
  rw [two_ended_quadratic_hankel_moment]
  norm_num [twoEndedUnitMonomial]
  linear_combination ((25/432:K)*y^2+(125/576:K)*y+(11593/8640:K))*e

private theorem quadratic_moment2 (y : K) (e : y^2-6*y+1=0) :
    twoEndedHankelMoment (twoEndedForwardQuadratic ((5/6:K)*(y+1))) ((5/6:K)*(y+1)) y 2=((2729/504:K)*y+(-13/14:K)) := by
  rw [two_ended_quadratic_hankel_moment]
  norm_num [twoEndedUnitMonomial]
  linear_combination ((25/576:K)*y^2+(85/576:K)*y+(67/72:K))*e

private theorem quadratic_moment3 (y : K) (e : y^2-6*y+1=0) :
    twoEndedHankelMoment (twoEndedForwardQuadratic ((5/6:K)*(y+1))) ((5/6:K)*(y+1)) y 3=((12413/3024:K)*y+(-2129/3024:K)) := by
  rw [two_ended_quadratic_hankel_moment]
  norm_num [twoEndedUnitMonomial]
  linear_combination ((5/144:K)*y^2+(95/864:K)*y+(1423/2016:K))*e

private theorem quadratic_moment4 (y : K) (e : y^2-6*y+1=0) :
    twoEndedHankelMoment (twoEndedForwardQuadratic ((5/6:K)*(y+1))) ((5/6:K)*(y+1)) y 4=((9949/3024:K)*y+(-1219/2160:K)) := by
  rw [two_ended_quadratic_hankel_moment]
  norm_num [twoEndedUnitMonomial]
  linear_combination ((25/864:K)*y^2+(25/288:K)*y+(6847/12096:K))*e

theorem two_ended_quadratic_hankel_false {x y : K} (y1 : y≠1)
    (zero : (paidBackwardPolynomial (twoEndedForwardQuadratic x)).eval y=0)
    (one : (paidBackwardPolynomial (X*(twoEndedForwardQuadratic x))).eval y=0)
    (h : twoEndedHankelMinor (twoEndedHankelMoment (twoEndedForwardQuadratic x) x y) 2=0) : False := by
  obtain ⟨fit,e⟩ := two_ended_quadratic_backward_restrict y1 zero one
  have z := h
  rw [fit] at z
  simp only [twoEndedHankelMinor,Nat.reduceAdd,quadratic_moment0 y e,quadratic_moment1 y e,quadratic_moment2 y e,quadratic_moment3 y e,quadratic_moment4 y e] at z
  have rowZero : ((764557341749/43208121600:K)*y+(-437257671401/144027072000:K))=0 := by linear_combination z-((191128842077/345664972800:K)*y+(194158303043/64012032000:K))*e
  have root : y=(1311773014203/7645573417490:K) := by linear_combination (43208121600/764557341749:K)*rowZero
  rw [root] at e
  norm_num at e

#print axioms two_ended_quadratic_hankel_false

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
