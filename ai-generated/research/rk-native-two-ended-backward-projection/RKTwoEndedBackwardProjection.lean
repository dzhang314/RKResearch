module

public import RKTwoEndedForwardCubicShape
public import RKPaidBackwardModelPairing

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-! # Fraction-free projection of the two paid backward marks -/
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen
open Polynomial
open scoped Classical

noncomputable section
variable {K : Type*} [Field K] [CharZero K]

def twoEndedBackQuad0 (x y : K) : K :=
  9*x^2-18*x*(y+1)+10*(y^2+y+1)
def twoEndedBackQuad1 (x y : K) : K :=
  3*x^2*(y+1)-8*x*(y^2+y+1)+5*(y^3+y^2+y+1)

def twoEndedBackCub0 (x y : K) : K :=
  -48*x^3+180*x^2*(y+1)-240*x*(y^2+y+1)+105*(y^3+y^2+y+1)
def twoEndedBackCub1 (x y : K) : K :=
  -8*x^3*(y+1)+40*x^2*(y^2+y+1)-60*x*(y^3+y^2+y+1)+28*(y^4+y^3+y^2+y+1)

/-- The cleared coefficient of the cubic parameter in the reduced
second backward equation. It can be zero, and no division is used. -/
def twoEndedBackSlope (x y : K) : K := 14*(5*(y+1)-6*x)

def twoEndedBackNumerator (x y : K) : K :=
  -60*x^2+120*x*(y+1)-21*(3*y^2+4*y+3)

def twoEndedBackQuartic (x y : K) : K :=
  5*y^4+(20-24*x)*y^3+(47*x^2-96*x+50)*y^2+
  (-40*x^3+116*x^2-96*x+20)*y+(12*x^4-40*x^3+47*x^2-24*x+5)

private theorem quad_back_zero (x y : K) :
    30*(paidBackwardPolynomial (twoEndedForwardQuadratic x)).eval y =
      (1-y)*twoEndedBackQuad0 x y := by
  simp only [twoEndedForwardQuadratic,paidBackwardPolynomial,formalUnitMoment,
    map_add,eval_add,eval_sub,eval_C,primitive_monomial,eval_monomial]
  norm_num [twoEndedBackQuad0] <;> ring

private theorem quad_back_one (x y : K) :
    20*(paidBackwardPolynomial (X^1*twoEndedForwardQuadratic x)).eval y =
      (1-y)*twoEndedBackQuad1 x y := by
  simp only [twoEndedForwardQuadratic,paidBackwardPolynomial,formalUnitMoment,
    mul_add,map_add,eval_add,eval_sub,eval_C,X_pow_mul_monomial,primitive_monomial,eval_monomial]
  norm_num [twoEndedBackQuad1] <;> ring

private theorem cubic_back_zero (x y u : K) :
    420*(paidBackwardPolynomial (twoEndedForwardCubic x u)).eval y =
      (1-y)*(14*twoEndedBackQuad0 x y*u+twoEndedBackCub0 x y) := by
  simp only [twoEndedForwardCubic,paidBackwardPolynomial,formalUnitMoment,
    map_add,eval_add,eval_sub,eval_C,primitive_monomial,eval_monomial]
  norm_num [twoEndedBackQuad0,twoEndedBackCub0] <;> ring

private theorem cubic_back_one (x y u : K) :
    140*(paidBackwardPolynomial (X^1*twoEndedForwardCubic x u)).eval y =
      (1-y)*(7*twoEndedBackQuad1 x y*u+twoEndedBackCub1 x y) := by
  simp only [twoEndedForwardCubic,paidBackwardPolynomial,formalUnitMoment,
    mul_add,map_add,eval_add,eval_sub,eval_C,X_pow_mul_monomial,primitive_monomial,eval_monomial]
  norm_num [twoEndedBackQuad1,twoEndedBackCub1] <;> ring

/-- In the quadratic shape, the two paid backward marks with target
different from one leave just one quadratic field relation. -/
theorem two_ended_quadratic_backward_restrict {x y : K} (y1 : y≠1)
    (zero : (paidBackwardPolynomial (twoEndedForwardQuadratic x)).eval y=0)
    (one : (paidBackwardPolynomial (X*twoEndedForwardQuadratic x)).eval y=0) :
    x=(5/6:K)*(y+1) ∧ y^2-6*y+1=0 := by
  have n : 1-y≠0 := sub_ne_zero.mpr (Ne.symm y1)
  have p0 : twoEndedBackQuad0 x y=0 := by
    have h := quad_back_zero x y
    rw [zero,mul_zero] at h
    exact (mul_eq_zero.mp h.symm).resolve_left n
  have p1 : twoEndedBackQuad1 x y=0 := by
    have h := quad_back_one x y
    rw [pow_one,one,mul_zero] at h
    exact (mul_eq_zero.mp h.symm).resolve_left n
  have row :
      3*twoEndedBackQuad1 x y-(y+1)*twoEndedBackQuad0 x y=(y-1)^2*(5*(y+1)-6*x) := by
    simp only [twoEndedBackQuad0,twoEndedBackQuad1]
    ring
  rw [p0,p1,mul_zero,mul_zero,sub_zero] at row
  have slope := (mul_eq_zero.mp row.symm).resolve_left (pow_ne_zero _ (sub_ne_zero.mpr y1))
  have fit : x=(5/6:K)*(y+1) := by linear_combination (-1/6:K)*slope
  rw [fit,twoEndedBackQuad0] at p0
  exact ⟨fit,by linear_combination (4/5:K)*p0⟩

/-- The canceled cubic rows give both the linear parameter relation
and the quartic projection whose leading coefficient in y is the
fixed nonzero scalar 5. This includes the zero-slope specialization. -/
theorem two_ended_cubic_backward_project {x y u : K} (y1 : y≠1)
    (zero : (paidBackwardPolynomial (twoEndedForwardCubic x u)).eval y=0)
    (one : (paidBackwardPolynomial (X*twoEndedForwardCubic x u)).eval y=0) :
    twoEndedBackSlope x y*u=twoEndedBackNumerator x y ∧
    twoEndedBackQuartic x y=0 ∧
    14*twoEndedBackQuad0 x y*u+twoEndedBackCub0 x y=0 := by
  have n : 1-y≠0 := sub_ne_zero.mpr (Ne.symm y1)
  have p0 : 14*twoEndedBackQuad0 x y*u+twoEndedBackCub0 x y=0 := by
    have h := cubic_back_zero x y u
    rw [zero,mul_zero] at h
    exact (mul_eq_zero.mp h.symm).resolve_left n
  have p1 : 7*twoEndedBackQuad1 x y*u+twoEndedBackCub1 x y=0 := by
    have h := cubic_back_one x y u
    rw [pow_one,one,mul_zero] at h
    exact (mul_eq_zero.mp h.symm).resolve_left n
  have row : 6*(7*twoEndedBackQuad1 x y*u+twoEndedBackCub1 x y)-
      (y+1)*(14*twoEndedBackQuad0 x y*u+twoEndedBackCub0 x y)=
      (y-1)^2*(twoEndedBackSlope x y*u-twoEndedBackNumerator x y) := by
    simp only [twoEndedBackQuad0,twoEndedBackQuad1,twoEndedBackCub0,twoEndedBackCub1,
      twoEndedBackSlope,twoEndedBackNumerator]
    ring
  rw [p0,p1,mul_zero,mul_zero,sub_zero] at row
  have L := sub_eq_zero.mp ((mul_eq_zero.mp row.symm).resolve_left
    (pow_ne_zero _ (sub_ne_zero.mpr y1)))
  have cross : 14*twoEndedBackQuad0 x y*twoEndedBackNumerator x y+
      twoEndedBackCub0 x y*twoEndedBackSlope x y=(-294:K)*twoEndedBackQuartic x y := by
    simp only [twoEndedBackQuad0,twoEndedBackCub0,twoEndedBackSlope,twoEndedBackNumerator,
      twoEndedBackQuartic]
    ring
  have d : 14*twoEndedBackQuad0 x y*twoEndedBackNumerator x y+
      twoEndedBackCub0 x y*twoEndedBackSlope x y=0 := by
    rw [←L]
    linear_combination twoEndedBackSlope x y*p0
  rw [cross] at d
  exact ⟨L,(mul_eq_zero.mp d).resolve_left (by norm_num),p0⟩

/-- No root is lost when the cubic projection has zero parameter
slope: the old first mark still has nonzero coefficient there. -/
theorem two_ended_cubic_backward_zero_slope {x y u : K}
    (slope : twoEndedBackSlope x y=0)
    (project : twoEndedBackSlope x y*u=twoEndedBackNumerator x y)
    (row : 14*twoEndedBackQuad0 x y*u+twoEndedBackCub0 x y=0) :
    x=(5/6:K)*(y+1) ∧ y^2-7*y+1=0 ∧
      (35/2:K)*y*u+(80*y-10)=0 := by
  have line : x=(5/6:K)*(y+1) := by
    unfold twoEndedBackSlope at slope
    linear_combination (-1/84:K)*slope
  have e : y^2-7*y+1=0 := by
    rw [slope,zero_mul,line,twoEndedBackNumerator] at project
    linear_combination (3/14:K)*project
  rw [line,twoEndedBackQuad0,twoEndedBackCub0] at row
  refine ⟨line,e,?_⟩
  linear_combination row-((35/2:K)*u+(20/9:K)*y+110/9)*e

#print axioms two_ended_quadratic_backward_restrict
#print axioms two_ended_cubic_backward_project
#print axioms two_ended_cubic_backward_zero_slope

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
