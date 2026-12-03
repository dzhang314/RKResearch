module

public import Mathlib.Algebra.Field.Basic
public import Mathlib.Algebra.CharZero.Defs
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

@[expose] public section

/-! The four true local linear equations make the lost-head ratio
one or two. This unlocalized scalar lemma is common to the two
orientations; only the genuine nonzero consecutive product is used. -/
namespace RKResearch.Certified.Graded.DelayedRatio
variable {K : Type*} [Field K] [CharZero K]

def beta (u : K) := 1+2*u-u^2
def slope (u : K) := 3*u-2
def feed (u : K) := 4*u-beta u*(2-u)

theorem four_equations {u a y z e : K} (hu : u≠0) (he : e≠0)
    (two : feed u*e=2*slope u*u^2*a) (three : feed u*y=6*slope u*u^2*z)
    (cubic : u*y=4*u^2*a-e)
    (defect : 24*u^2*(2*u-1)*z=(3*u*(4+beta u)-4*beta u)*y-3*beta u*e) :
    u=1 ∨ u=2 := by
  have combined : 2*u^3*(u-2)*(u-1)^2*e=0 := by
    simp only [feed,beta,slope] at two three defect
    linear_combination -2*(u^3-9*u+6)*two -4*(2*u-1)*(3*u-2)*three +
      (3*u-2)*(u^3-9*u+6)*cubic -(3*u-2)^2*defect
  by_cases q : u=2
  · exact Or.inr q
  · have d : 2*u^3*(u-2)≠0:=mul_ne_zero
      (mul_ne_zero (by norm_num) (pow_ne_zero 3 hu)) (sub_ne_zero.mpr q)
    have small:=((mul_eq_zero.mp ((mul_eq_zero.mp combined).resolve_right he)).resolve_left d)
    exact Or.inl (sub_eq_zero.mp (eq_zero_of_pow_eq_zero small))

end RKResearch.Certified.Graded.DelayedRatio
