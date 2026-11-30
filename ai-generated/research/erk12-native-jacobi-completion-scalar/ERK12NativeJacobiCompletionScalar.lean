module
public import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12

variable {K : Type*} [Field K]

/-- Exact cleared pointwise Jacobi derivative calculation.
Every denominator is an active numerical node or a scalar
known nonzero from the true full-support read hypotheses. -/
theorem jacobi_completion_node_read
    (x a z r r1 u u1 d d1 p p1 v q t : K)
    (x0 : x≠0) (x1 : 1-x≠0) (r0 : r≠0) (z0 : z≠0)
    (up : x^2*u=z*p) (rz : z*r=x^2*d)
    (jacobi : x*(1-x)*d1+(2-4*x)*d=0)
    (diff : r1*u+r*u1=p1*d+p*d1+d*v)
    (advance : z*q=x*(2*(x-a)*u+x*(u+(x-a)*u1-t*d))) :
    q=(x-a)*p1+p+(x-a)*(2/(1-x)-r1/r)*p+(x-a)*v-t*r := by
  have U : u=z*p/x^2 := (eq_div_iff (pow_ne_zero 2 x0)).mpr (by
    linear_combination up)
  have D : d=z*r/x^2 := (eq_div_iff (pow_ne_zero 2 x0)).mpr (by
    linear_combination -rz)
  have D1 : d1=(4*x-2)*d/(x*(1-x)) :=
    (eq_div_iff (mul_ne_zero x0 x1)).mpr (by linear_combination jacobi)
  have U1 : u1=(p1*d+p*d1+d*v-r1*u)/r :=
    (eq_div_iff r0).mpr (by linear_combination diff)
  have line : 2*x*u+x^2*u1=z*(p1+v+(2/(1-x)-r1/r)*p) := by
    rw [U1,D1,U,D]
    field_simp [x0,x1,r0]
    <;> ring
  apply mul_left_cancel₀ z0
  linear_combination advance + (x-a)*line + up + t*rz

#print axioms jacobi_completion_node_read
end RKResearch.Certified.Graded.ERK12
end
