module

public import Mathlib.Algebra.Ring.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

namespace RKResearch.Certified

variable {R : Type*} [CommRing R]

/-- Two cubic evaluations imply one homogeneous trace equation.
There is no division by J, and the two points need not be distinct. -/
theorem paired_cubic_trace {J S T x y q0 q1 q2 q3 : R}
    (sum : J*(x+y)=S) (prod : J*(x*y)=T)
    (x0 : q0+q1*x+q2*x^2+q3*x^3=0)
    (y0 : q0+q1*y+q2*y^2+q3*y^3=0) :
    2*q0*J^3+q1*S*J^2+q2*(S^2-2*T*J)*J+q3*(S^3-3*S*T*J)=0 := by
  calc
    _=J^3*((q0+q1*x+q2*x^2+q3*x^3)+(q0+q1*y+q2*y^2+q3*y^3)) := by
      rw [←sum,←prod]
      ring
    _=0 := by rw [x0,y0,add_zero,mul_zero]

/-- The homogeneous sum and product relations of two paid symmetric
bilinear rows. This retains the singular case without projecting
either physical clock by division. -/
theorem paired_clock_moments {g x y a b c d e f : R}
    (left : a+g*b*(x+y)+g^2*c*(x*y)=0)
    (right : d+g*e*(x+y)+g^2*f*(x*y)=0) :
    (g^2*(b*f-e*c))*(x+y)= -g*(a*f-d*c) ∧
    (g^2*(b*f-e*c))*(x*y)=a*e-d*b := by
  constructor
  · linear_combination (g*f)*left-(g*c)*right
  · linear_combination b*right-e*left

end RKResearch.Certified
