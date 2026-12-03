module

public import Mathlib.Algebra.Field.Defs
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.OmittedCubicNorm
variable {K : Type*} [Field K]

def cubic (x : K) := x^3-6*x^2+3*x+4
def norm (a b c : K) := a^3+6*a^2*b+30*a^2*c+3*a*b^2+30*a*b*c+57*a*c^2
  -4*b^3-24*b^2*c-12*b*c^2+16*c^3

/-- Two literal distinct roots determine the omitted root without
adjoining any scalar or dividing by a discriminant. -/
theorem third {x y : K} (diff : x≠y) (fx : cubic x=0) (fy : cubic y=0) :
    let z:=6-x-y
    cubic z=0 ∧ x*y=z^2-6*z+3 := by
  have e : (x-y)*(x^2+x*y+y^2-6*(x+y)+3)=0:=by
    dsimp [cubic] at fx fy
    linear_combination fx-fy
  have k: x^2+x*y+y^2-6*(x+y)+3=0:=(mul_eq_zero.mp e).resolve_left (sub_ne_zero.mpr diff)
  dsimp [cubic] at *
  constructor
  · linear_combination fx+(-2*x-y+6)*k
  · linear_combination -k

theorem pair_product (g x y : K) (m : x*y=(6-x-y)^2-6*(6-x-y)+3) (t : K) :
    let z:=6-x-y
    (t-g*(1+x))*(t-g*(1+y))=t^2-(8-z)*g*t+(z^2-7*z+10)*g^2 := by
  dsimp
  linear_combination g^2*m

/-- The determinant of multiplication in the full monic cubic algebra
licenses evaluating at any root even if the cubic splits. -/
theorem norm_zero {z a b c : K} (root : cubic z=0) (q : a+b*z+c*z^2=0) :
    norm a b c=0 := by
  let u:=a^2+6*a*b+30*a*c+3*b^2+22*b*c+33*c^2
  let v:=-a*b-6*b^2-36*b*c-22*c^2
  let w:=-a*c+b^2+6*b*c+3*c^2
  dsimp [cubic] at root
  have div : (a+b*z+c*z^2)*(u+v*z+w*z^2)-
      (c*z*w+b*w+c*v+6*c*w)*(z^3-6*z^2+3*z+4)=norm a b c:=by
    dsimp [u,v,w,norm];ring
  rw [q,root,zero_mul,mul_zero,sub_zero] at div
  exact div.symm

end RKResearch.Certified.OmittedCubicNorm
