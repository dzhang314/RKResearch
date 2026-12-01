module
public import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.LinearCombination

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

variable {K : Type*} [Field K]

/-- Three actually weighted amplitudes with a nonzero total pool
and nonzero terminal amplitude, whose first and second pure sums
vanish. The uniform outcome has exactly one clean singleton and
an opposing equal pair including the designated terminal.
No positivity of the individual weights is used. -/
theorem three_unit_amplitude_fork (p q w x y z : K)
    (p0 : p≠0) (q0 : q≠0) (w0 : w≠0) (z0 : z≠0) (pool : p+q+w≠0)
    (one : p*x+q*y+w*z=0) (two : p*x^2+q*y^2+w*z^2=0) :
    (x=z ∧ y=0 ∧ p+w=0) ∨ (y=z ∧ x=0 ∧ q+w=0) ∨
      (x≠0 ∧ y≠0 ∧ x≠y ∧ x≠z ∧ y≠z) := by
  have allEqual (ex : x=z) (ey : y=z) : False := by
    apply pool
    have e : (p+q+w)*z=0 := by
      rw [ex,ey] at one
      simpa only [add_mul] using one
    exact (mul_eq_zero.mp e).resolve_right z0
  by_cases x0 : x=0
  · right; left
    have a : q*y+w*z=0 := by simpa [x0] using one
    have d : q*y^2+w*z^2=0 := by simpa [x0] using two
    have e : (w*z)*(z-y)=0 := by linear_combination d-y*a
    have yz : y=z := (sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left (mul_ne_zero w0 z0))).symm
    refine ⟨yz,x0,(mul_eq_zero.mp ?_).resolve_right z0⟩
    rw [add_mul,←yz]
    simpa only [yz] using a
  by_cases y0 : y=0
  · left
    have a : p*x+w*z=0 := by simpa [y0] using one
    have d : p*x^2+w*z^2=0 := by simpa [y0] using two
    have e : (w*z)*(z-x)=0 := by linear_combination d-x*a
    have xz : x=z := (sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left (mul_ne_zero w0 z0))).symm
    refine ⟨xz,y0,(mul_eq_zero.mp ?_).resolve_right z0⟩
    rw [add_mul]
    simpa only [xz] using a
  right; right
  refine ⟨x0,y0,?_,?_,?_⟩
  · intro xy
    have e : (w*z)*(z-x)=0 := by
      rw [←xy] at one two
      linear_combination two-x*one
    have eq := (sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left (mul_ne_zero w0 z0))).symm
    exact allEqual eq (xy.symm.trans eq)
  · intro xz
    have e : (q*y)*(y-z)=0 := by
      rw [xz] at one two
      linear_combination two-z*one
    exact allEqual xz (sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left (mul_ne_zero q0 y0)))
  · intro yz
    have e : (p*x)*(x-z)=0 := by
      rw [yz] at one two
      linear_combination two-z*one
    exact allEqual (sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left (mul_ne_zero p0 x0))) yz

#print axioms three_unit_amplitude_fork

end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
