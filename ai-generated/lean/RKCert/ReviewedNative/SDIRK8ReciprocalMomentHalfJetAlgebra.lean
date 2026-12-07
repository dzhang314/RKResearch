module

public import Mathlib.Algebra.Group.Units.Basic
public import Mathlib.Algebra.Field.Defs
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-! The two scalar rational half-chart coefficients to first order.
All divisions are replaced by their exact unit-denominator equations;
the calculation is valid in a nonreduced principal-power quotient. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment

variable {R : Type*} [CommRing R]

theorem half_coeffs_first_jet (x v c d : R)
    (nil : x^2=0) (vrel : 4*v=2+x) (unit2 : IsUnit (2:R))
    (unitc : IsUnit (v*(v-1))) (unitd : IsUnit (v^2))
    (ceq : c*(v*(v-1))=2-v) (deq : d*v^2=2*(v-1)*(v-2)) :
    c= -6+x ∧ d=6-10*x := by
  have u16 : IsUnit (16:R):=by simpa only [show (2:R)^4=16 by norm_num] using unit2.pow 4
  have ec : (16:R)*(((-6+x)*v*(v-1))-(2-v))=
      (-6+x)*((4*v)^2-4*(4*v))-32+4*(4*v):=by ring
  rw [vrel] at ec
  have zc : (-6+x)*((2+x)^2-4*(2+x))-32+4*(2+x)=0:=by
    linear_combination (x-6)*nil
  rw [zc] at ec
  have cc : (-6+x)*(v*(v-1))=2-v:=by
    have e : (-6+x)*v*(v-1)-(2-v)=0:=
      u16.mul_right_inj.mp (by simpa only [mul_zero] using ec)
    simpa only [mul_assoc] using sub_eq_zero.mp e
  have ed : (16:R)*((6-10*x)*v^2-2*(v-1)*(v-2))=
      (6-10*x)*(4*v)^2-2*(4*v-4)*(4*v-8):=by ring
  rw [vrel] at ed
  have zd : (6-10*x)*(2+x)^2-2*(2+x-4)*(2+x-8)=0:=by
    linear_combination (-36-10*x)*nil
  rw [zd] at ed
  have dd : (6-10*x)*v^2=2*(v-1)*(v-2):=by
    apply sub_eq_zero.mp
    exact u16.mul_right_inj.mp (by simpa only [mul_zero] using ed)
  exact ⟨unitc.mul_left_inj.mp (ceq.trans cc.symm),unitd.mul_left_inj.mp (deq.trans dd.symm)⟩

/-- The first corrected W* uses h=1/2 without any actual division. -/
theorem half_candidate_alternate_jet (x h : R) (nil : x^2=0) (half : 2*h=1) :
    (-6+x)*(h-3*h^2*x)=-3+5*x := by
  linear_combination (-3+(9*h+5)*x)*half-3*h^2*nil

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment
