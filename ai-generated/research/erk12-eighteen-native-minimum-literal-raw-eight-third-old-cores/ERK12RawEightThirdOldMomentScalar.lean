module
public import ERK12RawEightTwoFreshNoStepTwoScalar
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

variable {K : Type*} [Field K]

/-- Two truly quiet blocks with the later block repeated at s,r.
The second block is allowed to have its original first coordinate
immediately before s, so its normalized tap vector has four
entries. The s and r quiet h contrast is collapsed, not omitted,
before the three adjusted moment comparison. -/
theorem raw_eight_third_old_moments_force_repeat_clock
    (a z u v κ βr βq βp γs γr γq γp hR hQ hP : K)
    (a0 : a≠0) (bR : βr≠0) (H_R : hR≠0) (H_P : hP≠0) (different : z≠v)
    (βH : βr*hR+βq*hQ+βp*hP=0)
    (βY : z*βr*hR+u*βq*hQ+v*βp*hP=0)
    (γH : (γr-κ*γs)*hR+γq*hQ+γp*hP=0)
    (γY : z*(γr-κ*γs)*hR+u*γq*hQ+v*γp*hP=0)
    (β2 : 2*(βr+βq+βp)=z^2) (β3 : 3*(βr*z+βq*u+βp*v)=z^3)
    (β4 : 4*(βr*z^2+βq*u^2+βp*v^2)=z^4)
    (γ2 : 2*(γs+γr+γq+γp)=a^2) (γ3 : 3*(γs*z+γr*z+γq*u+γp*v)=a^3)
    (γ4 : 4*(γs*z^2+γr*z^2+γq*u^2+γp*v^2)=a^4) :
    a=z := by
  let rr := γr-κ*γs
  let d := (1+κ)*γs
  let k := γq/βq
  have z0 : z-v≠0 := sub_ne_zero.mpr different
  have bQ : βq≠0 := by
    intro zero
    have e : (z-v)*βr*hR=0 := by
      linear_combination βY-v*βH-(u-v)*hQ*zero
    exact (mul_ne_zero (mul_ne_zero z0 bR) H_R) e
  have qMatch : k*βq=γq := div_mul_cancel₀ _ bQ
  change rr*hR+γq*hQ+γp*hP=0 at γH
  change z*rr*hR+u*γq*hQ+v*γp*hP=0 at γY
  have rMatch : k*βr=rr := by
    have e : (rr-k*βr)*((z-v)*hR)=0 := by
      linear_combination γY-v*γH-k*βY+v*k*βH+(u-v)*hQ*qMatch
    exact (sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_right (mul_ne_zero z0 H_R))).symm
  have pMatch : k*βp=γp := by
    have e : (γp-k*βp)*hP=0 := by
      linear_combination γH-k*βH+hR*rMatch+hQ*qMatch
    exact (sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_right H_P)).symm
  apply raw_eight_three_adjusted_moments_force_same_clock a z d k a0
  · calc
      _=2*(γs+γr+γq+γp) := by
        rw [←β2]
        calc
          _=2*(d+k*βr+k*βq+k*βp) := by ring
          _=_ := by rw [rMatch,qMatch,pMatch]; dsimp [d,rr]; ring
      _=a^2 := γ2
  · calc
      _=3*(γs*z+γr*z+γq*u+γp*v) := by
        rw [←β3]
        calc
          _=3*(z*d+(k*βr)*z+(k*βq)*u+(k*βp)*v) := by ring
          _=_ := by rw [rMatch,qMatch,pMatch]; dsimp [d,rr]; ring
      _=a^3 := γ3
  · calc
      _=4*(γs*z^2+γr*z^2+γq*u^2+γp*v^2) := by
        rw [←β4]
        calc
          _=4*(z^2*d+(k*βr)*z^2+(k*βq)*u^2+(k*βp)*v^2) := by ring
          _=_ := by rw [rMatch,qMatch,pMatch]; dsimp [d,rr]; ring
      _=a^4 := γ4

#print axioms raw_eight_third_old_moments_force_repeat_clock

end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
