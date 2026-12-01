module
public import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.LinearCombination

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

variable {K : Type*} [Field K]

/-- Exact residual when an older original pool can genuinely
contribute before s. D0,D1,D2 are the early ordinary weighted
tap moments. E0,E1 are the early h and Yh reads, which are not
assumed to vanish even if the early weight b is zero. -/
theorem raw_eight_earlier_compensator_residual
    (a z u v κ βr βq βp γs γr γq γp hR hQ hP D0 D1 D2 E0 E1 : K)
    (bR : βr≠0) (H_R : hR≠0) (different : z≠v)
    (βH : βr*hR+βq*hQ+βp*hP=0)
    (βY : z*βr*hR+u*βq*hQ+v*βp*hP=0)
    (γH : (γr-κ*γs)*hR+γq*hQ+γp*hP+E0=0)
    (γY : z*(γr-κ*γs)*hR+u*γq*hQ+v*γp*hP+E1=0)
    (β2 : 2*(βr+βq+βp)=z^2) (β3 : 3*(βr*z+βq*u+βp*v)=z^3)
    (β4 : 4*(βr*z^2+βq*u^2+βp*v^2)=z^4)
    (γ2 : 2*(γs+γr+γq+γp+D0)=a^2) (γ3 : 3*(γs*z+γr*z+γq*u+γp*v+D1)=a^3)
    (γ4 : 4*(γs*z^2+γr*z^2+γq*u^2+γp*v^2+D2)=a^4) :
    hP*a^2*(a-z)^2=hP*(4*D2-6*z*D1+2*z^2*D0)+2*(2*v-z)*(z*E0-E1) := by
  let k := γq/βq
  have bQ : βq≠0 := by
    intro zeroQ
    have e : (z-v)*βr*hR=0 := by
      linear_combination βY-v*βH-(u-v)*hQ*zeroQ
    exact (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr different) bR) H_R) e
  have qMatch : k*βq=γq := div_mul_cancel₀ _ bQ
  have pRead : (v-z)*(γp-k*βp)*hP=z*E0-E1 := by
    linear_combination γY-z*γH-k*βY+z*k*βH+(u-z)*hQ*qMatch
  have moments : a^2*(a-z)^2=4*D2-6*z*D1+2*z^2*D0+
      2*(v-z)*(2*v-z)*(γp-k*βp) := by
    linear_combination -γ4+2*z*γ3-z^2*γ2+k*β4-2*z*k*β3+z^2*k*β2-2*(u-z)*(2*u-z)*qMatch
  linear_combination hP*moments+2*(2*v-z)*pRead

#print axioms raw_eight_earlier_compensator_residual

end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
