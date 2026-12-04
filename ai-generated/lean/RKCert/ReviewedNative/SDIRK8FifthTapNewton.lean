module

public import RKCert.ReviewedNative.SDIRK8FifthTapMoments
import Mathlib.Tactic.LinearCombination

@[expose] public section

/-! A division-free Newton formula for the fifth-row action. The fourth
clock h need not differ from 0, t, or 2t: the stage head, rather than
another scalar interpolation condition, resolves the fourth coefficient. -/
namespace RKResearch.Certified.Graded.DelayedRatio.FifthTaps
variable {K : Type*} [CommRing K]

theorem newton_four_actions {m₀ m₁ m₂ m₃ t h y z U V head step : K}
    (seed : m₀+m₁+m₂+m₃=y*z)
    (clock : t*m₁+2*t*m₂+h*m₃=U)
    (square : t^2*m₁+4*t^2*m₂+h^2*m₃=V)
    (marked : head*m₃=step) (w₀ w₁ w₂ w₃ : K) :
    let a:=w₁-w₀
    let d:=w₂-2*w₁+w₀
    let rem:=2*t^2*(w₃-w₀)-2*t*a*h-d*h*(h-t)
    2*t^2*head*(m₀*w₀+m₁*w₁+m₂*w₂+m₃*w₃)=
      head*(2*t^2*w₀*y*z+2*t*a*U+d*(V-t*U))+step*rem:=by
  dsimp only
  linear_combination (2*t^2*head*w₀)*seed+
    head*(2*t*(w₁-w₀)-t*(w₂-2*w₁+w₀))*clock+head*(w₂-2*w₁+w₀)*square+
    (2*t^2*(w₃-w₀)-2*t*(w₁-w₀)*h-(w₂-2*w₁+w₀)*h*(h-t))*marked

theorem moment_cofactors {a b c d U V E J z : K}
    (first : a*U+b*V=E*z) (second : c*U+d*V=J*z) :
    (a*d-b*c)*U=(E*d-b*J)*z ∧ (a*d-b*c)*V=(a*J-c*E)*z:=by
  exact ⟨by linear_combination d*first-b*second,by linear_combination a*second-c*first⟩

end RKResearch.Certified.Graded.DelayedRatio.FifthTaps
