module

public import Init

/-! Algebraic gates at two nested divided-difference fronts. No pole model
or root separability is used. Strictness and moment calibration are separate. -/

@[expose] public section
namespace RKResearch.ERK10SingleGhostFourSiteFront
open Lean.Grind
set_option linter.unusedSectionVars false
variable {K : Type} [CommRing K]

theorem hDiff (a S t M N : K) (h : (a-S)*N=a*t*M) :
    a*(N-t*M)=S*N := by grind only

theorem lowerStep (a S w z M N Z O : K)
    (h₁ : a*O=S*M) (h₂ : (a+1)*Z=S*N)
    (h₃ : (a*w-1)*Z=a*w*z*O) :
    S*((a*w-1)*N-(a+1)*w*z*M)=0 := by grind only

theorem overlap (a S w z t M N : K)
    (h₁ : (a+1-S)*N=(a+1)*t*M)
    (h₂ : (a*w-1)*N=(a+1)*w*z*M) :
    ((a*w-1)*t-(a+1-S)*w*z)*N=0 := by
  calc
    _ = t*((a*w-1)*N)-w*z*((a+1-S)*N) := by grind only
    _ = _ := by rw [h₁,h₂]; grind only

theorem slope (a S w z t : K) :
    (((a+1)*w-1)*t-(a+2-S)*w*z)-((a*w-1)*t-(a+1-S)*w*z)
      = w*(t-z) := by grind only

/-- Scalar recurrence at the singular middle index when the last clock is zero. -/
theorem singularMiddle (w z n : K) (h₁ : (2*w-1)*n=0)
    (h₂ : 3*w*z*n=0) : 3*z*n=0 := by grind only

end RKResearch.ERK10SingleGhostFourSiteFront
#print axioms RKResearch.ERK10SingleGhostFourSiteFront.hDiff
#print axioms RKResearch.ERK10SingleGhostFourSiteFront.lowerStep
#print axioms RKResearch.ERK10SingleGhostFourSiteFront.overlap
#print axioms RKResearch.ERK10SingleGhostFourSiteFront.slope
#print axioms RKResearch.ERK10SingleGhostFourSiteFront.singularMiddle
