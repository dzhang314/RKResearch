module

public import Init

@[expose] public section

namespace RKResearch.DIRK14.M5.OverlapNonidentity

open Lean.Grind
variable {K : Type} [CommRing K]

theorem calibratedMask (u r w wm : K) :
    u+w*r-(u+wm*r)=r*(w-wm) := by grind only

theorem pureAtThird (h r e wₑ wₘ wₗ evalH : K)
    (unit : e*wₑ=1) (outside : wₑ*r=0)
    (masked : h+wₘ*r=0) :
    evalH*h+wₗ*r=0 := by
  have t := congrArg (fun z : K => e*z) outside
  grind only

theorem differentiatedResidue (g q f t k eta : K)
    (h : g=t*f+k*q) :
    (-eta*t)*(q*f) + (eta*q)*g=eta*k*q*q := by
  rw [h]
  grind only

end RKResearch.DIRK14.M5.OverlapNonidentity

#print axioms RKResearch.DIRK14.M5.OverlapNonidentity.calibratedMask
#print axioms RKResearch.DIRK14.M5.OverlapNonidentity.pureAtThird
#print axioms RKResearch.DIRK14.M5.OverlapNonidentity.differentiatedResidue
