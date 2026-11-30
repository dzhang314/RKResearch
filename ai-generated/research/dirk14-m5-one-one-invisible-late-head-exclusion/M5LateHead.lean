module

public import Init

@[expose] public section

namespace RKResearch.DIRK14.M5LateHead

open Lean.Grind

variable {R : Type} [CommRing R]

theorem cubicFactor (a₀ a₁ a₂ a₃ y z : R)
    (vanish : a₀+a₁*z+a₂*z*z+a₃*z*z*z=0) :
    a₀+a₁*y+a₂*y*y+a₃*y*y*y =
      (y-z)*(a₁+a₂*(y+z)+a₃*(y*y+y*z+z*z)) := by
  grind only

theorem twoReadClears (y z W b p V h : R)
    (weight : b=W*(y-z)*V)
    (matchAtKnot : V*p=h) :
    b*p=(y-z)*W*h := by
  have hp:=congrArg (fun v : R => v*p) weight
  have hv:=congrArg (fun v : R => W*(y-z)*v) matchAtKnot
  grind only

theorem allowedHeadBasis (y z W : R) :
    (y-z)*W=y*W-z*W ∧
    y*(y-z)*W=y*y*W-z*(y*W) := by constructor <;> grind only

end RKResearch.DIRK14.M5LateHead

#print axioms RKResearch.DIRK14.M5LateHead.cubicFactor
#print axioms RKResearch.DIRK14.M5LateHead.twoReadClears
#print axioms RKResearch.DIRK14.M5LateHead.allowedHeadBasis
