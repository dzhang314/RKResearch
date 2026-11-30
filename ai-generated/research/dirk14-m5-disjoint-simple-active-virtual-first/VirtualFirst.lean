module

public import Init

@[expose] public section

namespace RKResearch.DIRK14.M5.VirtualFirst

open Lean.Grind
variable {K : Type} [CommRing K]

theorem twoActualValues (m a w₁ w₂ r : K)
    (eq₁ : m+w₁*a=0) (eq₂ : m+w₂*a=0)
    (unit : r*(w₂-w₁)=1) : a=0 ∧ m=0 := by
  have z : (w₂-w₁)*a=0 := by grind only
  have zr := congrArg (fun x : K => r*x) z
  constructor <;> grind only

theorem twoActualLeakValues (h k a w₁ w₂ r u : K)
    (eq₁ : h*k+w₁*a=0) (eq₂ : h*k+w₂*a=0)
    (unit : r*(w₂-w₁)=1) (hu : u*h=1) : k=0 := by
  have hc := (twoActualValues (h*k) a w₁ w₂ r eq₁ eq₂ unit).2
  have z := congrArg (fun x : K => u*x) hc
  grind only

end RKResearch.DIRK14.M5.VirtualFirst

#print axioms RKResearch.DIRK14.M5.VirtualFirst.twoActualValues
#print axioms RKResearch.DIRK14.M5.VirtualFirst.twoActualLeakValues
