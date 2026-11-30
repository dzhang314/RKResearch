module

public import Init.Grind

@[expose] public section

namespace SDIRK7CleanThird
open Lean.Grind

/-- Necessary for two affine payment equations at the same parameter,
even when one or both linear coefficients vanish. -/
theorem affineCompatibility {K : Type} [CommRing K]
    (a b c d x : K) (hx : a*x+b=0) (hy : c*x+d=0) :
    b*c-a*d=0 := by
  have p : b*c-a*d=(a*x+b)*c-a*(c*x+d) := by grind
  rw [p,hx,hy]
  grind

#print axioms affineCompatibility
end SDIRK7CleanThird

