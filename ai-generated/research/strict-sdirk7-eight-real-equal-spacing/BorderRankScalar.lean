module

public import Init.Grind

@[expose] public section

namespace SDIRK7BorderRank
open Lean.Grind

/-- Projection of the two affine columns onto any covector killing the
third column. The use of rank one and nonzero pivots is separate. -/
theorem projectionMinor {K : Type} [CommRing K] (s a b c d : K)
    (h3 : a-s*b=0) (h4 : c-s*d=0) : a*d-c*b=0 := by
  have h : a*d-c*b=(a-s*b)*d-(c-s*d)*b := by grind
  rw [h,h3,h4]
  grind

/-- Equal-spacing parity, mixed determinant of the first two even pairs. -/
theorem parityEvenMinor {K : Type} [CommRing K] (s a b c d : K) :
    (-(1+s)*a)*((1-s)*d)-(-(1+s)*b)*((1-s)*c) =
      (s-1)*(s+1)*(a*d-b*c) := by grind

#print axioms projectionMinor
#print axioms parityEvenMinor
end SDIRK7BorderRank

