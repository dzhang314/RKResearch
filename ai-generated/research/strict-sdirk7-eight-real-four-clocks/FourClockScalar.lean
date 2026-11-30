module

public import Init.Grind

@[expose] public section

namespace SDIRK7FourClocks
open Lean.Grind

/-- A pair of roots of a fixed two-column pencil gives the actual
fraction-free determinant identity. -/
theorem legendrePencilPair {K : Type} [CommRing K]
    (a b c d s t : K) (ha : s*a+t*b=0) (hc : s*c+t*d=0) :
    s*(a*d-b*c)=0 ∧ t*(a*d-b*c)=0 := by
  constructor
  · have h : s*(a*d-b*c)=(s*a+t*b)*d-(s*c+t*d)*b := by grind
    rw [h,ha,hc]
    grind
  · have h : t*(a*d-b*c)=a*(s*c+t*d)-c*(s*a+t*b) := by grind
    rw [h,ha,hc]
    grind

/-- A cubic difference clears the spacing without division in the
coefficient ring. The physical spacing guard is separate. -/
theorem cubicProfileDifference {K : Type} [CommRing K]
    (a b c d v w : K) :
    (a*v^3+b*v^2+c*v+d)-(a*w^3+b*w^2+c*w+d)=
      (v-w)*(a*(v^2+v*w+w^2)+b*(v+w)+c) := by grind

#print axioms legendrePencilPair
#print axioms cubicProfileDifference

end SDIRK7FourClocks

