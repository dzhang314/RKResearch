module

public import Init

@[expose] public section

namespace RKResearch.DIRK14.M5HighHeadDegenerateLateSixth

open Lean.Grind

theorem rootFixesPencil {K : Type} [Field K]
    (p t lam : K) (tn : t≠0) (root : p+lam*t=0) :
    lam= -p*t⁻¹ := by
  have unit : t*t⁻¹=1 := Field.mul_inv_cancel tn
  calc
    lam = (lam*t)*t⁻¹ := by grind only
    _ = -p*t⁻¹ := by grind only

theorem quadraticRelativeNorm {K : Type} [CommRing K]
    (a b y d0 d1 : K) (relation : y^2+d1*y+d0=0) :
    (a+b*y)*(a-b*d1-b*y)=a*(a-b*d1)+b^2*d0 := by
  have r : y^2 = -d1*y-d0 := by grind only
  calc
    (a+b*y)*(a-b*d1-b*y) =
        a*(a-b*d1)-b^2*(y^2+d1*y) := by grind only
    _ = a*(a-b*d1)+b^2*d0 := by rw [r]; grind only

theorem quadraticRecoverCoefficient {K : Type} [CommRing K]
    (d0 d1 d2 z : K) :
    (d0+d1*z+d2*z^2)+(d0-d1*z+d2*z^2)-2*d0=2*d2*z^2 := by
  grind only

end RKResearch.DIRK14.M5HighHeadDegenerateLateSixth

#print axioms RKResearch.DIRK14.M5HighHeadDegenerateLateSixth.rootFixesPencil
#print axioms RKResearch.DIRK14.M5HighHeadDegenerateLateSixth.quadraticRelativeNorm
