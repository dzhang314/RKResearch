module

public import Init

@[expose] public section
namespace RKResearch.DIRK14.M4.ZeroPoolFifth
open Lean.Grind
variable {R : Type} [CommRing R]

theorem quadratic_sylvester (a b c d e f : R) :
    c*(a*(e^2-f*d)-b*d*e+c*d^2)+f*(a^2*f-a*b*e+b^2*d-a*c*d) =
    (a*f-c*d)^2-(a*e-b*d)*(b*f-c*e) := by
  grind only

theorem quadratic_norm (a b y r s : R) (h : y^2+a*y+b=0) :
    (r+s*y)*(r+s*(-a-y))=r^2-a*r*s+b*s^2 := by
  calc
    _ = r^2-a*r*s+b*s^2-s^2*(y^2+a*y+b) := by clear h; grind only
    _ = _ := by rw [h]; grind only

theorem fourth_coefficients (d c n₀ n₁ U P y : R) :
    (d-c-(n₀+n₁*y))*(U-y)-(n₀+n₁*y)*P =
      ((d-c-n₀)*U-n₀*P) +
      (-(d-c-n₀)-n₁*U-n₁*P)*y + n₁*y^2 := by
  grind only

end RKResearch.DIRK14.M4.ZeroPoolFifth
#print axioms RKResearch.DIRK14.M4.ZeroPoolFifth.quadratic_sylvester
#print axioms RKResearch.DIRK14.M4.ZeroPoolFifth.quadratic_norm
#print axioms RKResearch.DIRK14.M4.ZeroPoolFifth.fourth_coefficients

end
