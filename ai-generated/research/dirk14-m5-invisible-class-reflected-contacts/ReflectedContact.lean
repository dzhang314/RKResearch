module

public import Init

@[expose] public section

namespace RKResearch.DIRK14.M5.ReflectedContact

open Lean.Grind
variable {K : Type} [CommRing K]

theorem thirdCoefficient (a b s : K) :
    3*(a-s)*(a-2*s)-6*(s-a)*(s-b)=3*(a-s)*(a-2*b) := by
  grind only

/-- Eliminating the true physical donor factor s² from two guarded contacts.
Over the reals s ≠ 0 in the application. -/
theorem firstTwo (a b s va vb ha hb : K)
    (hcommon : va*ha=vb*hb)
    (hfirst : 36*(a-s)*ha = a^3*s^2)
    (hsecond : 36*(a-s)*(a-2*b)*hb = -(b^3*(2*a-b)*s^2)) :
    s^2*(a^3*(a-2*b)*va+b^3*(2*a-b)*vb)=0 := by
  calc
    _ = (a-2*b)*va*(a^3*s^2)+vb*(b^3*(2*a-b)*s^2) := by grind only
    _ = (a-2*b)*va*(36*(a-s)*ha)-vb*(36*(a-s)*(a-2*b)*hb) := by
          rw [hfirst, hsecond]; grind only
    _ = 36*(a-s)*(a-2*b)*(va*ha-vb*hb) := by grind only
    _ = _ := by rw [hcommon]; grind only

end RKResearch.DIRK14.M5.ReflectedContact

#print axioms RKResearch.DIRK14.M5.ReflectedContact.thirdCoefficient
#print axioms RKResearch.DIRK14.M5.ReflectedContact.firstTwo
