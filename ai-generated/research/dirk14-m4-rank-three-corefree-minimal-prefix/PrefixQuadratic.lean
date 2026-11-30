module

public import Init

@[expose] public section
namespace RKResearch.DIRK14.M4.PrefixQuadratic
open Lean.Grind
variable {R : Type} [CommRing R]
theorem coefficient (a b c d u v : R)
    (h₁ : a*v+b*u+c=0) (h₂ : b*v+c*u+d=0) :
    (a*c-b*b)*u=b*c-a*d ∧ (a*c-b*b)*v=b*d-c*c := by
  constructor
  · calc
      (a*c-b*b)*u=b*c-a*d+a*(b*v+c*u+d)-b*(a*v+b*u+c) := by
        clear h₁ h₂
        grind only
      _=b*c-a*d := by rw [h₁,h₂]; grind only
  · calc
      (a*c-b*b)*v=b*d-c*c+c*(a*v+b*u+c)-b*(b*v+c*u+d) := by
        clear h₁ h₂
        grind only
      _=b*d-c*c := by rw [h₁,h₂]; grind only

theorem norm (u v r a b : R) (h : r^2 + u*r + v=0) :
    (a+b*r)*(a+b*(-u-r))=a^2-u*a*b+v*b^2 := by
  calc
    _ = a^2-u*a*b+v*b^2-b^2*(r^2+u*r+v) := by clear h; grind only
    _ = _ := by rw [h]; grind only
end RKResearch.DIRK14.M4.PrefixQuadratic
#print axioms RKResearch.DIRK14.M4.PrefixQuadratic.coefficient
#print axioms RKResearch.DIRK14.M4.PrefixQuadratic.norm

end
