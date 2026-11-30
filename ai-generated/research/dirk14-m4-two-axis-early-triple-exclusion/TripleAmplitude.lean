module

public import Init

@[expose] public section
namespace RKResearch.DIRK14.M4.TripleAmplitude
open Lean.Grind
variable {R : Type} [CommRing R]
theorem constant (a b c : R) : (b-c)+(c-a)+(a-b)=0 := by grind only
theorem linear (a b c : R) : (b-c)*a+(c-a)*b+(a-b)*c=0 := by grind only
theorem square (a b c : R) :
    (b-c)*a^2+(c-a)*b^2+(a-b)*c^2 = (a-b)*(a-c)*(b-c) := by
  grind only
theorem affine_diff (a b x y : R)
    (h₁ : a+b*x=0) (h₂ : a+b*y=0) : b*(x-y)=0 := by
  calc
    _ = (a+b*x)-(a+b*y) := by grind only
    _ = 0 := by rw [h₁,h₂]; grind only
end RKResearch.DIRK14.M4.TripleAmplitude
#print axioms RKResearch.DIRK14.M4.TripleAmplitude.square
#print axioms RKResearch.DIRK14.M4.TripleAmplitude.affine_diff

end
