module

public import Init

@[expose] public section
namespace RKResearch.DIRK14.M4.CleanQuartic
open Lean.Grind
variable {R : Type} [CommRing R]

theorem eliminate_clock (t u v w : R)
    (h₁ : v - t*u = 0) (h₂ : w - t*v = 0) :
    u*w-v*v=0 := by
  calc
    u*w-v*v=u*(w-t*v)-v*(v-t*u) := by clear h₁ h₂; grind only
    _ = 0 := by rw [h₁,h₂]; grind only

theorem prefix_diagonal (d q : R) (h : -(d^2)*q=0) :
    d*d*q=0 := by
  calc
    d*d*q=-(-(d^2)*q) := by clear h; grind only
    _=0 := by rw [h]; grind only

end RKResearch.DIRK14.M4.CleanQuartic
#print axioms RKResearch.DIRK14.M4.CleanQuartic.eliminate_clock
#print axioms RKResearch.DIRK14.M4.CleanQuartic.prefix_diagonal

end
