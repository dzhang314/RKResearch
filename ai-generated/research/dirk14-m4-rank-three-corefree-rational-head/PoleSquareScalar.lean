module

public import Init

@[expose] public section
namespace RKResearch.DIRK14.M4.PoleSquare
open Lean.Grind
variable {R : Type} [CommRing R]

theorem squared_terminal (g s w l p : R)
    (t : g+w*s=0) (z : w*l^2=p) :
    l^2*g+s*p=0 := by
  calc
    l^2*g+s*p=l^2*(g+w*s) := by rw [←z]; grind only
    _ = 0 := by rw [t]; grind only

theorem contrast (l w : R) (p : R) (h : w*l^2=p) :
    p-l*(w*l)=0 := by rw [←h]; grind only

end RKResearch.DIRK14.M4.PoleSquare
#print axioms RKResearch.DIRK14.M4.PoleSquare.squared_terminal
#print axioms RKResearch.DIRK14.M4.PoleSquare.contrast

end
