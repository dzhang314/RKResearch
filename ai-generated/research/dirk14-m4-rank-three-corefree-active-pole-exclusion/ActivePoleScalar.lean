module

public import Init

@[expose] public section
namespace RKResearch.DIRK14.M4.ActivePole
open Lean.Grind
variable {R : Type} [CommRing R]

theorem pole_mass (be bl β we wl : R)
    (hm : be+bl=β) (hw : be*we+bl*wl=0) :
    bl*(wl-we)= -β*we := by
  calc
    _ = (be*we+bl*wl)-(be+bl)*we := by clear hm hw; grind only
    _ = _ := by rw [hm,hw]; grind only

theorem anchored_hull (l k p m b η r : R)
    (h : m*l*k+p*b=0) (hr : r=l*(k+η*p)) :
    m*r=p*(m*l*η-b) := by
  rw [hr]
  calc
    _ = m*l*k+p*b+p*(m*l*η-b) := by clear h; grind only
    _ = _ := by rw [h]; grind only

end RKResearch.DIRK14.M4.ActivePole
#print axioms RKResearch.DIRK14.M4.ActivePole.pole_mass
#print axioms RKResearch.DIRK14.M4.ActivePole.anchored_hull

end
