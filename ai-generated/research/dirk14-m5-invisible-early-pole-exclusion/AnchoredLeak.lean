module

public import Init

@[expose] public section

namespace RKResearch.DIRK14.M5.AnchoredLeak

open Lean.Grind
variable {K : Type} [CommRing K]

/-- Multiplying by the fixed, nonzero anchor removes the lone scalar leak.
This identity is prior to any polynomial remainder or division. -/
theorem remove (hA h fA gA f g pole leak : K)
    (atAnchor : gA - pole * fA + leak * hA = 0) :
    (hA*g-gA*h)-pole*(hA*f-fA*h) =
        hA * (g-pole*f+leak*h) := by
  calc
    _ = hA*(g-pole*f+leak*h) - h*(gA-pole*fA+leak*hA) := by grind only
    _ = _ := by rw [atAnchor]; grind only

end RKResearch.DIRK14.M5.AnchoredLeak

#print axioms RKResearch.DIRK14.M5.AnchoredLeak.remove
