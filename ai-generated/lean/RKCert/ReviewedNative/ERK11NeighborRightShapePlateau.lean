module

/-! Cleared scalar identities behind the left-hull-free ordinary plateau mark. -/@[expose] public section
namespace RKResearch.ERK11NeighborRightShapePlateau
open Lean.Grind

theorem thirdPoolNumerator {R : Type} [CommRing R]
    (p q f g k v : R) :
    q^2-k*v =
      p*(q*(f+g)-p*f*g) + ((q-p*f)*(q-p*g)-k*v) := by
  grind

theorem removeLeftProduct {R : Type} [CommRing R]
    (t lam H B1 BR v lf : R) :
    (t*B1)*(lam*(v-lf)+BR*H) =
      B1*((t*lam)*(v-lf)+BR*(t*H)) := by
  grind

end RKResearch.ERK11NeighborRightShapePlateau
#print axioms RKResearch.ERK11NeighborRightShapePlateau.thirdPoolNumerator
#print axioms RKResearch.ERK11NeighborRightShapePlateau.removeLeftProduct
