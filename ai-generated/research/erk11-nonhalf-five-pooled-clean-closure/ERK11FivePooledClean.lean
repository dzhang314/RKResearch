module

/-! Cleared gates for the first-clean terminal-clock collision
and the rank-one moment hull. -/@[expose] public section
namespace RKResearch.ERK11FivePooledClean
open Lean.Grind

def earliest {R : Type} [CommRing R] (t y r : R) : R :=
  (t-2)*(6*r^2-16*r+12)+6*y*(3-2*r)-6*t*y^2

theorem atOne {R : Type} [CommRing R] (t y : R)
    (h : earliest t y 1=0) : 2*((1-3*y^2)*t-(2-3*y))=0 := by
  unfold earliest at h
  grind

theorem atTheta {R : Type} [CommRing R] (t y : R)
    (h : earliest t y (1-y)=0) : 2*((2*y+1)*t-(y+2))=0 := by
  unfold earliest at h
  grind

theorem rankOneMinors {R : Type} [CommRing R] (a b c d e u : R)
    (h0 : b=u*a) (h1 : c=u*b) (h2 : d=u*c) (h3 : e=u*d) :
    a*c-b^2=0 ∧ a*d-b*c=0 ∧ b*d-c^2=0 ∧ a*e-c^2=0 := by
  rw [h3,h2,h1,h0]
  grind

theorem quarticHalf : (70-456+1008-880+240 : Int) = -18 := by decide

end RKResearch.ERK11FivePooledClean
#print axioms RKResearch.ERK11FivePooledClean.atOne
#print axioms RKResearch.ERK11FivePooledClean.atTheta
#print axioms RKResearch.ERK11FivePooledClean.rankOneMinors
#print axioms RKResearch.ERK11FivePooledClean.quarticHalf
