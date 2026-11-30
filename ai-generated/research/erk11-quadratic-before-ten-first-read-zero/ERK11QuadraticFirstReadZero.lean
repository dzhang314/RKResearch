module

/-! Cleared hyperbola, first two moment reads, and forward evaluation. -/@[expose] public section
namespace RKResearch.ERK11QuadraticFirstReadZero
open Lean.Grind

theorem conicDifference {R : Type} [CommRing R] (r y : R) :
    9*r^2+24*r*y-36*r+15*y^2-40*y+30 =
      (3*r+4*y-6)^2-(y-4)^2+10 := by grind

theorem twoMomentElimination {R : Type} [CommRing R] (r a b c : R)
    (h₁ : 3*a*r^2+4*b*r+6*c=0) (h₂ : 12*a*r^2+15*b*r+20*c=0) :
    b*r= -4*c ∧ 3*a*r^2=10*c := by grind

theorem closedForwardFactor {R : Type} [CommRing R] (q r s : R) :
    q*(r*s^2*(s-r)*(5*s-3*r)-2*s^3*(s-r)*(2*s-r)) =
      -q*s^2*(s-r)^2*(4*s-3*r) := by grind

end RKResearch.ERK11QuadraticFirstReadZero
#print axioms RKResearch.ERK11QuadraticFirstReadZero.conicDifference
#print axioms RKResearch.ERK11QuadraticFirstReadZero.twoMomentElimination
#print axioms RKResearch.ERK11QuadraticFirstReadZero.closedForwardFactor
