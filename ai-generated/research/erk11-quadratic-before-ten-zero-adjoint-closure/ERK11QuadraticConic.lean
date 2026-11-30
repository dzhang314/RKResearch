module

/-! The cleared scalar conic chart and Lagrange square summand. -/@[expose] public section
namespace RKResearch.ERK11QuadraticConic
open Lean.Grind

theorem scaledConicSubstitution {R : Type} [CommRing R] (a k : R) :
    5*(6*(3+4*a)^2-64*(3+4*a)+192)
      +24*(3+4*k*a)*(2*(3+4*a)-12)+18*(3+4*k*a)^2 =
       16*a*(1-9*k+6*(k+1)*(3*k+5)*a) := by grind

theorem positiveQuadraticCore {R : Type} [CommRing R] (k : R) :
    9*(9*k*k+14*k+9)=(9*k+7)^2+32 := by grind

theorem clearedSquareSummand {R : Type} [CommRing R]
    (b d f l h : R) (hw : b*d=l) (hf : f*l=h) :
    b*f*f*l*d=h*h := by
  calc
    _ = (b*d)*f*f*l := by grind
    _ = (f*l)*(f*l) := by rw [hw]; grind
    _ = _ := by rw [hf]

end RKResearch.ERK11QuadraticConic
#print axioms RKResearch.ERK11QuadraticConic.scaledConicSubstitution
#print axioms RKResearch.ERK11QuadraticConic.positiveQuadraticCore
#print axioms RKResearch.ERK11QuadraticConic.clearedSquareSummand
