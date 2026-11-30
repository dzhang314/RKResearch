module

/-! Cleared scalar consequences of two actual adjacent clean rows. -/@[expose] public section
namespace RKResearch.ERK11QuadraticAdjacentClean
open Lean.Grind

theorem adjacentTwoCoordinateMinor {R : Type} [CommRing R]
    (r s i₁ i₂ fs : R) :
    (-i₂)*((r-s)*i₁)-0*fs=(s-r)*i₂*i₁ := by grind

theorem secondRootFactor {R : Type} [CommRing R] (q₂ q₁ q₀ r X : R)
    (h : 3*q₂*r^2+4*q₁*r+6*q₀=0) :
    3*q₂*X^2+4*q₁*X+6*q₀=(X-r)*(3*q₂*X+4*q₁+3*q₂*r) := by
  calc
    _ = (X-r)*(3*q₂*X+4*q₁+3*q₂*r)+(3*q₂*r^2+4*q₁*r+6*q₀) := by grind
    _ = _ := by rw [h]; grind

theorem ordinaryPivotClearing {R : Type} [CommRing R] (d s t a b u : R)
    (h : a=b*u) :
    d*a^2-s*a*b+t*b^2=b^2*(d*u^2-s*u+t) := by rw [h]; grind

end RKResearch.ERK11QuadraticAdjacentClean
#print axioms RKResearch.ERK11QuadraticAdjacentClean.adjacentTwoCoordinateMinor
#print axioms RKResearch.ERK11QuadraticAdjacentClean.secondRootFactor
#print axioms RKResearch.ERK11QuadraticAdjacentClean.ordinaryPivotClearing
