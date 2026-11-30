module

/-! Scalar core of the adjugate square test. -/@[expose] public section
namespace RKResearch.ERK11NonhalfFiveCleanSquare
open Lean.Grind

theorem residueAdjugate {R : Type} [CommRing R] (a b c x y m n : R)
    (hm : a*x+b*y+m=0) (hn : b*x+c*y+n=0) :
    (a*c-b^2)*(a*x^2+2*b*x*y+c*y^2)=c*m^2-2*b*m*n+a*n^2 := by
  have h₀ : m=-(a*x+b*y) := by grind
  have h₁ : n=-(b*x+c*y) := by grind
  rw [h₀,h₁]
  grind

theorem squareGate {R : Type} [CommRing R] (a b c x y m n v : R)
    (hm : a*x+b*y+m=0) (hn : b*x+c*y+n=0)
    (h : v+(a*x^2+2*b*x*y+c*y^2)=0) :
    (a*c-b^2)*v+c*m^2-2*b*m*n+a*n^2=0 := by
  have e := residueAdjugate a b c x y m n hm hn
  calc
    _ = (a*c-b^2)*v+(c*m^2-2*b*m*n+a*n^2) := by grind
    _ = (a*c-b^2)*(v+(a*x^2+2*b*x*y+c*y^2)) := by rw [←e]; grind
    _ = 0 := by rw [h]; grind

theorem endpointKernel : (1+3+5+7+9+11:Nat)=36 := by decide

end RKResearch.ERK11NonhalfFiveCleanSquare
#print axioms RKResearch.ERK11NonhalfFiveCleanSquare.residueAdjugate
#print axioms RKResearch.ERK11NonhalfFiveCleanSquare.squareGate
#print axioms RKResearch.ERK11NonhalfFiveCleanSquare.endpointKernel
