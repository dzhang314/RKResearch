module

/-! Cleared scalar identities for two weighted adjoint companions. -/@[expose] public section
namespace RKResearch.ERK11QuadraticUEightCompanions
open Lean.Grind

theorem commonColumnDeterminant {R : Type} [CommRing R] (a b x y : R) :
    a*x*(b*y)-a*y*(b*x)=0 := by grind

theorem sharedEdgeNoDivision {R : Type} [CommRing R] (a b c d w : R)
    (ha : c=w*a) (hb : d=w*b) : b*c-a*d=0 := by rw [ha,hb]; grind

theorem daggerPrimitiveRelation {R : Type} [CommRing R] (Y y t : R) :
    Y^3*(6*Y^2-15*y*Y+10*y^2) -
      y*Y^2*(3*(2*t-1)*Y^2-4*(3*t-1)*y*Y+6*t*y^2) =
        6*(Y-t*y)*Y^2*(Y-y)^2 := by grind

end RKResearch.ERK11QuadraticUEightCompanions
#print axioms RKResearch.ERK11QuadraticUEightCompanions.commonColumnDeterminant
#print axioms RKResearch.ERK11QuadraticUEightCompanions.sharedEdgeNoDivision
#print axioms RKResearch.ERK11QuadraticUEightCompanions.daggerPrimitiveRelation
