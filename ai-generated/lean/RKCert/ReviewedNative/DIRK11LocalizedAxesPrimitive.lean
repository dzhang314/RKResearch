module

/-! Cleared scalar checks for the DIRK11 two-local-axis primitive argument. -/@[expose] public section
namespace RKResearch.DIRK11LocalizedAxesPrimitive
open Lean.Grind
variable {R : Type} [CommRing R]

def primitive12 (a b v y : R) : R := 3*a*y^4+4*(b-a*v)*y^3-6*b*v*y^2
def weightedPrimitive60 (a b v y : R) : R := 12*a*y^5+15*(b-a*v)*y^4-20*b*v*y^3

theorem endpoint (a b v : R) :
    primitive12 a b v v = -(v^3)*(a*v+2*b) := by
  unfold primitive12
  grind

theorem square (a b v y : R) (h : a*v+2*b=0) :
    primitive12 a b v y = 3*a*y^2*(y-v)^2 := by
  have hh : 2*b=-(a*v) := by grind
  unfold primitive12
  calc
    3*a*y^4+4*(b-a*v)*y^3-6*b*v*y^2 =
      3*a*y^4+(2*(2*b)-4*a*v)*y^3-3*(2*b)*v*y^2 := by grind
    _ = _ := by rw [hh]; grind

theorem weighted_endpoint (a b v : R) (h : a*v+2*b=0) :
    2*weightedPrimitive60 a b v v = -(a*v^5) := by
  have hh : 2*b=-(a*v) := by grind
  unfold weightedPrimitive60
  calc
    2*(12*a*v^5+15*(b-a*v)*v^4-20*b*v*v^3) =
      -(6*a*v^5)-5*(2*b)*v^4 := by grind
    _ = _ := by rw [hh]; grind

theorem departure (g₁ gi b₁ bi k j : R) (h : g₁=k*b₁) :
    g₁*(-bi*j)-gi*(-b₁*j)=b₁*j*(gi-k*bi) := by
  rw [h]
  grind

end RKResearch.DIRK11LocalizedAxesPrimitive
#print axioms RKResearch.DIRK11LocalizedAxesPrimitive.endpoint
#print axioms RKResearch.DIRK11LocalizedAxesPrimitive.square
#print axioms RKResearch.DIRK11LocalizedAxesPrimitive.weighted_endpoint
#print axioms RKResearch.DIRK11LocalizedAxesPrimitive.departure
