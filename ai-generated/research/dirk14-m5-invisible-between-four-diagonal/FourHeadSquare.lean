module

public import Init

@[expose] public section

namespace RKResearch.DIRK14.M5.FourHeadSquare

open Lean.Grind
variable {K : Type} [CommRing K]

/-- The sixth mixed contact supplies a square without dividing by a
possibly zero head read or by the moving contact coefficient. -/
theorem finish (u rho p d : K) (h : u*d=0) (hd : d=u*rho*p) :
    u^2*rho*p=0 := by
  calc
    _ = u*(u*rho*p) := by grind only
    _ = _ := by rw [←hd,h]

/-- Subtract the fixed Jacobi part of the two actual evaluations. -/
theorem compareContact (rho i r l j gamma g : K)
    (hr : rho*j=r*l+gamma*g)
    (hi : rho*j=(rho*i)*l+gamma*g) : l*(rho*i-r)=0 := by
  calc
    _ = ((rho*i)*l+gamma*g)-(r*l+gamma*g) := by grind only
    _ = _ := by rw [←hr,←hi]; grind only

end RKResearch.DIRK14.M5.FourHeadSquare

#print axioms RKResearch.DIRK14.M5.FourHeadSquare.finish
#print axioms RKResearch.DIRK14.M5.FourHeadSquare.compareContact
