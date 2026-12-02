module

public import Init

@[expose] public section

namespace RKResearch.DIRK14.M5.HeadBetween

open Lean.Grind
variable {K : Type} [CommRing K]

/-- The true local inputs coincide after proving the guarded scalar
relations, without presuming that either physical weight is positive. -/
theorem matchFactor (w beta rho m ell j p : K)
    (hb : beta=w*rho) (hr : rho=m*ell) (hp : p*ell=j) :
    w*(m*j)=beta*p := by
  calc
    _ = (w*(m*ell))*p := by rw [←hp]; grind only
    _ = _ := by rw [←hr, ←hb]

/-- Clearing the quotient gives the normalized scalar primitive read.
The separate nonzero class weights and head values are geometric guards. -/
theorem readFactor (w beta rho m ell j u : K)
    (hb : beta=w*rho) (hr : rho=m*ell)
    (hz : w*m*u=beta*j) : w*m*(u-ell*j)=0 := by
  calc
    _ = w*m*u-beta*j := by rw [hb,hr]; grind only
    _ = _ := by rw [hz]; grind only

end RKResearch.DIRK14.M5.HeadBetween

#print axioms RKResearch.DIRK14.M5.HeadBetween.matchFactor
#print axioms RKResearch.DIRK14.M5.HeadBetween.readFactor
