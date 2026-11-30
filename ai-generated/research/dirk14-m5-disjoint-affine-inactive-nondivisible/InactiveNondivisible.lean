module

public import Init

@[expose] public section

namespace RKResearch.DIRK14.M5.InactiveNondivisible

open Lean.Grind
variable {K : Type} [CommRing K]

theorem doubleJet (p dp r dr b db : K)
    (value : r=p*b) (deriv : dr=dp*b+p*db) :
    r-p*b=0 ∧ dr-(dp*b+p*db)=0 := by
  constructor <;> grind only

theorem jointInactiveResidue (x w u q g s eta gamma inv : K)
    (hK : u=x*q) (hS : s= -(gamma*x)) (hW : w*g*u= -(eta*s))
    (h : inv*x=1) :
    w*g*q=eta*gamma := by
  have t := congrArg (fun z : K => inv*z) hW
  grind only

end RKResearch.DIRK14.M5.InactiveNondivisible

#print axioms RKResearch.DIRK14.M5.InactiveNondivisible.doubleJet
#print axioms RKResearch.DIRK14.M5.InactiveNondivisible.jointInactiveResidue
