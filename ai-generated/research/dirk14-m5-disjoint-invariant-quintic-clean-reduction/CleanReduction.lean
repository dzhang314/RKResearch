module

public import Init

@[expose] public section

namespace RKResearch.DIRK14.M5.CleanReduction

open Lean.Grind
variable {K : Type} [CommRing K]

theorem sharedRootResidue (r a q g w s k eta gamma inv : K)
    (hK : k=r*(r-a)*q) (hS : s= -(gamma*r*(r-a)))
    (hW : w*g*k= -(eta*s))
    (guard : inv*(r*(r-a))=1) :
    w*g*q=eta*gamma := by
  have u := congrArg (fun z : K => inv*z) hW
  grind only

theorem constantQuadruple (r a q g w eta gamma : K)
    (g1 : w*g*q=eta*gamma) :
    w*g*(r*(r-a)*q)=eta*gamma*r*(r-a) := by
  have c := congrArg (fun x : K => r*(r-a)*x) g1
  grind only

end RKResearch.DIRK14.M5.CleanReduction

#print axioms RKResearch.DIRK14.M5.CleanReduction.sharedRootResidue
#print axioms RKResearch.DIRK14.M5.CleanReduction.constantQuadruple
