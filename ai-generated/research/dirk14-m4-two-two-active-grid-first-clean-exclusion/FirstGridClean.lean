module

public import Init

@[expose] public section

namespace RKResearch.DIRK14.M4FirstGridClean

open Lean.Grind

variable {R : Type} [CommRing R]

theorem mixedHeadWitness (u w wc wh a b : R)
    (clean : u=0) (head : w=b) (mix : wc=a*u+wh*w) :
    wc=wh*b := by grind only

theorem sameAbscissaTap (a b p tap av cav twice : R)
    (hA : av=tap*p) (hC : cav=a*tap*p)
    (hAA : twice=0) (comm : b*av-cav-twice=0) :
    (b-a)*tap*p=0 := by grind only

theorem paidInputGrades : (4:Nat)+2=6 ∧ 6+1=7 ∧ 7+2=9 := by decide

end RKResearch.DIRK14.M4FirstGridClean

#print axioms RKResearch.DIRK14.M4FirstGridClean.mixedHeadWitness
#print axioms RKResearch.DIRK14.M4FirstGridClean.sameAbscissaTap
