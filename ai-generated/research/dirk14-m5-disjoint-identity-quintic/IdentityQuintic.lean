module

public import Init

@[expose] public section

namespace RKResearch.DIRK14.M5.IdentityQuintic

open Lean.Grind

variable {K : Type} [CommRing K]

theorem successiveMoments (p m10 m11 t5 t6 : K)
    (h5 : p*m10+t5=0) (h6 : p*m11+t6=0)
    (low5 : t5=0) (low6 : t6=0) :
    p*m10=0 ∧ p*m11=0 := by
  constructor <;> grind only

theorem pivotProduct (x tap val weighted : K)
    (h : weighted=tap*(x*val)) :
    weighted=tap*x*val := by grind only

end RKResearch.DIRK14.M5.IdentityQuintic

#print axioms RKResearch.DIRK14.M5.IdentityQuintic.successiveMoments
#print axioms RKResearch.DIRK14.M5.IdentityQuintic.pivotProduct
