module

public import Init

@[expose] public section

namespace RKResearch.DIRK14.M5.SimpleOriginPole

open Lean.Grind

variable {K : Type} [CommRing K]

theorem decodeTrace (pivot inv total wsum m0 mh : K)
    (unit : pivot*inv=1) (hh : mh=wsum*inv) (h0 : m0=total-mh) :
    m0+mh=total ∧ pivot*mh=wsum := by
  constructor <;> grind only

theorem originAndHeadSections (pivot inv : K) (unit : pivot*inv=1) :
    (1-0*inv = (1 : K) ∧ 0*inv=0) ∧
      (1-pivot*inv=0 ∧ pivot*inv=1) := by
  constructor <;> constructor <;> grind only

end RKResearch.DIRK14.M5.SimpleOriginPole

#print axioms RKResearch.DIRK14.M5.SimpleOriginPole.decodeTrace
#print axioms RKResearch.DIRK14.M5.SimpleOriginPole.originAndHeadSections
