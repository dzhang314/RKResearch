module

public import Init

@[expose] public section

namespace RKResearch.DIRK14.M5.ReverseFourth

open Lean.Grind

variable {K : Type} [CommRing K]

theorem quadraticThirdDifference (a b c d u v w : K) :
    (b-c)*(b-d)*(c-d)*(u+v*a+w*a^2)
  - (a-c)*(a-d)*(c-d)*(u+v*b+w*b^2)
  + (a-b)*(a-d)*(b-d)*(u+v*c+w*c^2)
  - (a-b)*(a-c)*(b-c)*(u+v*d+w*d^2) = 0 := by
  grind only

theorem commonRootObstructsUnit (a b f g : K) (hf : f=0) (hg : g=0)
    (h : a*f+b*g=1) : (0 : K)=1 := by
  rw [hf, hg] at h
  grind only

end RKResearch.DIRK14.M5.ReverseFourth

#print axioms RKResearch.DIRK14.M5.ReverseFourth.quadraticThirdDifference
#print axioms RKResearch.DIRK14.M5.ReverseFourth.commonRootObstructsUnit
