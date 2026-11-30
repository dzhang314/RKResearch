module

public import Init

@[expose] public section

namespace RKResearch.DIRK14.NonfullHiddenCubic

open Lean.Grind
variable {K : Type} [CommRing K]

def q (t : K) : K := 20*t^2 - 20*t + 3

def r (t : K) : K := 1200*t^4 - 3500*t^3 + 3528*t^2 - 1365*t + 140

theorem primitiveOneCoefficients (t : K) :
    3*t^2 - 26*t^3 + 63*t^4 - 60*t^5 + 20*t^6 =
      t^2*(t-1)^2*q t := by
  simp only [q]
  grind only

theorem primitiveTwoCoefficients (t : K) :
    140*t^3 - 1365*t^4 + 3528*t^5 - 3500*t^6 + 1200*t^7 =
      t^3*r t := by
  simp only [r]
  grind only

theorem mixedRemainder (t : K) :
    5*r t = (300*t^2-575*t+262)*q t + 140*t - 86 := by
  simp only [q,r]
  grind only

theorem exceptionalRoot (t : K) :
    245*q t + 426 = (70*t-43)*(70*t-27) := by
  simp only [q]
  grind only

theorem cleanSliceRank : (19:Nat)-12-1=6 := by decide

end RKResearch.DIRK14.NonfullHiddenCubic

#print axioms RKResearch.DIRK14.NonfullHiddenCubic.mixedRemainder
#print axioms RKResearch.DIRK14.NonfullHiddenCubic.exceptionalRoot
