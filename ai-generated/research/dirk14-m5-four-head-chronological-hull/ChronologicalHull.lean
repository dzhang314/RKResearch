module

public import Init

@[expose] public section

namespace RKResearch.DIRK14.M5.ChronologicalHull

open Lean.Grind

theorem originTapElimination {K : Type} [CommRing K]
    (k b q w Jq Jw R S : K)
    (hR : R = -k*Jq+b*q) (hS : S = -k*Jw+b*w)
    (h0 : R*w=q*S) : k*(q*Jw-w*Jq)=0 := by grind only

theorem quarticPairLaw {K : Type} [CommRing K]
    (a b c t w w3 w2 : K)
    (h3 : w3 = -w*(a+b+c+t))
    (h2 : w2 = w*(a*b+(c+t)*(a+b)+c*t)) :
    let U := -w3-w*(c+t)
    let V := w2-(c+t)*U-w*c*t
    c*(U*U-6*w*V)+U*V = w*w*(c*(a*a+b*b-4*a*b)+a*b*(a+b)) := by
  grind only

end RKResearch.DIRK14.M5.ChronologicalHull

#print axioms RKResearch.DIRK14.M5.ChronologicalHull.originTapElimination
#print axioms RKResearch.DIRK14.M5.ChronologicalHull.quarticPairLaw
