module

public import Init

@[expose] public section

namespace RKResearch.DIRK14.M5.PolePair
open Lean.Grind
variable {K : Type} [CommRing K]

theorem opposed (q p w : K) : q*(p-w)+(-q)*(p+w)=-(2*q*w) := by
  grind only

theorem kernelPair (a b v u : K) : a*b*v+b*(-a)*u=a*b*(v-u) := by
  grind only

theorem residualEliminate (s r g p : K)
    (h1 : s*r+g*p=0) (h2 : s*r^2+g*p^2=0) :
    (g*p)*(r-p)=0 := by
  calc
    _ = r*(s*r+g*p)-(s*r^2+g*p^2) := by grind only
    _ = 0 := by rw [h1, h2]; grind only

theorem terminalProduct (l w s g : K) (h : l*(g+w*s)=0) :
    (l*w^2)*s=-(w*l*g) := by
  calc
    _ = w*(l*(g+w*s))-(w*l*g) := by grind only
    _ = _ := by rw [h]; grind only

end RKResearch.DIRK14.M5.PolePair

#print axioms RKResearch.DIRK14.M5.PolePair.opposed
#print axioms RKResearch.DIRK14.M5.PolePair.kernelPair
#print axioms RKResearch.DIRK14.M5.PolePair.residualEliminate
#print axioms RKResearch.DIRK14.M5.PolePair.terminalProduct
