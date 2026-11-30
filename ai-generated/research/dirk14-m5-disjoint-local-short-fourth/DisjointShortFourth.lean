module

public import Init

@[expose] public section

namespace RKResearch.DIRK14.M5.DisjointShortFourth

open Lean.Grind

variable {K : Type} [CommRing K]

theorem basisRatio (x d l5 l6 l7 : K)
    (h6 : l6-(2*x-1)*l7=16*x*(1-x)*d)
    (h5 : 6*l5+7*l7=13*(2*x-1)*l6) :
    2*(3*(l5-l7)-13*(x-1)*(l6+l7))=208*x*(1-x)*d := by
  grind only

theorem twoPointAffine (a b sa sb c0 c1 : K)
    (za : sa*(c0+(a-1)*c1)=0)
    (zb : sb*(c0+(b-1)*c1)=0) :
    sa*sb*(b-a)*c1=0 := by
  have ha := congrArg (fun t : K => sb*t) za
  have hb := congrArg (fun t : K => sa*t) zb
  grind only

theorem firstPivotIdentity (x tap v ar acr aar : K)
    (h1 : ar=tap*v) (h2 : acr=tap*x*v) (h3 : aar=tap*ar) :
    x*ar-acr-aar= -(tap*tap*v) := by
  grind only

end RKResearch.DIRK14.M5.DisjointShortFourth

#print axioms RKResearch.DIRK14.M5.DisjointShortFourth.basisRatio
#print axioms RKResearch.DIRK14.M5.DisjointShortFourth.twoPointAffine
#print axioms RKResearch.DIRK14.M5.DisjointShortFourth.firstPivotIdentity
