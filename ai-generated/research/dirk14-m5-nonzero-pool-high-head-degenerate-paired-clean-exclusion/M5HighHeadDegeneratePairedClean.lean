module

public import Init

@[expose] public section

namespace RKResearch.DIRK14.M5HighHeadDegeneratePairedClean

open Lean.Grind

theorem subtractLocalError {K : Type} [CommRing K]
    (b p residual lC lA outC outA ratio : K)
    (source : outC=b*p+lC*residual)
    (ghost : outA=lA*residual) (normal : ratio*lA=lC) :
    outC-ratio*outA=b*p := by
  grind only

theorem subtractCommonScalarLine {K : Type} [CommRing K]
    (s t Hs Ht leak outS outT ratio : K)
    (hs : outS=s+leak*Hs) (ht : outT=t+leak*Ht)
    (normal : ratio*Ht=Hs) :
    outS-ratio*outT=s-ratio*t := by
  grind only

theorem pencilTwoDividedValues {K : Type} [CommRing K]
    (x y s t ax ay u v : K)
    (hx : x^2+s*x+t+ax*u=0)
    (hy : y^2+s*y+t+ay*u=0)
    (hu : ay-ax=v) :
    (s+y+x)*(y-x)=-v*u := by
  grind only

theorem thirdMomentCombination {K : Type} [CommRing K]
    (a b ra rb ratio : K) (z0 : a=0) (z1 : b=0) (z2 : ra-ratio*rb=0) :
    (ra+3*a)-ratio*(rb+5*b)=0 := by
  grind only

end RKResearch.DIRK14.M5HighHeadDegeneratePairedClean

#print axioms RKResearch.DIRK14.M5HighHeadDegeneratePairedClean.subtractLocalError
#print axioms RKResearch.DIRK14.M5HighHeadDegeneratePairedClean.subtractCommonScalarLine
#print axioms RKResearch.DIRK14.M5HighHeadDegeneratePairedClean.pencilTwoDividedValues
