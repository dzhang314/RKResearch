module

public import Init

@[expose] public section

namespace RKResearch.DIRK14.M5.OverlapMismatch

open Lean.Grind

/-- The exact local trace comparison on two distinct mask amplitudes. -/
theorem maskSlopeDifference {K : Type} [CommRing K]
    (a b d w1 w2 : K) (h1 : w1=a+b+d*w1) (h2 : w2=a+b+d*w2) :
    (1-d)*(w1-w2)=0 := by grind only

/-- Once the slope is one, the head on an unmasked row has the same constant. -/
theorem outsideConstant {K : Type} [CommRing K] (a w1 w2 : K)
    (h1 : a+w1=0) (h2 : a+w2=0) : w1=w2 := by grind only

/-- Summing on the mask and off-mask parts isolates the signed ordinary pool. -/
theorem outsideMassClearing {K : Type} [CommRing K]
    (bMask bOutside κ : K) (hMask : bMask=0) (hTot : bMask+κ*bOutside=0) :
    κ*bOutside=0 := by grind only

end RKResearch.DIRK14.M5.OverlapMismatch

#print axioms RKResearch.DIRK14.M5.OverlapMismatch.maskSlopeDifference
#print axioms RKResearch.DIRK14.M5.OverlapMismatch.outsideConstant
#print axioms RKResearch.DIRK14.M5.OverlapMismatch.outsideMassClearing
