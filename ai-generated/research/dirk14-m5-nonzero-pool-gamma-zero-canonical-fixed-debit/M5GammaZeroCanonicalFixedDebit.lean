module

public import Init

@[expose] public section

namespace RKResearch.DIRK14.M5GammaZeroCanonicalFixedDebit

open Lean.Grind

theorem shiftCancelsDebit {K : Type} [CommRing K]
    (a b d f g t : K) (shift : g=t*f) :
    (b-g*d)-t*(a-f*d)=b-t*a := by rw [shift]; grind only

theorem anchoredZero {K : Type} [CommRing K] (P U : K) (h : P=0) :
    P*U=0 := by rw [h]; grind only

theorem halfClockPrimitive {K : Type} [CommRing K]
    (a t i6 i12 : K)
    (h : i6=(2:K)*i12) :
    -(a*a*a*a*i12) + t*(a*a*a*i6)
      = a*a*a*((2:K)*t-a)*i12 := by rw [h]; grind only

end RKResearch.DIRK14.M5GammaZeroCanonicalFixedDebit

#print axioms RKResearch.DIRK14.M5GammaZeroCanonicalFixedDebit.shiftCancelsDebit
#print axioms RKResearch.DIRK14.M5GammaZeroCanonicalFixedDebit.anchoredZero
#print axioms RKResearch.DIRK14.M5GammaZeroCanonicalFixedDebit.halfClockPrimitive
