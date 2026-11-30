module

public import Init

@[expose] public section

namespace RKResearch.DIRK14.M5.LocalFourth

open Lean.Grind

theorem compareMaskAmplitudes {K : Type} [CommRing K]
    (G S w1 w2 u : K) (h1 : G+S*w1+u=0) (h2 : G+S*w2+u=0) :
    S*(w1-w2)=0 := by grind only

theorem cancelDirtyFactors {K : Type} [CommRing K]
    (x τ G S₀ P₀ : K) :
    (x-τ)*G+((x-τ)*S₀)*P₀ = (x-τ)*(G+S₀*P₀) := by grind only

theorem omittedCleanContact {K : Type} [CommRing K]
    (P t H v : K) (hh : H=1) (hv : v=0) (ht : P=t) :
    P-v-t*H=0 := by grind only

end RKResearch.DIRK14.M5.LocalFourth

#print axioms RKResearch.DIRK14.M5.LocalFourth.compareMaskAmplitudes
#print axioms RKResearch.DIRK14.M5.LocalFourth.cancelDirtyFactors
#print axioms RKResearch.DIRK14.M5.LocalFourth.omittedCleanContact
