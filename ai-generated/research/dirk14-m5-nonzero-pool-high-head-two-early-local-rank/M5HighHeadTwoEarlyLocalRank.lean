module

public import Init

@[expose] public section

namespace RKResearch.DIRK14.M5HighHeadTwoEarlyLocalRank

open Lean.Grind

theorem actualTwoRowRank {K : Type} [CommRing K]
    (v₁ v₂ z₁ z₂ j₁ j₂ r₁ r₂ k₁ k₂ iv : K)
    (unit : iv*(v₁-v₂)=1)
    (h₁₁ : j₁-v₁*r₁+k₁*z₁=0)
    (h₁₂ : j₂-v₁*r₂+k₂*z₁=0)
    (h₂₁ : j₁-v₂*r₁+k₁*z₂=0)
    (h₂₂ : j₂-v₂*r₂+k₂*z₂=0) :
    j₁*r₂-j₂*r₁=0 := by
  have r₁₁ : j₁-v₁*r₁ = -k₁*z₁ := by grind only
  have r₁₂ : j₂-v₁*r₂ = -k₂*z₁ := by grind only
  have r₂₁ : j₁-v₂*r₁ = -k₁*z₂ := by grind only
  have r₂₂ : j₂-v₂*r₂ = -k₂*z₂ := by grind only
  have mulZero : (v₁-v₂)*(j₁*r₂-j₂*r₁)=0 := by
    calc
      _ = (j₁-v₁*r₁)*(j₂-v₂*r₂)-(j₂-v₁*r₂)*(j₁-v₂*r₁) := by grind only
      _ = 0 := by rw [r₁₁,r₁₂,r₂₁,r₂₂]; grind only
  calc
    j₁*r₂-j₂*r₁ = (iv*(v₁-v₂))*(j₁*r₂-j₂*r₁) := by rw [unit]; grind only
    _ = iv*((v₁-v₂)*(j₁*r₂-j₂*r₁)) := by grind only
    _ = 0 := by rw [mulZero]; grind only

theorem maskedInputMatches {K : Type} [CommRing K]
    (pMask p h v mode : K) (maskValue : p=pMask*h) (maskedHead : v=0) :
    p-pMask*h=v*mode := by rw [maskValue,maskedHead]; grind only

end RKResearch.DIRK14.M5HighHeadTwoEarlyLocalRank

#print axioms RKResearch.DIRK14.M5HighHeadTwoEarlyLocalRank.actualTwoRowRank
#print axioms RKResearch.DIRK14.M5HighHeadTwoEarlyLocalRank.maskedInputMatches
