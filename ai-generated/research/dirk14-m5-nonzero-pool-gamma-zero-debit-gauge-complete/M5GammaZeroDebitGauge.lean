module

public import Init

@[expose] public section

namespace RKResearch.DIRK14.M5GammaZeroDebitGauge

open Lean.Grind

theorem normalizedSecondRow {K : Type} [CommRing K]
    (Pm D B J₁ J₂ : K) (h : -J₁-Pm*D= -B*J₂) :
    Pm*D=B*J₂-J₁ := by grind only

theorem missingNewtonAtSecondRow {K : Type} [CommRing K]
    (p₂ p₃ k P D correction : K)
    (interp : p₃=p₂+k*P)
    (known : P*D=correction) :
    -p₂*D = -p₃*D+k*correction := by
  calc
    _ = -(p₂+k*P)*D+k*(P*D) := by grind only
    _ = _ := by rw [←interp,known]

theorem commonQuadraticCancellation {K : Type} [CommRing K]
    (s₀ s₁ s₂ q₀ q₁ q₂ : K)
    (r₀ : s₀=0) (r₁ : s₁=0) (r₂ : s₂=0) :
    q₀*s₀+q₁*s₁+q₂*s₂=0 := by rw [r₀,r₁,r₂]; grind only

end RKResearch.DIRK14.M5GammaZeroDebitGauge

#print axioms RKResearch.DIRK14.M5GammaZeroDebitGauge.normalizedSecondRow
#print axioms RKResearch.DIRK14.M5GammaZeroDebitGauge.missingNewtonAtSecondRow
#print axioms RKResearch.DIRK14.M5GammaZeroDebitGauge.commonQuadraticCancellation
