module

public import RKCert.ReviewedNative.SDIRK8ValuationClockSize36

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.RegularClock.SymmetricSource
open IntegerPolyRootReplay.Kronecker KroneckerSource

/- One bounded integer comparison, at the greatest integer first-ratio
sample. The diagonal and second ratio are not specialized in the conclusion. -/
set_option maxRecDepth 2048 in
theorem raw36 : value (base:ℤ) ((base:ℤ)^85) left36=value (base:ℤ) ((base:ℤ)^85) right36 := by decide

theorem gate36 : check 85 base left36 right36=true := by
  refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨decide_eq_true ?_,decide_eq_true ?_⟩,
    decide_eq_true raw36⟩
  · rw [degrees36.1,degrees36.2]
    decide
  · exact magnitude36.2.trans (by decide : 2^219*2^219<base)

theorem row36 {R : Type*} [CommRing R] [Nontrivial R] (g v : R) :
    integralCofactor g 36 v=10070523904*(integralGuard g 36 v)^3*tensorValue g (36+v) (36*v) coefficients := by
  simpa only [left36,right36,original_value,scaledC_value,Int.cast_ofNat] using (of_check g v gate36)

end RKResearch.Certified.Graded.DepthNine.RegularClock.SymmetricSource
