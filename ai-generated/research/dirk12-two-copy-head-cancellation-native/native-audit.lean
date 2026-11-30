module

public import RKCert.ReviewedNative.DIRK12TwoCopyHeadCancellation

@[expose] public section

open RKResearch.Certified.DIRK12TwoCopyHeadCancellation

example {K : Type} [Field K] (a b n₀ n₁ n₂ m₀ m₁ : K)
    (hab : b - a ≠ 0) (ha : n₁ - a * n₀ ≠ 0) (hb : n₁ - b * n₀ ≠ 0)
    (h : n₂ - (a + b) * n₁ + (a*b)*n₀ = 0) :
    (-6) * ((m₁-a*m₀)/(n₁-a*n₀) - (m₁-b*m₀)/(n₁-b*n₀))/(b-a)
      = 6 * (m₀*n₁-m₁*n₀)/(n₀*n₂-n₁^2) :=
  normalized_compensation a b n₀ n₁ n₂ m₀ m₁ hab ha hb h

example {R : Type*} [CommRing R] (v₁ v₂ v₃ L t₁ t₂ t₃ t₄ : R)
    (h₂ : v₂ = v₃*L) (h₃ : t₃ = 0) (h₄ : t₄ = 0) :
    t₄-v₁*t₃+v₂*t₂-v₃*t₁ = v₃*(L*t₂-t₁) :=
  head_top_cancellation v₁ v₂ v₃ L t₁ t₂ t₃ t₄ h₂ h₃ h₄

#print axioms product_of_residual_reads
#print axioms cross_of_residual_reads
#print axioms normalized_compensation
#print axioms monic_quadratic_from_two_moments
#print axioms head_reciprocals
#print axioms head_top_cancellation
