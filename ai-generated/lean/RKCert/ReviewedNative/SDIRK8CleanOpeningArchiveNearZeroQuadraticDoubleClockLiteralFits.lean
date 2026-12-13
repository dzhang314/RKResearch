module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticDoubleClockLiteralInputs
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticDoubleClockReferenceNormChecked

@[expose] public section

/-! Only the two actual literal time-five fits remain as finite
premises. The archived integer norm does not substitute for either. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open Polynomial

theorem actual_quadratic_double_discriminant_of_literal_checks {K : Type*} [Field K] [CharZero K]
    (a b : K) (ha : a^2=2) (hb : b^2=3) (F : (K[X])[X])
    (chart : quadraticClockChart a b=C ((X:K[X])^3)*F)
    (dbl : (X:K[X])^2∣(F.map (evalRingHom (0:K))).taylor (quadraticDoubleOrdinate b))
    (lead : (2:K)^24*quadraticDoubleHeadA F b=
      (quadraticCrossFirst (1+a))^3*(-18*(-10-6*b))*(8*b)^2)
    (zero : quadraticDoubleLiteralOutput 0=quadraticDoubleRefZero)
    (one : quadraticDoubleLiteralOutput 1=quadraticDoubleRefOne) :
    (quadraticDoubleHeadB F b)^2-4*quadraticDoubleHeadA F b*quadraticDoubleHeadC F b≠0 := by
  have h₀ : (2:K)^18*((archiveOppositeS (X:K[X]) (C (1+a))).eval
      (quadraticDoubleSample b 0)).coeff 5=quadraticDoubleRefZero.read a b := by
    simpa only [Int.cast_zero] using quadratic_double_literal_output_read a b ha hb 0 quadraticDoubleRefZero zero
  have h₁ : (2:K)^18*((archiveOppositeS (X:K[X]) (C (1+a))).eval
      (quadraticDoubleSample b 1)).coeff 5=quadraticDoubleRefOne.read a b := by
    simpa only [Int.cast_one] using quadratic_double_literal_output_read a b ha hb 1 quadraticDoubleRefOne one
  exact actual_quadratic_double_discriminant_of_two_five_reads a b ha hb F chart dbl lead
    quadraticDoubleRefZero quadraticDoubleRefOne h₀ h₁ quadratic_double_reference_norm_ne_zero

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
