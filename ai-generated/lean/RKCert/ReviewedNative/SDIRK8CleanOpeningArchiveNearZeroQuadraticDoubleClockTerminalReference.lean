module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticDoubleClockTerminalTape
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticDoubleClockLiteralFits

@[expose] public section

/-! Both endpoints use the unchanged exact reference. The
characteristic-zero norm has its own checked source; only the
eight signed time-five comparisons are finite premises here. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open Polynomial

theorem actual_quadratic_double_discriminant_of_terminal_fits {K : Type*} [Field K] [CharZero K]
    (a b : K) (ha : a^2=2) (hb : b^2=3) (F : (K[X])[X])
    (chart : quadraticClockChart a b=C ((X:K[X])^3)*F)
    (dbl : (X:K[X])^2∣(F.map (evalRingHom (0:K))).taylor (quadraticDoubleOrdinate b))
    (lead : (2:K)^24*quadraticDoubleHeadA F b=
      (quadraticCrossFirst (1+a))^3*(-18*(-10-6*b))*(8*b)^2)
    (h₀ : QuadraticDoubleTimeFiveFit 0 quadraticDoubleRefZero)
    (h₁ : QuadraticDoubleTimeFiveFit 1 quadraticDoubleRefOne) :
    (quadraticDoubleHeadB F b)^2-4*quadraticDoubleHeadA F b*quadraticDoubleHeadC F b≠0 :=
  actual_quadratic_double_discriminant_of_literal_checks a b ha hb F chart dbl lead
    (quadratic_double_literal_output_of_time_five 0 quadraticDoubleRefZero h₀)
    (quadratic_double_literal_output_of_time_five 1 quadraticDoubleRefOne h₁)

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
