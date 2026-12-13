module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0ClockJetGuardProductZeroChecked
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0ClockJetGuardProductOneChecked
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0ClockJetGuardProductTwoChecked
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0ClockJetGuardProductThreeChecked
import Mathlib.Tactic.FinCases

@[expose] public section

/-! Assemble only the shifted guard-product read from four
independent checks. No unshifted degree 20 or terminal zero. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace

theorem quadratic_w0_clock_jet_guard_product_literal_length (j : Fin 4) :
    (quadraticW0ClockJetGuardProductRemainder j).length=20 := by
  fin_cases j <;> rfl

theorem quadratic_w0_clock_jet_guard_product_literal_fit (j : Fin 4) :
    quadraticW0ClockJetGuardProductCheck j quadraticW0ClockJetGuardProductBase
      (quadraticW0ClockJetGuardProductRemainder j)=true := by
  fin_cases j
  · exact quadratic_w0_clock_jet_guard_product_zero_checked
  · exact quadratic_w0_clock_jet_guard_product_one_checked
  · exact quadratic_w0_clock_jet_guard_product_two_checked
  · exact quadratic_w0_clock_jet_guard_product_three_checked

theorem quadratic_w0_clock_jet_guard_product_shift_checked {R : Type*} [CommRing R]
    (t z : R) (rel : z^4=10*z^2-1) (nil : t^21=0) :
    t*(quadraticTapeRead t z (quadraticW0R2GuardTape 21)*
      quadraticW0I3IncidenceOpeningQ 21 t z 0)=
      t*quadraticTapeRead t z quadraticW0ClockJetGuardProductRemainder :=
  quadratic_w0_clock_jet_guard_product_shift_read_of_checks t z rel nil quadraticW0ClockJetGuardProductBase
    quadraticW0ClockJetGuardProductRemainder quadratic_w0_clock_jet_guard_product_literal_fit

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
