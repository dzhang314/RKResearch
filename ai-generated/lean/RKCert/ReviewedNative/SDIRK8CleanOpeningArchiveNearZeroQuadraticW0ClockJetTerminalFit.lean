module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0ClockJetTerminalRestore
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0ClockJetTerminalZeroChecked
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0ClockJetTerminalOneChecked
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0ClockJetTerminalTwoChecked
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0ClockJetTerminalThreeChecked
import Mathlib.Tactic.FinCases

@[expose] public section

/-! Assemble the exact terminal zero and discharge the literal
eighteen-slot jet fit for the original quadratic clock factor. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace

open Polynomial

theorem quadratic_w0_clock_jet_terminal_checked (j : Fin 4) :
    quadraticW0ClockJetTerminalCheck j=true := by
  fin_cases j
  · exact quadratic_w0_clock_jet_terminal_zero_checked
  · exact quadratic_w0_clock_jet_terminal_one_checked
  · exact quadratic_w0_clock_jet_terminal_two_checked
  · exact quadratic_w0_clock_jet_terminal_three_checked

theorem quadratic_w0_clock_jet_int_checked : quadraticW0ClockJetInt=0 :=
  quadratic_w0_clock_jet_int_zero_of_terminal_checks quadratic_w0_clock_jet_terminal_checked

theorem quadratic_w0_clock_jet_fit_checked : QuadraticW0ClockJetFit :=
  quadratic_w0_clock_jet_int_checked

theorem actual_quadratic_W0_clock_jet_checked {K : Type*} [Field K] [CharZero K]
    (a b : K) (ha : a^2=2) (hb : b^2=3)
    (F : (K[X])[X]) (factor : quadraticClockChart a b=C ((X:K[X])^3)*F) :
    (X:K[X])^18∣F.eval (quadraticLiteralJet a b) :=
  actual_quadratic_W0_clock_jet_of_int_zero a b ha hb F factor quadratic_w0_clock_jet_fit_checked

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
