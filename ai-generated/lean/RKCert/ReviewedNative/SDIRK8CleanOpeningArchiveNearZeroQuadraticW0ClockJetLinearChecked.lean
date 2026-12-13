module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0ClockJetLinearZeroChecked
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0ClockJetLinearOneChecked
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0ClockJetLinearTwoChecked
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0ClockJetLinearThreeChecked
import Mathlib.Tactic.FinCases

@[expose] public section

/-! Exact width-21 linear factors for the original clock-jet read.
The right factor and the two product arms are not checked here. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace

theorem quadratic_w0_clock_jet_linear_literal_width (j : Fin 4) :
    (quadraticW0ClockJetSLiteral j).length=21 ∧ (quadraticW0ClockJetBLiteral j).length=21 := by
  fin_cases j <;> exact ⟨rfl,rfl⟩

theorem quadratic_w0_clock_jet_linear_literal_fit (j : Fin 4) :
    QuadraticW0ClockJetLinearLimbFit j (quadraticW0ClockJetSLiteral j) (quadraticW0ClockJetBLiteral j) := by
  fin_cases j
  · exact quadratic_w0_clock_jet_linear_zero_checked
  · exact quadratic_w0_clock_jet_linear_one_checked
  · exact quadratic_w0_clock_jet_linear_two_checked
  · exact quadratic_w0_clock_jet_linear_three_checked

theorem quadratic_w0_clock_jet_linear_literal_read {R : Type*} [CommRing R]
    (t z : R) (rel : z^4=10*z^2-1) :
    let Q:=quadraticW0I3IncidenceOpeningQ 21 t z
    (12+4*(z^3-9*z))*Q 0=quadraticTapeRead t z quadraticW0ClockJetSLiteral ∧
      2*Q 1-(4-(z^3-9*z))*Q 0=quadraticTapeRead t z quadraticW0ClockJetBLiteral :=
  quadratic_w0_clock_jet_linear_read t z rel quadraticW0ClockJetSLiteral quadraticW0ClockJetBLiteral
    quadratic_w0_clock_jet_linear_literal_fit

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
