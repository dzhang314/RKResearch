module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0ClockJetRightOneChecked
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0ClockJetRightZeroChecked
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0ClockJetRightTwoChecked
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0ClockJetRightThreeChecked
import Mathlib.Tactic.FinCases

@[expose] public section

/-! Assemble the four checked reads of the literal clock-jet right factor.
This does not compute any other factor or the terminal zero. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace

def quadraticW0ClockJetRightCheckedTape : QuadraticTimeTapes :=
  ![quadraticW0ClockJetRightZeroRemainder,quadraticW0ClockJetRightOneRemainder,
    quadraticW0ClockJetRightTwoRemainder,quadraticW0ClockJetRightThreeRemainder]

theorem quadratic_w0_clock_jet_right_tape_length (j : Fin 4) :
    (quadraticW0ClockJetRightCheckedTape j).length=21 := by
  fin_cases j
  · exact quadratic_w0_clock_jet_right_zero_lengths.1
  · exact quadratic_w0_clock_jet_right_one_lengths.1
  · exact quadratic_w0_clock_jet_right_two_lengths.1
  · exact quadratic_w0_clock_jet_right_three_lengths.1

theorem quadratic_w0_clock_jet_right_tape_read {R : Type*} [CommRing R] (t z : R)
    (rel : z^4=10*z^2-1) (nil : t^21=0) :
    (quadraticW0Den:R)*(quadraticW0I3IncidenceOpeningQ 21 t z 2)-
      quadraticTapeRead t z (quadraticTapePrefix 21 quadraticW0R2AffineTape)*
        (quadraticW0I3IncidenceOpeningQ 21 t z 0)=
      quadraticTapeRead t z quadraticW0ClockJetRightCheckedTape := by
  have h:=quadratic_w0_clock_jet_right_factor_read t z rel
  rw [quadratic_w0_clock_jet_right_zero_read t nil,quadratic_w0_clock_jet_right_one_read t nil,
    quadratic_w0_clock_jet_right_two_read t nil,quadratic_w0_clock_jet_right_three_read t nil] at h
  exact h

theorem quadratic_w0_clock_jet_right_model :
    let t:=quadraticI3FinalIntTime 20
    let z:=quadraticI3FinalIntRad 20
    (quadraticW0Den:QuadraticI3FinalIntJet 20)*(quadraticW0I3IncidenceOpeningQ 21 t z 2)-
      quadraticTapeRead t z (quadraticTapePrefix 21 quadraticW0R2AffineTape)*
        (quadraticW0I3IncidenceOpeningQ 21 t z 0)=
      quadraticTapeRead t z quadraticW0ClockJetRightCheckedTape :=
  quadratic_w0_clock_jet_right_tape_read (quadraticI3FinalIntTime 20) (quadraticI3FinalIntRad 20)
    quadratic_w0_clock_jet_int_radical quadratic_w0_clock_jet_int_time_nil

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
