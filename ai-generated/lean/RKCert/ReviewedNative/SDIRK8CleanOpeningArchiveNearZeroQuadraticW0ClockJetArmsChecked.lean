module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0ClockJetArmPZeroChecked
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0ClockJetArmPOneChecked
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0ClockJetArmPTwoChecked
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0ClockJetArmPThreeChecked
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0ClockJetArmQZeroChecked
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0ClockJetArmQOneChecked
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0ClockJetArmQTwoChecked
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0ClockJetArmQThreeChecked
import Mathlib.Tactic.FinCases

@[expose] public section

/-! Both width-21 arms from the independently checked low prefixes.
No guard product or terminal zero is checked in this module. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace

theorem quadratic_w0_clock_jet_arm_literal_length (rear : Bool) (j : Fin 4) :
    (quadraticW0ClockJetArmRemainder rear j).length=21 := by
  cases rear <;> fin_cases j <;> rfl

theorem quadratic_w0_clock_jet_arm_literal_zero_head (rear : Bool) (j : Fin 4) :
    (quadraticW0ClockJetArmRemainder rear j).getD 0 0=0 := by
  cases rear <;> fin_cases j <;> rfl

theorem quadratic_w0_clock_jet_arm_literal_fit (rear : Bool) (j : Fin 4) :
    quadraticW0ClockJetArmCheck rear j quadraticW0ClockJetArmBase
      (quadraticW0ClockJetArmRemainder rear j)=true := by
  cases rear
  · fin_cases j
    · exact quadratic_w0_clock_jet_arm_p_zero_checked
    · exact quadratic_w0_clock_jet_arm_p_one_checked
    · exact quadratic_w0_clock_jet_arm_p_two_checked
    · exact quadratic_w0_clock_jet_arm_p_three_checked
  · fin_cases j
    · exact quadratic_w0_clock_jet_arm_q_zero_checked
    · exact quadratic_w0_clock_jet_arm_q_one_checked
    · exact quadratic_w0_clock_jet_arm_q_two_checked
    · exact quadratic_w0_clock_jet_arm_q_three_checked

theorem quadratic_w0_clock_jet_arms_literal_read {R : Type*} [CommRing R]
    (t z : R) (rel : z^4=10*z^2-1) (nil : t^21=0) :
    let Q:=quadraticW0I3IncidenceOpeningQ 21 t z
    let s:=(12+4*(z^3-9*z))*Q 0
    let b:=2*Q 1-(4-(z^3-9*z))*Q 0
    s*quadraticTapeRead t z (quadraticTapePrefix 21 quadraticW0C0StrictTape)+
      b*quadraticTapeRead t z (quadraticTapePrefix 21 quadraticW0C1StrictTape)=
        quadraticTapeRead t z (quadraticW0ClockJetArmRemainder false) ∧
    s*quadraticTapeRead t z (quadraticTapePrefix 21 quadraticW0C2StrictRemainder)+
      b*quadraticTapeRead t z (quadraticTapePrefix 21 quadraticW0C3StrictRemainder)=
        quadraticTapeRead t z (quadraticW0ClockJetArmRemainder true) :=
  ⟨quadratic_w0_clock_jet_arm_read_of_checks t z rel nil false quadraticW0ClockJetArmBase
    (quadraticW0ClockJetArmRemainder false)
    (quadratic_w0_clock_jet_arm_literal_fit false),
   quadratic_w0_clock_jet_arm_read_of_checks t z rel nil true quadraticW0ClockJetArmBase
    (quadraticW0ClockJetArmRemainder true)
    (quadratic_w0_clock_jet_arm_literal_fit true)⟩

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
