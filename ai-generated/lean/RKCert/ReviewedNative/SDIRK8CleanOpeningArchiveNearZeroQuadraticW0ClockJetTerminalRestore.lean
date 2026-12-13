module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0ClockJetTerminalRead
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0ClockJetSyzygy
import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0ClockJetArmsChecked
import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0ClockJetRightChecked
import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0ClockJetGuardProductChecked
import Mathlib.Tactic.Ring

@[expose] public section

/-! Restore the original scalar only from the four paid input
reads and a conditional terminal zero. No nilpotent factor is
cancelled, and no closed numerical decision belongs here. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace

private theorem clock_jet_terminal_compose {R : Type*} [CommRing R]
    (t gamma q₀ G c C p q P V : R) (p₁ : p=t*P) (q₁ : q=t*V) (c₁ : c=C)
    (g : t*(gamma*q₀)=t*G) (zero : t*(G*P+C*V)=0) :
    gamma*(q₀*p)+c*q=0 := by
  rw [p₁,q₁,c₁]
  calc
    _=(t*(gamma*q₀))*P+t*(C*V) := by ring
    _=(t*G)*P+t*(C*V) := by rw [g]
    _=t*(G*P+C*V) := by ring
    _=0 := zero

theorem quadratic_w0_clock_jet_tape_zero_of_terminal {R : Type*} [CommRing R]
    (t z : R) (rel : z^4=10*z^2-1) (nil : t^21=0)
    (zero : t*(quadraticTapeRead t z quadraticW0ClockJetGuardProductRemainder*
        quadraticTapeRead t z quadraticW0ClockJetTerminalPTail+
      quadraticTapeRead t z quadraticW0ClockJetTerminalRight*
        quadraticTapeRead t z quadraticW0ClockJetTerminalQTail)=0) :
    quadraticW0ClockJetTapeRead t z=0 := by
  let Q:=quadraticW0I3IncidenceOpeningQ 21 t z
  let s:=(12+4*(z^3-9*z))*Q 0
  let b:=2*Q 1-(4-(z^3-9*z))*Q 0
  let read:=fun P : QuadraticTimeTapes=>quadraticTapeRead t z (quadraticTapePrefix 21 P)
  let p:=s*read quadraticW0C0StrictTape+b*read quadraticW0C1StrictTape
  let q:=s*read quadraticW0C2StrictRemainder+b*read quadraticW0C3StrictRemainder
  let c:=(quadraticW0Den:R)*Q 2-read quadraticW0R2AffineTape*Q 0
  let gamma:=quadraticTapeRead t z (quadraticW0R2GuardTape 21)
  let G:=quadraticTapeRead t z quadraticW0ClockJetGuardProductRemainder
  let C:=quadraticTapeRead t z quadraticW0ClockJetTerminalRight
  let P:=quadraticTapeRead t z quadraticW0ClockJetTerminalPTail
  let V:=quadraticTapeRead t z quadraticW0ClockJetTerminalQTail
  obtain ⟨hp,hq⟩:=quadratic_w0_clock_jet_arms_literal_read t z rel nil
  have p₁ : p=t*P :=
    hp.trans (quadratic_clock_jet_tape_read_of_zero_head t z (quadraticW0ClockJetArmRemainder false)
      (quadratic_w0_clock_jet_arm_literal_zero_head false))
  have q₁ : q=t*V :=
    hq.trans (quadratic_clock_jet_tape_read_of_zero_head t z (quadraticW0ClockJetArmRemainder true)
      (quadratic_w0_clock_jet_arm_literal_zero_head true))
  have cTape : quadraticW0ClockJetRightCheckedTape=quadraticW0ClockJetTerminalRight := rfl
  have cr : c=quadraticTapeRead t z quadraticW0ClockJetRightCheckedTape :=
    quadratic_w0_clock_jet_right_tape_read t z rel nil
  have c₁ : c=C := cr.trans (congrArg (quadraticTapeRead t z) cTape)
  have g₁ : t*(gamma*Q 0)=t*G := quadratic_w0_clock_jet_guard_product_shift_checked t z rel nil
  change gamma*(Q 0*p)+c*q=0
  exact clock_jet_terminal_compose t gamma (Q 0) G c C p q P V p₁ q₁ c₁ g₁ zero

theorem quadratic_w0_clock_jet_int_zero_of_terminal_checks
    (checked : ∀ j : Fin 4,quadraticW0ClockJetTerminalCheck j=true) : quadraticW0ClockJetInt=0 := by
  let t:=quadraticI3FinalIntTime 20
  let z:=quadraticI3FinalIntRad 20
  have rel : z^4=10*z^2-1 := quadratic_w0_clock_jet_int_radical
  have nil : t^21=0 := quadratic_w0_clock_jet_int_time_nil
  change quadraticW0ClockJetTapeRead t z=0
  exact quadratic_w0_clock_jet_tape_zero_of_terminal t z rel nil
    (quadratic_w0_clock_jet_terminal_shift_zero_of_checks t z rel nil checked)

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
