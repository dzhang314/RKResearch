module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0ClockJetArmsData
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0ClockJetRightTailData
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0ClockJetGuardProductData
public import RKCert.ReviewedNative.IntegerPackedExprLowPrefix
import all RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0ClockJetArmsRead
import Mathlib.Tactic.Ring

@[expose] public section

/-! The terminal only needs the shifted product of the already
paid guard and right factors with the two head-zero arm tails.
The target is the empty integer tape. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace

open IntegerPolyRootReplay (ZP eval)
open IntegerPolyRootReplay.Packing (Expr lowEqualCheck read_of_low_packed)

def quadraticW0ClockJetTerminalPTail : QuadraticTimeTapes :=
  fun j=>(quadraticW0ClockJetArmRemainder false j).drop 1

def quadraticW0ClockJetTerminalQTail : QuadraticTimeTapes :=
  fun j=>(quadraticW0ClockJetArmRemainder true j).drop 1

def quadraticW0ClockJetTerminalRight : QuadraticTimeTapes :=
  ![quadraticW0ClockJetRightZeroRemainder,quadraticW0ClockJetRightOneRemainder,
    quadraticW0ClockJetRightTwoRemainder,quadraticW0ClockJetRightThreeRemainder]

def quadraticW0ClockJetTerminalExpr (j : Fin 4) : Expr :=
  quadraticClockJetArmExpr quadraticW0ClockJetGuardProductRemainder
    quadraticW0ClockJetTerminalRight quadraticW0ClockJetTerminalPTail quadraticW0ClockJetTerminalQTail j

def quadraticW0ClockJetTerminalShiftExpr (j : Fin 4) : Expr :=
  .times (.atom [0,1]) (quadraticW0ClockJetTerminalExpr j)

def quadraticW0ClockJetTerminalBase : ℕ :=
  0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def quadraticW0ClockJetTerminalCheck (j : Fin 4) : Bool :=
  lowEqualCheck quadraticW0ClockJetTerminalBase 21 (quadraticW0ClockJetTerminalShiftExpr j) []

section
variable {R : Type*} [CommRing R]

private theorem clock_jet_terminal_limb (t : R) (nil : t^21=0)
    (j : Fin 4) (checked : quadraticW0ClockJetTerminalCheck j=true) :
    t*IntegerPolyRootReplay.Packing.read t (quadraticW0ClockJetTerminalExpr j)=0 := by
  have h : lowEqualCheck quadraticW0ClockJetTerminalBase 21 (quadraticW0ClockJetTerminalShiftExpr j) []=true :=
    checked
  have e:=read_of_low_packed t nil h
  have mon : eval ([0,1]:ZP) t=t := by simp [eval]
  have emp : eval ([]:ZP) t=0 := rfl
  simpa only [quadraticW0ClockJetTerminalShiftExpr,IntegerPolyRootReplay.Packing.read,mon,emp] using e

private theorem clock_jet_terminal_assemble (t z : R) (r : Fin 4→R) (h : ∀ j,t*r j=0) :
    t*(r 0+r 1*z+r 2*z^2+r 3*z^3)=0 := by
  calc
    _=t*r 0+(t*r 1)*z+(t*r 2)*z^2+(t*r 3)*z^3 := by ring
    _=0 := by rw [h 0,h 1,h 2,h 3]; simp only [zero_mul,add_zero]

theorem quadratic_w0_clock_jet_terminal_shift_zero_of_checks (t z : R)
    (rel : z^4=10*z^2-1) (nil : t^21=0)
    (checked : ∀ j : Fin 4,quadraticW0ClockJetTerminalCheck j=true) :
    t*(quadraticTapeRead t z quadraticW0ClockJetGuardProductRemainder*
        quadraticTapeRead t z quadraticW0ClockJetTerminalPTail+
      quadraticTapeRead t z quadraticW0ClockJetTerminalRight*
        quadraticTapeRead t z quadraticW0ClockJetTerminalQTail)=0 := by
  let r:=fun j=>IntegerPolyRootReplay.Packing.read t (quadraticW0ClockJetTerminalExpr j)
  have e : quadraticTapeRead t z quadraticW0ClockJetGuardProductRemainder*
      quadraticTapeRead t z quadraticW0ClockJetTerminalPTail+
      quadraticTapeRead t z quadraticW0ClockJetTerminalRight*
      quadraticTapeRead t z quadraticW0ClockJetTerminalQTail=
        r 0+r 1*z+r 2*z^2+r 3*z^3 :=
    clock_jet_arm_radical_read t z rel quadraticW0ClockJetGuardProductRemainder
      quadraticW0ClockJetTerminalRight quadraticW0ClockJetTerminalPTail quadraticW0ClockJetTerminalQTail
  exact (congrArg (fun w=>t*w) e).trans
    (clock_jet_terminal_assemble t z r (fun j=>clock_jet_terminal_limb t nil j (checked j)))

end
end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
