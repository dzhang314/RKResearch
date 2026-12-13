module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0ClockJetLinearChecked
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0C0StrictData
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0C1StrictData
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0C2StrictData
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0C3StrictData
public import RKCert.ReviewedNative.IntegerPackedExprLowPrefix
import all RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticTimeCarry
import Mathlib.Tactic.Ring

@[expose] public section

/-! Shared two-product certificate for the two arms of the
W=0 clock jet, at time width 21. The signed strict tapes are
already scaled; no new normalization factor enters either arm. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace

open IntegerPolyRootReplay (ZP eval)
open IntegerPolyRootReplay.Packing (Expr lowEqualCheck read_of_low_packed)

def quadraticClockJetArmExpr (s b u v : QuadraticTimeTapes) (j : Fin 4) : Expr :=
  .plus (quadraticTapeProductExpr s u j) (quadraticTapeProductExpr b v j)

def quadraticW0ClockJetArmLeft (rear : Bool) : QuadraticTimeTapes :=
  quadraticTapePrefix 21 (if rear then quadraticW0C2StrictRemainder else quadraticW0C0StrictTape)

def quadraticW0ClockJetArmRight (rear : Bool) : QuadraticTimeTapes :=
  quadraticTapePrefix 21 (if rear then quadraticW0C3StrictRemainder else quadraticW0C1StrictTape)

def quadraticW0ClockJetArmExpr (rear : Bool) (j : Fin 4) : Expr :=
  quadraticClockJetArmExpr quadraticW0ClockJetSLiteral quadraticW0ClockJetBLiteral
    (quadraticW0ClockJetArmLeft rear) (quadraticW0ClockJetArmRight rear) j

def quadraticClockJetArmCheck (s b u v : QuadraticTimeTapes) (j : Fin 4)
    (base : ℕ) (rem : ZP) : Bool :=
  lowEqualCheck base 21 (quadraticClockJetArmExpr s b u v j) rem

def quadraticW0ClockJetArmCheck (rear : Bool) (j : Fin 4) (base : ℕ) (rem : ZP) : Bool :=
  quadraticClockJetArmCheck quadraticW0ClockJetSLiteral quadraticW0ClockJetBLiteral
    (quadraticW0ClockJetArmLeft rear) (quadraticW0ClockJetArmRight rear) j base rem

section
variable {R : Type*} [CommRing R]

private theorem clock_jet_arm_radical_read (t z : R) (rel : z^4=10*z^2-1)
    (s b u v : QuadraticTimeTapes) :
    quadraticTapeRead t z s*quadraticTapeRead t z u+quadraticTapeRead t z b*quadraticTapeRead t z v=
      IntegerPolyRootReplay.Packing.read t (quadraticClockJetArmExpr s b u v 0)+
      IntegerPolyRootReplay.Packing.read t (quadraticClockJetArmExpr s b u v 1)*z+
      IntegerPolyRootReplay.Packing.read t (quadraticClockJetArmExpr s b u v 2)*z^2+
      IntegerPolyRootReplay.Packing.read t (quadraticClockJetArmExpr s b u v 3)*z^3 := by
  rw [reduced_product_read t z rel s u,reduced_product_read t z rel b v]
  simp only [quadraticClockJetArmExpr,IntegerPolyRootReplay.Packing.read]
  ring

private theorem clock_jet_arm_limb_read (t : R) (s b u v : QuadraticTimeTapes)
    (j : Fin 4) (base : ℕ) (rem : ZP) (nil : t^21=0)
    (h : quadraticClockJetArmCheck s b u v j base rem=true) :
    IntegerPolyRootReplay.Packing.read t (quadraticClockJetArmExpr s b u v j)=eval rem t :=
  read_of_low_packed t nil h

theorem quadratic_clock_jet_arm_read_of_checks (t z : R) (rel : z^4=10*z^2-1) (nil : t^21=0)
    (s b u v : QuadraticTimeTapes) (base : ℕ) (rem : QuadraticTimeTapes)
    (fit : ∀ j : Fin 4, quadraticClockJetArmCheck s b u v j base (rem j)=true) :
    quadraticTapeRead t z s*quadraticTapeRead t z u+quadraticTapeRead t z b*quadraticTapeRead t z v=
      quadraticTapeRead t z rem := by
  have h (j : Fin 4) :
      IntegerPolyRootReplay.Packing.read t (quadraticClockJetArmExpr s b u v j)=eval (rem j) t :=
    clock_jet_arm_limb_read t s b u v j base (rem j) nil (fit j)
  simpa only [h,quadraticTapeRead] using clock_jet_arm_radical_read t z rel s b u v

theorem quadratic_w0_clock_jet_arm_read_of_checks (t z : R) (rel : z^4=10*z^2-1) (nil : t^21=0)
    (rear : Bool) (base : ℕ) (rem : QuadraticTimeTapes)
    (fit : ∀ j : Fin 4, quadraticW0ClockJetArmCheck rear j base (rem j)=true) :
    let Q:=quadraticW0I3IncidenceOpeningQ 21 t z
    let s:=(12+4*(z^3-9*z))*Q 0
    let b:=2*Q 1-(4-(z^3-9*z))*Q 0
    s*quadraticTapeRead t z (quadraticW0ClockJetArmLeft rear)+
      b*quadraticTapeRead t z (quadraticW0ClockJetArmRight rear)=quadraticTapeRead t z rem := by
  obtain ⟨hs,hb⟩:=quadratic_w0_clock_jet_linear_literal_read t z rel
  dsimp only
  rw [hs,hb]
  exact quadratic_clock_jet_arm_read_of_checks t z rel nil
    quadraticW0ClockJetSLiteral quadraticW0ClockJetBLiteral
    (quadraticW0ClockJetArmLeft rear) (quadraticW0ClockJetArmRight rear) base rem fit

end
end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
