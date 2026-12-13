module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R2FactorBankChecked
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3IncidenceOpeningQuotient
public import RKCert.ReviewedNative.IntegerPackedExprLowPrefix
import all RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticTimeCarry
import Mathlib.Tactic.Ring

@[expose] public section

/-! The paid rear guard times the original opening Q0. The
certificate sees X times the product, so the last unshifted
coefficient is deliberately not asserted. No time cancellation. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace

open IntegerPolyRootReplay (ZP eval shift eval_shift)
open IntegerPolyRootReplay.Packing (Expr lowEqualCheck read_of_low_packed)

def quadraticW0ClockJetGuardProductGamma : QuadraticTimeTapes :=
  quadraticTapePrefix 21 quadraticW0R2Guard29Literal

def quadraticW0ClockJetGuardProductQZero : QuadraticTimeTapes :=
  quadraticTapePrefix 21 quadraticW0R0SmallTape

def quadraticW0ClockJetGuardProductExpr (j : Fin 4) : Expr :=
  quadraticTapeProductExpr quadraticW0ClockJetGuardProductGamma
    quadraticW0ClockJetGuardProductQZero j

def quadraticW0ClockJetGuardProductShiftExpr (j : Fin 4) : Expr :=
  .times (.atom [0,1]) (quadraticW0ClockJetGuardProductExpr j)

def quadraticW0ClockJetGuardProductCheck (j : Fin 4) (base : ℕ) (rem : ZP) : Bool :=
  lowEqualCheck base 21 (quadraticW0ClockJetGuardProductShiftExpr j) (shift rem 1)

section
variable {R : Type*} [CommRing R]

theorem quadratic_w0_clock_jet_guard_input_read (t z : R) (nil : t^21=0) :
    quadraticTapeRead t z (quadraticW0R2GuardTape 21)=
      quadraticTapeRead t z quadraticW0ClockJetGuardProductGamma := by
  have nil29 : t^29=0 := by
    rw [show (29:ℕ)=21+8 from rfl,pow_add,nil,zero_mul]
  calc
    _=quadraticTapeRead t z (quadraticW0R2GuardTape 29) :=
      (quadratic_w0_r2_guard_read t z 21 nil).trans (quadratic_w0_r2_guard_read t z 29 nil29).symm
    _=quadraticTapeRead t z quadraticW0R2Guard29Literal := by rw [quadratic_w0_r2_guard29_literal_eq]
    _=_ := (quadratic_tape_prefix_read_of_nil t z 21 quadraticW0R2Guard29Literal nil).symm

private theorem clock_jet_guard_product_shift_limb (t : R) (nil : t^21=0)
    (j : Fin 4) (base : ℕ) (rem : ZP) (fit : quadraticW0ClockJetGuardProductCheck j base rem=true) :
    t*IntegerPolyRootReplay.Packing.read t (quadraticW0ClockJetGuardProductExpr j)=t*eval rem t := by
  have mon : eval ([0,1]:ZP) t=t := by simp [eval]
  have h : lowEqualCheck base 21 (quadraticW0ClockJetGuardProductShiftExpr j) (shift rem 1)=true := fit
  have e:=read_of_low_packed t nil h
  simpa only [quadraticW0ClockJetGuardProductShiftExpr,IntegerPolyRootReplay.Packing.read,
    mon,eval_shift,pow_one] using e

theorem quadratic_w0_clock_jet_guard_product_shift_read_of_checks (t z : R)
    (rel : z^4=10*z^2-1) (nil : t^21=0) (base : ℕ) (rem : QuadraticTimeTapes)
    (fit : ∀ j : Fin 4, quadraticW0ClockJetGuardProductCheck j base (rem j)=true) :
    t*(quadraticTapeRead t z (quadraticW0R2GuardTape 21)*
      quadraticW0I3IncidenceOpeningQ 21 t z 0)=t*quadraticTapeRead t z rem := by
  let P:=fun j=>IntegerPolyRootReplay.Packing.read t (quadraticW0ClockJetGuardProductExpr j)
  have m (j : Fin 4) : t*P j=t*eval (rem j) t :=
    clock_jet_guard_product_shift_limb t nil j base (rem j) (fit j)
  have q : quadraticW0I3IncidenceOpeningQ 21 t z 0=quadraticTapeRead t z quadraticW0ClockJetGuardProductQZero :=
    rfl
  rw [quadratic_w0_clock_jet_guard_input_read t z nil,q]
  have e : quadraticTapeRead t z quadraticW0ClockJetGuardProductGamma*
      quadraticTapeRead t z quadraticW0ClockJetGuardProductQZero=
        P 0+P 1*z+P 2*z^2+P 3*z^3 :=
    reduced_product_read t z rel quadraticW0ClockJetGuardProductGamma quadraticW0ClockJetGuardProductQZero
  rw [e]
  calc
    _=t*P 0+(t*P 1)*z+(t*P 2)*z^2+(t*P 3)*z^3 := by ring
    _=_ := by rw [m 0,m 1,m 2,m 3]; simp only [quadraticTapeRead]; ring

private theorem clock_jet_eval_head_zero (t : R) (p : ZP) (h : p.getD 0 0=0) :
    eval p t=t*eval (p.drop 1) t := by
  cases p with
  | nil =>
    change (0:R)=t*0
    rw [mul_zero]
  | cons a p =>
    have ha : a=0 := by simpa only [List.getD_cons_zero] using h
    change (a:R)+t*eval p t=t*eval p t
    simp only [ha,Int.cast_zero,zero_add]

theorem quadratic_clock_jet_tape_read_of_zero_head (t z : R) (p : QuadraticTimeTapes)
    (head : ∀ j : Fin 4,(p j).getD 0 0=0) :
    quadraticTapeRead t z p=t*quadraticTapeRead t z (fun j=>(p j).drop 1) := by
  have e (j : Fin 4) : eval (p j) t=t*eval ((p j).drop 1) t := clock_jet_eval_head_zero t (p j) (head j)
  simp only [quadraticTapeRead,e]
  ring

theorem quadratic_clock_jet_mul_tape_of_shift_eq (t z x y : R) (p : QuadraticTimeTapes)
    (head : ∀ j : Fin 4,(p j).getD 0 0=0) (h : t*x=t*y) :
    x*quadraticTapeRead t z p=y*quadraticTapeRead t z p := by
  rw [quadratic_clock_jet_tape_read_of_zero_head t z p head]
  let k:=quadraticTapeRead t z (fun j=>(p j).drop 1)
  change x*(t*k)=y*(t*k)
  calc
    _=(t*x)*k := by ring
    _=(t*y)*k := congrArg (fun w=>w*k) h
    _=_ := by ring

end
end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
