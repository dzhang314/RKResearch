module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0C1MassData
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0C1ClockData
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0C2MassData
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0C2ClockData
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticTimeCarry
import all RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticTimeCarry
import Mathlib.Tactic.Ring

@[expose] public section

/-! One reusable signed cross expression. The first pilot
selects only the constant radical limb of c1.b*c2.c-c1.c*c2.b.
It makes no claim about the other limbs, the dot, or the target. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open IntegerPolyRootReplay (ZP eval shift eval_shift)
open IntegerPolyRootReplay.Packing (Expr equalCheck eq_of_packed)

def quadraticR0CrossExpr (p q r s : QuadraticTimeTapes) (j : Fin 4) : Expr :=
  .minus (quadraticTapeProductExpr p q j) (quadraticTapeProductExpr r s j)

def quadraticR0CrossLimbCheck (base : ℕ) (p q r s : QuadraticTimeTapes)
    (rem high : ZP) (j : Fin 4) : Bool :=
  equalCheck base (quadraticR0CrossExpr p q r s j)
    (.plus (.atom rem) (.times (.atom (shift [1] 33)) (.atom high)))

def quadraticW0R0CrossAPilotCheck (base : ℕ) (rem high : ZP) : Bool :=
  quadraticR0CrossLimbCheck base
    quadraticW0C1MassTape quadraticW0C2ClockRemainder
    quadraticW0C1ClockTape quadraticW0C2MassRemainder rem high 0

variable {R : Type*} [CommRing R]

theorem quadratic_r0_cross_radical_read (t z : R) (hz : z^4=10*z^2-1)
    (p q r s : QuadraticTimeTapes) :
    quadraticTapeRead t z (fun k=>IntegerPolyRootReplay.Packing.data (quadraticR0CrossExpr p q r s k))=
      quadraticTapeRead t z p*quadraticTapeRead t z q-
        quadraticTapeRead t z r*quadraticTapeRead t z s := by
  rw [reduced_product_read t z hz p q,reduced_product_read t z hz r s]
  simp only [quadraticTapeRead,IntegerPolyRootReplay.Packing.data_eval,quadraticR0CrossExpr,
    IntegerPolyRootReplay.Packing.read]
  ring

theorem quadratic_r0_radical_zero_product_read (t : R) (p q : QuadraticTimeTapes) :
    IntegerPolyRootReplay.Packing.read t (quadraticTapeProductExpr p q 0)=
      eval (p 0) t*eval (q 0) t-
        (eval (p 1) t*eval (q 3) t+eval (p 2) t*eval (q 2) t+eval (p 3) t*eval (q 1) t)-
          10*(eval (p 3) t*eval (q 3) t) := by
  simp [quadraticTapeProductExpr,quadraticRawTapeProduct,quadraticTapeLeafProduct,
    IntegerPolyRootReplay.Packing.read]

theorem quadratic_r0_cross_limb_read (t : R) (base : ℕ) (p q r s : QuadraticTimeTapes)
    (rem high : ZP) (j : Fin 4) (nil : t^33=0)
    (checked : quadraticR0CrossLimbCheck base p q r s rem high j=true) :
    IntegerPolyRootReplay.Packing.read t (quadraticR0CrossExpr p q r s j)=eval rem t := by
  have sh : eval (shift [1] 33) t=t^33 := by
    rw [eval_shift]
    simp [eval]
  have check : equalCheck base (quadraticR0CrossExpr p q r s j)
      (.plus (.atom rem) (.times (.atom (shift [1] 33)) (.atom high)))=true := checked
  have h:=eq_of_packed t check
  simpa only [IntegerPolyRootReplay.Packing.read,sh,nil,zero_mul,add_zero] using h

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
