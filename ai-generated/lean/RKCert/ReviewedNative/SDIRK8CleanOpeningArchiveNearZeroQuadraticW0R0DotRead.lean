module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticTimeCarry
import all RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticTimeCarry
import Mathlib.Tactic.Ring

@[expose] public section

/-! Three radix-tape products, summed with the cyclic dot's
positive outer signs. Each finite carry is checked independently. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open IntegerPolyRootReplay (ZP eval shift eval_shift)
open IntegerPolyRootReplay.Packing (Expr equalCheck eq_of_packed)

def quadraticR0DotExpr (p q : Fin 3→QuadraticTimeTapes) (j : Fin 4) : Expr :=
  .plus (.plus (quadraticTapeProductExpr (p 0) (q 0) j)
    (quadraticTapeProductExpr (p 1) (q 1) j))
    (quadraticTapeProductExpr (p 2) (q 2) j)

def quadraticR0DotLimbCheck (p q : Fin 3→QuadraticTimeTapes)
    (j : Fin 4) (base : ℕ) (rem high : ZP) : Bool :=
  equalCheck base (quadraticR0DotExpr p q j)
    (.plus (.atom rem) (.times (.atom (shift [1] 33)) (.atom high)))

variable {R : Type*} [CommRing R]

private theorem quadratic_r0_dot_radical_read (t z : R) (hz : z^4=10*z^2-1)
    (p q : Fin 3→QuadraticTimeTapes) :
    quadraticTapeRead t z
        (fun j=>IntegerPolyRootReplay.Packing.data (quadraticR0DotExpr p q j))=
      quadraticTapeRead t z (p 0)*quadraticTapeRead t z (q 0)+
      quadraticTapeRead t z (p 1)*quadraticTapeRead t z (q 1)+
      quadraticTapeRead t z (p 2)*quadraticTapeRead t z (q 2) := by
  rw [reduced_product_read t z hz (p 0) (q 0),reduced_product_read t z hz (p 1) (q 1),
    reduced_product_read t z hz (p 2) (q 2)]
  simp only [quadraticTapeRead,IntegerPolyRootReplay.Packing.data_eval,quadraticR0DotExpr,
    IntegerPolyRootReplay.Packing.read]
  ring

theorem quadratic_r0_dot_limb_read (t : R) (p q : Fin 3→QuadraticTimeTapes)
    (j : Fin 4) (base : ℕ) (rem high : ZP) (nil : t^33=0)
    (checked : quadraticR0DotLimbCheck p q j base rem high=true) :
    IntegerPolyRootReplay.Packing.read t (quadraticR0DotExpr p q j)=eval rem t := by
  have sh : eval (shift [1] 33) t=t^33 := by
    rw [eval_shift]
    simp [eval]
  have check : equalCheck base (quadraticR0DotExpr p q j)
      (.plus (.atom rem) (.times (.atom (shift [1] 33)) (.atom high)))=true := checked
  have h:=eq_of_packed t check
  simpa only [IntegerPolyRootReplay.Packing.read,sh,nil,zero_mul,add_zero] using h

theorem quadratic_r0_dot_read_of_limb_checks (t z : R) (hz : z^4=10*z^2-1) (nil : t^33=0)
    (p q : Fin 3→QuadraticTimeTapes) (base : Fin 4→ℕ) (rem high : QuadraticTimeTapes)
    (checked : ∀ j : Fin 4,quadraticR0DotLimbCheck p q j (base j) (rem j) (high j)=true) :
    quadraticTapeRead t z rem=
      quadraticTapeRead t z (p 0)*quadraticTapeRead t z (q 0)+
      quadraticTapeRead t z (p 1)*quadraticTapeRead t z (q 1)+
      quadraticTapeRead t z (p 2)*quadraticTapeRead t z (q 2) := by
  have h (j : Fin 4) :
      IntegerPolyRootReplay.Packing.read t (quadraticR0DotExpr p q j)=eval (rem j) t :=
    quadratic_r0_dot_limb_read t p q j (base j) (rem j) (high j) nil (checked j)
  simpa only [quadraticTapeRead,IntegerPolyRootReplay.Packing.data_eval,h] using
    quadratic_r0_dot_radical_read t z hz p q

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
