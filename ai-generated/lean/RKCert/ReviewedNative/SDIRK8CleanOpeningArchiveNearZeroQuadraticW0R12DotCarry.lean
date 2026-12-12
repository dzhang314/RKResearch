module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R0DotRead
import all RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R0DotRead

@[expose] public section

/-! Parameterize the stock three-product signed dot carry by
time width. Earlier 33-slot checks are unchanged. Everything
here is over arbitrary tapes and target rings. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open IntegerPolyRootReplay (ZP eval shift eval_shift)
open IntegerPolyRootReplay.Packing (equalCheck eq_of_packed)

def quadraticTimeTapeDot {R : Type*} [CommRing R]
    (t z : R) (p q : Fin 3→QuadraticTimeTapes) : R :=
  quadraticTapeRead t z (p 0)*quadraticTapeRead t z (q 0)+
  quadraticTapeRead t z (p 1)*quadraticTapeRead t z (q 1)+
  quadraticTapeRead t z (p 2)*quadraticTapeRead t z (q 2)

def quadraticDotWidthLimbCheck (width : ℕ) (p q : Fin 3→QuadraticTimeTapes)
    (j : Fin 4) (base : ℕ) (rem high : ZP) : Bool :=
  equalCheck base (quadraticR0DotExpr p q j)
    (.plus (.atom rem) (.times (.atom (shift [1] width)) (.atom high)))

theorem quadratic_dot_width_limb_read {R : Type*} [CommRing R]
    (t : R) (width : ℕ) (p q : Fin 3→QuadraticTimeTapes)
    (j : Fin 4) (base : ℕ) (rem high : ZP) (nil : t^width=0)
    (checked : quadraticDotWidthLimbCheck width p q j base rem high=true) :
    IntegerPolyRootReplay.Packing.read t (quadraticR0DotExpr p q j)=eval rem t := by
  have sh : eval (shift [1] width) t=t^width := by
    rw [eval_shift]
    simp [eval]
  have check : equalCheck base (quadraticR0DotExpr p q j)
      (.plus (.atom rem) (.times (.atom (shift [1] width)) (.atom high)))=true := checked
  have h:=eq_of_packed t check
  simpa only [IntegerPolyRootReplay.Packing.read,sh,nil,zero_mul,add_zero] using h

theorem quadratic_dot_width_read_of_checks {R : Type*} [CommRing R]
    (t z : R) (width : ℕ) (hz : z^4=10*z^2-1) (nil : t^width=0)
    (p q : Fin 3→QuadraticTimeTapes) (base : Fin 4→ℕ) (rem high : QuadraticTimeTapes)
    (checked : ∀ j : Fin 4,quadraticDotWidthLimbCheck width p q j (base j) (rem j) (high j)=true) :
    quadraticTapeRead t z rem=quadraticTimeTapeDot t z p q := by
  have read (j : Fin 4) :
      IntegerPolyRootReplay.Packing.read t (quadraticR0DotExpr p q j)=eval (rem j) t :=
    quadratic_dot_width_limb_read t width p q j (base j) (rem j) (high j) nil (checked j)
  simpa only [quadraticTimeTapeDot,quadraticTapeRead,IntegerPolyRootReplay.Packing.data_eval,read] using
    quadratic_r0_dot_radical_read t z hz p q

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
