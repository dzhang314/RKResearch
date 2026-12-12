module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R0CrossAPilot
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0C0MassChecked
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0C0ClockChecked
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0C3MassChecked
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0C3ClockChecked
import RKCert.ReviewedNative.IntegerChunkedBezout

@[expose] public section

/-! One signed cross input for the peeled W=0 residuals. We keep
32 time slots in the two rear polars, and check only radical limb
1 of U.b*R.c-U.c*R.b. No concrete equality is asserted here. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open IntegerPolyRootReplay (ZP eval shift eval_shift)
open IntegerPolyRootReplay.Packing (equalCheck eq_of_packed)

def quadraticTapePrefix (width : ℕ) (p : QuadraticTimeTapes) : QuadraticTimeTapes :=
  fun i => (p i).take width

def quadraticCrossWidthLimbCheck (width base : ℕ) (p q r s : QuadraticTimeTapes)
    (rem high : ZP) (j : Fin 4) : Bool :=
  equalCheck base (quadraticR0CrossExpr p q r s j)
    (.plus (.atom rem) (.times (.atom (shift [1] width)) (.atom high)))

def quadraticW0R12HAOneLimbCheck (base : ℕ) (rem high : ZP) : Bool :=
  quadraticCrossWidthLimbCheck 32 base
    quadraticW0C0MassTape (quadraticTapePrefix 32 quadraticW0C3ClockRemainder)
    quadraticW0C0ClockTape (quadraticTapePrefix 32 quadraticW0C3MassRemainder) rem high 1

variable {R : Type*} [CommRing R]

private theorem w0_eval_prefix (t : R) (n : ℕ) (p : ZP) (nil : t^n=0) :
    eval (p.take n) t=eval p t := by
  have h:=IntegerPolyRootReplay.Chunked.eval_append (p.take n) (p.drop n) t
  rw [List.take_append_drop] at h
  by_cases hn : n≤p.length
  · simpa only [List.length_take,Nat.min_eq_left hn,nil,zero_mul,add_zero] using h.symm
  · have hd : p.drop n=[] := List.drop_eq_nil_of_le (Nat.le_of_lt (Nat.lt_of_not_ge hn))
    simpa only [hd,eval,mul_zero,add_zero] using h.symm

theorem quadratic_tape_prefix_read_of_nil (t z : R) (width : ℕ)
    (p : QuadraticTimeTapes) (nil : t^width=0) :
    quadraticTapeRead t z (quadraticTapePrefix width p)=quadraticTapeRead t z p := by
  simp only [quadraticTapeRead,quadraticTapePrefix,w0_eval_prefix t width (p 0) nil,
    w0_eval_prefix t width (p 1) nil,w0_eval_prefix t width (p 2) nil,
    w0_eval_prefix t width (p 3) nil]

theorem quadratic_cross_width_limb_read (t : R) (width base : ℕ) (p q r s : QuadraticTimeTapes)
    (rem high : ZP) (j : Fin 4) (nil : t^width=0)
    (checked : quadraticCrossWidthLimbCheck width base p q r s rem high j=true) :
    IntegerPolyRootReplay.Packing.read t (quadraticR0CrossExpr p q r s j)=eval rem t := by
  have sh : eval (shift [1] width) t=t^width := by
    rw [eval_shift]
    simp [eval]
  have check : equalCheck base (quadraticR0CrossExpr p q r s j)
      (.plus (.atom rem) (.times (.atom (shift [1] width)) (.atom high)))=true := checked
  have h:=eq_of_packed t check
  simpa only [IntegerPolyRootReplay.Packing.read,sh,nil,zero_mul,add_zero] using h

theorem quadratic_w0_r12_h_a_one_read (t : R) (base : ℕ) (rem high : ZP) (nil : t^32=0)
    (checked : quadraticW0R12HAOneLimbCheck base rem high=true) :
    IntegerPolyRootReplay.Packing.read t (quadraticR0CrossExpr
      quadraticW0C0MassTape (quadraticTapePrefix 32 quadraticW0C3ClockRemainder)
      quadraticW0C0ClockTape (quadraticTapePrefix 32 quadraticW0C3MassRemainder) 1)=eval rem t :=
  quadratic_cross_width_limb_read t 32 base
    quadraticW0C0MassTape (quadraticTapePrefix 32 quadraticW0C3ClockRemainder)
    quadraticW0C0ClockTape (quadraticTapePrefix 32 quadraticW0C3MassRemainder) rem high 1 nil checked

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
