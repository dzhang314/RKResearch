module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0PaidBank
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R12HCrossOne
import Mathlib.Tactic.Ring

@[expose] public section

/-! Linear signed W=0 r2 factors, independent of either
dot or target. Gamma is a linear splice of the paid power
bank; no new power or integer coefficient is evaluated. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open IntegerPolyRootReplay (eval sub add scale eval_add eval_sub eval_scale)

def quadraticR2AffineTape (D : ℤ) (p : QuadraticTimeTapes) : QuadraticTimeTapes :=
  let c : QuadraticTimeTapes:= ![[3*D],[],[],[]]
  fun j=>sub (c j) (p j)

def quadraticR2GuardTape (D : ℤ) (p : Fin 6→QuadraticTimeTapes) : QuadraticTimeTapes :=
  fun j=>sub (add (sub (p 5 j) (scale (4*D) (p 4 j))) (scale (5*D^2) (p 3 j)))
    (scale (2*D^3) (p 2 j))

theorem quadratic_r2_affine_read {R : Type*} [CommRing R] (t z : R)
    (D : ℤ) (p : QuadraticTimeTapes) :
    quadraticTapeRead t z (quadraticR2AffineTape D p)=3*(D:R)-quadraticTapeRead t z p := by
  change eval (sub [3*D] (p 0)) t+eval (sub [] (p 1)) t*z+
    eval (sub [] (p 2)) t*z^2+eval (sub [] (p 3)) t*z^3=_
  simp only [quadraticTapeRead,eval_sub,eval,Int.cast_mul,Int.cast_ofNat,mul_zero,add_zero,zero_sub]
  ring

theorem quadratic_r2_guard_read {R : Type*} [CommRing R] (t z : R)
    (D : ℤ) (p : Fin 6→QuadraticTimeTapes) :
    quadraticTapeRead t z (quadraticR2GuardTape D p)=
      quadraticSharedGuard (D:R) (fun i=>quadraticTapeRead t z (p i)) := by
  change quadraticTapeRead t z (quadraticR2GuardTape D p)=
    quadraticTapeRead t z (p 5)-4*((D:R)*quadraticTapeRead t z (p 4))+
      5*((D:R)^2*quadraticTapeRead t z (p 3))-2*((D:R)^3*quadraticTapeRead t z (p 2))
  simp only [quadraticR2GuardTape,quadraticTapeRead,eval_sub,eval_add,eval_scale,
    Int.cast_mul,Int.cast_pow,Int.cast_ofNat]
  ring

def quadraticW0R2AffineTape : QuadraticTimeTapes :=
  quadraticR2AffineTape (quadraticW0Den:ℤ) quadraticW0Tape

def quadraticW0R2GuardTape (width : ℕ) : QuadraticTimeTapes :=
  quadraticR2GuardTape (quadraticW0Den:ℤ)
    (fun i=>quadraticTapePrefix width (quadraticW0PaidRemainders i))

theorem quadratic_w0_r2_affine_read {R : Type*} [CommRing R] (t z : R) :
    quadraticTapeRead t z quadraticW0R2AffineTape=3*(quadraticW0Den:R)-quadraticTapeRead t z quadraticW0Tape := by
  unfold quadraticW0R2AffineTape
  have h:=quadratic_r2_affine_read t z (quadraticW0Den:ℤ) quadraticW0Tape
  rw [Int.cast_natCast] at h
  exact h

theorem quadratic_w0_r2_guard_read {R : Type*} [CommRing R] (t z : R) (width : ℕ) (nil : t^width=0) :
    quadraticTapeRead t z (quadraticW0R2GuardTape width)=
      quadraticSharedGuard (quadraticW0Den:R) (fun i=>quadraticTapeRead t z (quadraticW0PaidRemainders i)) := by
  rw [quadraticW0R2GuardTape,quadratic_r2_guard_read,Int.cast_natCast]
  have h : (fun i : Fin 6=>quadraticTapeRead t z (quadraticTapePrefix width (quadraticW0PaidRemainders i)))=
      (fun i : Fin 6=>quadraticTapeRead t z (quadraticW0PaidRemainders i)) :=
    funext (fun i=>quadratic_tape_prefix_read_of_nil t z width (quadraticW0PaidRemainders i) nil)
  rw [h]

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
