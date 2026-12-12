module

public import Mathlib.Data.Rat.Cast.CharZero
public import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-! Small characteristic-zero coordinate and unit checks for
the first quadratic-centre face. The four-limb derivative is
literal pilot data; this file does not identify it with a coefficient
of the actual tensor. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open Polynomial

noncomputable def biquadraticModulus : ℚ[X] := X^4-C (10 : ℚ)*X^2+1

variable {K : Type*} [Field K] [CharZero K]

omit [CharZero K] in
private theorem biquad_z2 (a b : K) (ha : a^2=2) (hb : b^2=3) :
    (a+b)^2=5+2*a*b := by linear_combination ha+hb

omit [CharZero K] in
private theorem biquad_z3 (a b : K) (ha : a^2=2) (hb : b^2=3) :
    (a+b)^3=11*a+9*b := by
  calc
    _=(a+b)*(a+b)^2 := by ring
    _=_ := by rw [biquad_z2 a b ha hb]; linear_combination (2*b)*ha+(2*a)*hb

theorem biquad_modulus_vanishes (a b : K) (ha : a^2=2) (hb : b^2=3) :
    biquadraticModulus.eval₂ (Rat.castHom K) (a+b)=0 := by
  simp only [biquadraticModulus,eval₂_pow,eval₂_X,eval₂_add,eval₂_sub,eval₂_mul,
    eval₂_C,eval₂_one]
  simp only [map_ofNat]
  have e : (a+b)^4=(a+b)*(11*a+9*b) := by rw [←biquad_z3 a b ha hb]; ring
  rw [e,biquad_z2 a b ha hb]
  linear_combination 11*ha+9*hb

/-- Both choices of the sign of b give exact maps of the same
four-limb coefficient model, with fixed a. -/
noncomputable def quadraticFamilyMap (a b : K) (ha : a^2=2) (hb : b^2=3) :
    AdjoinRoot biquadraticModulus→+*K :=
  AdjoinRoot.lift (Rat.castHom K) (a+b) (biquad_modulus_vanishes a b ha hb)

theorem quadratic_coordinates_read (a b : K) (ha : a^2=2) (hb : b^2=3) :
    ((a+b)^3-9*(a+b))/2=a ∧ (11*(a+b)-(a+b)^3)/2=b := by
  rw [biquad_z3 a b ha hb]
  constructor <;> ring

theorem quadratic_centres_distinct (b : K) (hb : b^2=3) :
    (3+b)/2≠(3-b)/2 := by
  intro e
  have z : b=0 := by linear_combination e
  rw [z] at hb
  norm_num at hb

theorem quadratic_face_ordinates_distinct (b : K) (hb : b^2=3) :
    (162+90*b)/13≠(27+15*b)/2 := by
  intro e
  have z : 27+15*b=0 := by linear_combination -(26:K)*e
  have h : (27+15*b)*(27-15*b)=54 := by linear_combination -(225:K)*hb
  rw [z,zero_mul] at h
  norm_num at h

omit [CharZero K] in
private theorem biquad_ne_zero_of_norm (a b r s t v : K) (ha : a^2=2) (hb : b^2=3)
    (hn : (r^2+3*t^2-2*(s^2+3*v^2))^2-3*(2*r*t-4*s*v)^2≠0) :
    r+s*a+t*b+v*a*b≠0 := by
  intro h
  have hx : (r+t*b)+a*(s+v*b)=0 := by linear_combination h
  have hprod : ((r+t*b)+a*(s+v*b))*((r+t*b)-a*(s+v*b))=
      (r+t*b)^2-2*(s+v*b)^2 := by linear_combination -(s+v*b)^2*ha
  rw [hx,zero_mul] at hprod
  let d:=r^2+3*t^2-2*(s^2+3*v^2)
  let e:=2*r*t-4*s*v
  have hsplit : (r+t*b)^2-2*(s+v*b)^2=d+e*b := by
    dsimp only [d,e]
    linear_combination (t^2-2*v^2)*hb
  have h0 : d+e*b=0 := hsplit.symm.trans hprod.symm
  have hN : (d+e*b)*(d-e*b)=d^2-3*e^2 := by linear_combination -(e^2)*hb
  rw [h0,zero_mul] at hN
  exact hn hN.symm

/-- The literal derivative coefficients from the exact quadratic
pilot, with the common denominator 26 preserved. -/
noncomputable def quadraticFaceDerivative (z : K) : K :=
  (0x89ba6f1+0x1b153e49*z-26*0x890b2*z^2-0x2bc5fb7*z^3)/26

theorem literal_quadratic_face_derivative_ne_zero (a b : K) (ha : a^2=2) (hb : b^2=3) :
    quadraticFaceDerivative (a+b)≠0 := by
  let r : ℤ := 0x89ba6f1-5*26*0x890b2
  let s : ℤ := 0x1b153e49-11*0x2bc5fb7
  let t : ℤ := 0x1b153e49-9*0x2bc5fb7
  let v : ℤ := -2*26*0x890b2
  have hn : (r^2+3*t^2-2*(s^2+3*v^2))^2-3*(2*r*t-4*s*v)^2≠0 := by
    norm_num [r,s,t,v]
  have hnK : ((r:K)^2+3*(t:K)^2-2*((s:K)^2+3*(v:K)^2))^2-
      3*(2*(r:K)*(t:K)-4*(s:K)*(v:K))^2≠0 := by
    have hi : (Int.cast ((r^2+3*t^2-2*(s^2+3*v^2))^2-3*(2*r*t-4*s*v)^2) : K)≠0 :=
      Int.cast_ne_zero.mpr hn
    simpa only [Int.cast_pow,Int.cast_sub,Int.cast_add,Int.cast_mul,Int.cast_ofNat] using hi
  have form : quadraticFaceDerivative (a+b)=((r:K)+(s:K)*a+(t:K)*b+(v:K)*a*b)/26 := by
    unfold quadraticFaceDerivative
    rw [biquad_z2 a b ha hb,biquad_z3 a b ha hb]
    simp only [r,s,t,v,Int.cast_sub,Int.cast_mul,Int.cast_neg,Int.cast_ofNat]
    ring
  rw [form]
  exact div_ne_zero (biquad_ne_zero_of_norm a b _ _ _ _ ha hb hnK) (by norm_num)

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
