module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R0DenominatorPalette
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0SampleRead
import all RKCert.ReviewedNative.MonicCoefficientModel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-! Read the original unrounded row 0 using one common small
denominator. The outer multiplier is not a tape operation:
no packed comparison or determinant appears in this leaf. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open Polynomial MonicCoefficientModel
open IntegerPolyRootReplay (shift eval_shift)

def quadraticW0R0SmallNumerator (i : Fin 30) (k : Fin 4) : ℤ :=
  (quadraticStrippedCentreQ 0 i k).1*(13:ℤ)^(30-quadraticW0R0DenExponent i k)

def quadraticW0R0SmallTape : QuadraticTimeTapes :=
  fun k=>List.ofFn (fun i=>quadraticW0R0SmallNumerator i k)

def quadraticW0R0ShiftedSmallTape : QuadraticTimeTapes :=
  fun k=>shift (quadraticW0R0SmallTape k) 3

theorem quadratic_w0_r0_small_tape_length (k : Fin 4) : (quadraticW0R0SmallTape k).length=30 := by
  simp [quadraticW0R0SmallTape]

theorem quadratic_w0_r0_shifted_tape_length (k : Fin 4) :
    (quadraticW0R0ShiftedSmallTape k).length=33 := by
  simp [quadraticW0R0ShiftedSmallTape,shift,quadratic_w0_r0_small_tape_length]

theorem quadratic_w0_r0_shifted_prefix_zero (k : Fin 4) (j : ℕ) (hj : j<3) :
    (quadraticW0R0ShiftedSmallTape k).getD j 0=0 := by
  have h : j=0 ∨ j=1 ∨ j=2 := by omega
  rcases h with rfl | rfl | rfl <;> rfl

private theorem quadratic_r0_small_nominal (i : Fin 30) (k : Fin 4) :
    (quadraticW0R0SmallNumerator i k:ℚ)=(quadraticW0R0SmallDen:ℚ)*
      (((quadraticStrippedCentreQ 0 i k).1:ℚ)/((quadraticStrippedCentreQ 0 i k).2:ℚ)) := by
  let q:=quadraticStrippedCentreQ 0 i k
  let e:=quadraticW0R0DenExponent i k
  have den : (q.2:ℚ)=(13:ℚ)^e := by
    change ((quadraticStrippedCentreQ 0 i k).2:ℚ)=(13:ℚ)^e
    rw [quadratic_w0_r0_den_power,Nat.cast_pow,Nat.cast_ofNat]
  have hz : (q.2:ℚ)≠0 := by rw [den]; exact pow_ne_zero _ (by norm_num)
  have he : 30-e+e=30 := Nat.sub_add_cancel (quadratic_w0_r0_den_exponent_le i k)
  change ((q.1*(13:ℤ)^(30-e):ℤ):ℚ)=(quadraticW0R0SmallDen:ℚ)*((q.1:ℚ)/(q.2:ℚ))
  rw [Int.cast_mul,Int.cast_pow,Int.cast_ofNat,←mul_div_assoc]
  apply (eq_div_iff hz).2
  calc
    _=((13:ℚ)^(30-e)*(13:ℚ)^e)*(q.1:ℚ) := by rw [den]; ac_rfl
    _=_ := by rw [←pow_add,he,quadraticW0R0SmallDen,Nat.cast_pow,Nat.cast_ofNat]

section
variable {R : Type*} [CommRing R]

theorem quadratic_w0_r0_shifted_small_tape_read (t z : R) :
    quadraticTapeRead t z quadraticW0R0ShiftedSmallTape=
      t^3*quadraticTapeRead t z quadraticW0R0SmallTape := by
  simp only [quadraticTapeRead,quadraticW0R0ShiftedSmallTape,eval_shift]
  ring
end

variable {K R : Type*} [Field K] [CharZero K] [CommRing R]

private theorem quadratic_w0_r0_stripped_coeff (a b : K) (ha : a^2=2) (hb : b^2=3)
    (i : Fin 30) :
    (quadraticW0StrippedPolynomial a b ha hb 0).coeff i.val=
      ∑ k : Fin 4, (Rat.castHom K)
        (((quadraticStrippedCentreQ 0 i k).1:ℚ)/((quadraticStrippedCentreQ 0 i k).2:ℚ))*(a+b)^k.val := by
  have h : (quadraticW0StrippedPolynomial a b ha hb 0).coeff i.val=
      quadraticModelRead a b ha hb (quadraticW0StrippedCoord 0 i.val) :=
    coefficientPoly_coeff _ i
  rw [h]
  simp only [quadraticW0StrippedCoord,dite_eq_left (show (0:Fin 4).val<3 by decide),dite_eq_left i.isLt]
  exact quadratic_model_read_of_coeffs a b ha hb _

theorem quadratic_w0_r0_small_exact_read (a b : K) (ha : a^2=2) (hb : b^2=3) :
    quadraticTapeRead (X:K[X]) (C (a+b)) quadraticW0R0SmallTape=
      C (quadraticW0R0SmallDen:K)*quadraticW0StrippedPolynomial a b ha hb 0 := by
  let q:=quadraticW0StrippedPolynomial a b ha hb 0
  have hsmall (i : Fin 30) (k : Fin 4) :
      (quadraticW0R0SmallNumerator i k:K)=(quadraticW0R0SmallDen:K)*
        (Rat.castHom K) (((quadraticStrippedCentreQ 0 i k).1:ℚ)/((quadraticStrippedCentreQ 0 i k).2:ℚ)) := by
    simpa only [map_intCast,map_natCast,map_mul] using congrArg (Rat.castHom K) (quadratic_r0_small_nominal i k)
  change quadraticTapeRead (X:K[X]) (C (a+b)) quadraticW0R0SmallTape=C (quadraticW0R0SmallDen:K)*q
  ext j
  rw [quadratic_tape_poly_coeff,coeff_C_mul]
  by_cases hj : j<30
  · let i : Fin 30:=⟨j,hj⟩
    have hlimb (k : Fin 4) : (quadraticW0R0SmallTape k).getD j 0=quadraticW0R0SmallNumerator i k := by
      simp only [quadraticW0R0SmallTape,List.getD_eq_getElem?_getD,List.getElem?_ofFn,
        dite_eq_left hj,Option.getD_some]
      rfl
    have hq : q.coeff j=∑ k : Fin 4, (Rat.castHom K)
        (((quadraticStrippedCentreQ 0 i k).1:ℚ)/((quadraticStrippedCentreQ 0 i k).2:ℚ))*(a+b)^k.val :=
      quadratic_w0_r0_stripped_coeff a b ha hb i
    simp only [hlimb,hq,hsmall,Fin.sum_univ_four,show (0:Fin 4).val=0 by rfl,
      show (1:Fin 4).val=1 by rfl,show (2:Fin 4).val=2 by rfl,show (3:Fin 4).val=3 by rfl,
      pow_zero,pow_one,mul_one]
    ring
  · have hlimb (k : Fin 4) : (quadraticW0R0SmallTape k).getD j 0=0 := by
      simp only [quadraticW0R0SmallTape,List.getD_eq_getElem?_getD,List.getElem?_ofFn,
        dite_eq_right hj,Option.getD_none]
    have hq : q.coeff j=0 :=
      (degree_lt_iff_coeff_zero _ 30).mp (degree_sum_fin_lt _) _ (Nat.le_of_not_gt hj)
    simp only [hlimb,hq,Int.cast_zero,zero_mul,mul_zero,add_zero]

theorem quadratic_w0_r0_scaled_target_read (m : K[X]→+*R) (a b : K) (ha : a^2=2) (hb : b^2=3) :
    let d:=m (C (quadraticW0Den:K))
    let q:=quadraticW0StrippedPolynomial a b ha hb 0
    m (C (quadraticW0R0OuterScale:K))*quadraticTapeRead (m X) (m (C (a+b))) quadraticW0R0ShiftedSmallTape=
      (8*d^13)*((m X)^3*m q) := by
  let f:=m.comp (C:K→+*K[X])
  let d:=f (quadraticW0Den:K)
  let t:=m X
  let z:=m (C (a+b))
  let q:=quadraticW0StrippedPolynomial a b ha hb 0
  have hfactor : f (quadraticW0R0OuterScale:K)*f (quadraticW0R0SmallDen:K)=8*d^13 := by
    have h := congrArg (fun n : ℕ=>f (n:K)) quadratic_w0_r0_outer_scale_split
    simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,map_mul,map_pow,map_ofNat,d] using h
  have ht : quadraticTapeRead t z quadraticW0R0SmallTape=f (quadraticW0R0SmallDen:K)*m q := by
    have h := congrArg m (quadratic_w0_r0_small_exact_read a b ha hb)
    simpa only [quadratic_tape_map,map_mul,t,z,q,f,RingHom.comp_apply] using h
  change f (quadraticW0R0OuterScale:K)*quadraticTapeRead t z quadraticW0R0ShiftedSmallTape=
    (8*d^13)*(t^3*m q)
  calc
    _=(f (quadraticW0R0OuterScale:K)*f (quadraticW0R0SmallDen:K))*(t^3*m q) := by
      rw [quadratic_w0_r0_shifted_small_tape_read,ht]
      ac_rfl
    _=_ := by rw [hfactor]

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
