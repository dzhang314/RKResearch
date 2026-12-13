module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0R1TargetPalette
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0SampleRead
import all RKCert.ReviewedNative.MonicCoefficientModel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-! Read exactly original q1 orders 1..29 as a 29-slot
integer tape. The outside scalar is never a packed comparison.
The leading time factor of q1 is reinserted, not cancelled. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open Polynomial MonicCoefficientModel

def quadraticW0R1SmallNumerator (i : Fin 29) (k : Fin 4) : ℤ :=
  (quadraticStrippedCentreQ 1 i.succ k).1*(13:ℤ)^(29-quadraticW0R1DenExponent i k)

def quadraticW0R1SmallTape : QuadraticTimeTapes :=
  fun k=>List.ofFn (fun i=>quadraticW0R1SmallNumerator i k)

theorem quadratic_w0_r1_small_tape_length (k : Fin 4) :
    (quadraticW0R1SmallTape k).length=29 := by
  simp [quadraticW0R1SmallTape]

private theorem quadratic_r1_small_nominal (i : Fin 29) (k : Fin 4) :
    (quadraticW0R1SmallNumerator i k:ℚ)=(quadraticW0R1SmallDen:ℚ)*
      (((quadraticStrippedCentreQ 1 i.succ k).1:ℚ)/((quadraticStrippedCentreQ 1 i.succ k).2:ℚ)) := by
  let q:=quadraticStrippedCentreQ 1 i.succ k
  let e:=quadraticW0R1DenExponent i k
  have den : (q.2:ℚ)=(13:ℚ)^e := by
    change ((quadraticStrippedCentreQ 1 i.succ k).2:ℚ)=(13:ℚ)^e
    rw [quadratic_w0_r1_den_power,Nat.cast_pow,Nat.cast_ofNat]
  have hz : (q.2:ℚ)≠0 := by rw [den]; exact pow_ne_zero _ (by norm_num)
  have he : 29-e+e=29 := Nat.sub_add_cancel (quadratic_w0_r1_den_exponent_le i k)
  change ((q.1*(13:ℤ)^(29-e):ℤ):ℚ)=(quadraticW0R1SmallDen:ℚ)*((q.1:ℚ)/(q.2:ℚ))
  rw [Int.cast_mul,Int.cast_pow,Int.cast_ofNat,←mul_div_assoc]
  apply (eq_div_iff hz).2
  calc
    _=((13:ℚ)^(29-e)*(13:ℚ)^e)*(q.1:ℚ) := by rw [den]; ac_rfl
    _=_ := by rw [←pow_add,he,quadraticW0R1SmallDen,quadraticW0R2SmallDen,Nat.cast_pow,Nat.cast_ofNat]

variable {K R : Type*} [Field K] [CharZero K] [CommRing R]

private theorem quadratic_w0_r1_stripped_coeff (a b : K) (ha : a^2=2) (hb : b^2=3)
    (i : Fin 30) :
    (quadraticW0StrippedPolynomial a b ha hb 1).coeff i.val=
      ∑ k : Fin 4, (Rat.castHom K)
        (((quadraticStrippedCentreQ 1 i k).1:ℚ)/((quadraticStrippedCentreQ 1 i k).2:ℚ))*(a+b)^k.val := by
  have h : (quadraticW0StrippedPolynomial a b ha hb 1).coeff i.val=
      quadraticModelRead a b ha hb (quadraticW0StrippedCoord 1 i.val) :=
    coefficientPoly_coeff _ i
  rw [h]
  have hi : (1:Fin 4).val<3 := Nat.lt_trans (Nat.lt_succ_self 1) (Nat.lt_succ_self 2)
  simp only [quadraticW0StrippedCoord,dite_eq_left hi,dite_eq_left i.isLt]
  exact quadratic_model_read_of_coeffs a b ha hb _

theorem quadratic_w0_r1_small_exact_read (a b : K) (ha : a^2=2) (hb : b^2=3) :
    (X:K[X])*quadraticTapeRead X (C (a+b)) quadraticW0R1SmallTape=
      C (quadraticW0R1SmallDen:K)*quadraticW0StrippedPolynomial a b ha hb 1 := by
  let q:=quadraticW0StrippedPolynomial a b ha hb 1
  have hsmall (i : Fin 29) (k : Fin 4) :
      (quadraticW0R1SmallNumerator i k:K)=(quadraticW0R1SmallDen:K)*
        (Rat.castHom K) (((quadraticStrippedCentreQ 1 i.succ k).1:ℚ)/((quadraticStrippedCentreQ 1 i.succ k).2:ℚ)) := by
    simpa only [map_intCast,map_natCast,map_mul] using congrArg (Rat.castHom K) (quadratic_r1_small_nominal i k)
  change (X:K[X])*quadraticTapeRead X (C (a+b)) quadraticW0R1SmallTape=C (quadraticW0R1SmallDen:K)*q
  ext j
  cases j with
  | zero =>
    rw [coeff_X_mul_zero,coeff_C_mul]
    have hq : q.coeff 0=0 := by
      change (quadraticW0StrippedPolynomial a b ha hb 1).coeff (0:Fin 30).val=0
      rw [quadratic_w0_r1_stripped_coeff a b ha hb (0:Fin 30)]
      simp [quadratic_w0_r1_original_zero]
    rw [hq,mul_zero]
  | succ j =>
    rw [coeff_X_mul,quadratic_tape_poly_coeff,coeff_C_mul]
    by_cases hj : j<29
    · let i : Fin 29:=⟨j,hj⟩
      have hlimb (k : Fin 4) : (quadraticW0R1SmallTape k).getD j 0=quadraticW0R1SmallNumerator i k := by
        simp only [quadraticW0R1SmallTape,List.getD_eq_getElem?_getD,List.getElem?_ofFn,
          dite_eq_left hj,Option.getD_some]
        rfl
      have hq : q.coeff (j+1)=∑ k : Fin 4, (Rat.castHom K)
          (((quadraticStrippedCentreQ 1 i.succ k).1:ℚ)/((quadraticStrippedCentreQ 1 i.succ k).2:ℚ))*(a+b)^k.val :=
        quadratic_w0_r1_stripped_coeff a b ha hb i.succ
      simp only [hlimb,hq,hsmall,Fin.sum_univ_four,show (0:Fin 4).val=0 by rfl,
        show (1:Fin 4).val=1 by rfl,show (2:Fin 4).val=2 by rfl,show (3:Fin 4).val=3 by rfl,
        pow_zero,pow_one,mul_one]
      ring
    · have hlimb (k : Fin 4) : (quadraticW0R1SmallTape k).getD j 0=0 := by
        simp only [quadraticW0R1SmallTape,List.getD_eq_getElem?_getD,List.getElem?_ofFn,
          dite_eq_right hj,Option.getD_none]
      have hq : q.coeff (j+1)=0 :=
        (degree_lt_iff_coeff_zero _ 30).mp (degree_sum_fin_lt _) _
          (Nat.succ_le_succ (Nat.le_of_not_gt hj))
      simp only [hlimb,hq,Int.cast_zero,zero_mul,mul_zero,add_zero]

theorem quadratic_w0_r1_scaled_target_read (m : K[X]→+*R) (a b : K) (ha : a^2=2) (hb : b^2=3) :
    let t:=m X
    let z:=m (C (a+b))
    let d:=m (C (quadraticW0Den:K))
    let q:=quadraticW0StrippedPolynomial a b ha hb 1
    t^3*(m (C (quadraticW0R1OuterScale:K))*quadraticTapeRead t z quadraticW0R1SmallTape)=
      (16*d^13)*(t^2*m q) := by
  let f:=m.comp (C:K→+*K[X])
  let t:=m (X:K[X])
  let z:=m (C (a+b))
  let d:=f (quadraticW0Den:K)
  let q:=quadraticW0StrippedPolynomial a b ha hb 1
  have hfactor : f (quadraticW0R1OuterScale:K)*f (quadraticW0R1SmallDen:K)=16*d^13 := by
    have e:=congrArg (fun n : ℕ=>f (n:K)) quadratic_w0_r1_outer_scale_split
    simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,map_mul,map_pow,map_ofNat,d] using e
  have ht : t*quadraticTapeRead t z quadraticW0R1SmallTape=f (quadraticW0R1SmallDen:K)*m q := by
    have e:=congrArg m (quadratic_w0_r1_small_exact_read a b ha hb)
    simpa only [quadratic_tape_map,map_mul,t,z,q,f,RingHom.comp_apply] using e
  change t^3*(f (quadraticW0R1OuterScale:K)*quadraticTapeRead t z quadraticW0R1SmallTape)=
    (16*d^13)*(t^2*m q)
  calc
    _=(f (quadraticW0R1OuterScale:K)*t^2)*(t*quadraticTapeRead t z quadraticW0R1SmallTape) := by ring
    _=(f (quadraticW0R1OuterScale:K)*f (quadraticW0R1SmallDen:K))*(t^2*m q) := by rw [ht]; ring
    _=_ := by rw [hfactor]

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
