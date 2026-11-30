module

public import SDIRKSevenOriginTest
public import SDIRKSevenQuarticOriginReadReceipt
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-! # Two exact coprime origin slopes in the true quartic geometry -/
namespace RKResearch.Certified.Graded.SDIRKSeven.Border

open Polynomial
open RKResearch.Certified.MixedQuarticHits
open scoped BigOperators

noncomputable section
variable {K : Type*} [Field K]

private def evalU (z : K) : UPoly→K
  | [] => 0
  | c::p => (c:K)+z*evalU z p

private theorem evalU_add (z : K) (a b : UPoly) :
    evalU z (uadd a b)=evalU z a+evalU z b := by
  induction a generalizing b with
  | nil => simp [uadd,evalU]
  | cons c a ih =>
    cases b with
    | nil => simp [uadd,evalU]
    | cons d b => simp only [uadd,evalU,Int.cast_add,ih]; ring

private theorem evalU_scale (z : K) (k : Int) (a : UPoly) :
    evalU z (uscale k a)=(k:K)*evalU z a := by
  induction a with
  | nil => simp [uscale,evalU]
  | cons c a ih =>
    change (↑(k*c):K)+z*evalU z (uscale k a)=(k:K)*((c:K)+z*evalU z a)
    rw [Int.cast_mul,ih]
    ring

private theorem evalU_mul (z : K) (a b : UPoly) :
    evalU z (umul a b)=evalU z a*evalU z b := by
  induction a with
  | nil => simp [umul,evalU]
  | cons c a ih =>
    simp only [umul,evalU_add,evalU_scale,evalU,Int.cast_zero,zero_add,ih]
    ring

private theorem evalU_zeros (z : K) (j : Nat) (a : UPoly) :
    evalU z (List.replicate j 0++a)=z^j*evalU z a := by
  induction j with
  | zero => simp
  | succ j ih => simp [List.replicate_succ,evalU,ih,pow_succ',mul_assoc]

private theorem evalU_append_zeros (z : K) (a : UPoly) (j : Nat) :
    evalU z (a++List.replicate j 0)=evalU z a := by
  induction a with
  | nil => simpa only [List.nil_append,List.append_nil,evalU,mul_zero] using evalU_zeros z j []
  | cons c a ih => simp [evalU,ih]

private theorem evalU_pad (z : K) (a : UPoly) (n : Nat) :
    evalU z (padU n a)=evalU z a := evalU_append_zeros z a _

private def evalB (z : K) : BPoly→K[X]
  | [] => 0
  | a::p => C (evalU z a)+X*evalB z p

private theorem evalB_add (z : K) (a b : BPoly) :
    evalB z (badd a b)=evalB z a+evalB z b := by
  induction a generalizing b with
  | nil => simp [badd,evalB]
  | cons c a ih =>
    cases b with
    | nil => simp [badd,evalB]
    | cons d b => simp only [badd,evalB,evalU_add,map_add,ih]; ring

private theorem evalB_map (z k : K) (f : UPoly→UPoly) (h : ∀ a,evalU z (f a)=k*evalU z a)
    (p : BPoly) : evalB z (p.map f)=C k*evalB z p := by
  induction p with
  | nil => simp [evalB]
  | cons a p ih => simp only [List.map_cons,evalB,h,map_mul,ih]; ring

private theorem evalB_scale (z : K) (k : Int) (p : BPoly) :
    evalB z (p.map (uscale k))=C ((k:K))*evalB z p :=
  evalB_map z (k:K) _ (evalU_scale z k) p

private theorem evalB_insert (z : K) (a : UPoly) (p : BPoly) :
    evalB z (insertFactor a p)=(C (3:K)*X-C (evalU z a))*evalB z p := by
  have h (b : UPoly) : evalU z (umul (uscale (-1) a) b)= -evalU z a*evalU z b := by
    simp [evalU_mul,evalU_scale]
  rw [insertFactor,evalB_add,evalB_map z (-evalU z a) _ h]
  simp only [evalB,evalU,map_zero,zero_add,evalB_scale,map_neg,Int.cast_ofNat]
  ring

private theorem evalB_nodal (z : K) (xs : List UPoly) :
    evalB z (nodal3 xs)=
      (xs.map (fun a=> C (3:K)*X-C (evalU z a))).prod := by
  induction xs with
  | nil => simp [nodal3,evalB,evalU]
  | cons a xs ih =>
    change evalB z (insertFactor a (nodal3 xs))=(C (3:K)*X-C (evalU z a))*_
    rw [evalB_insert,ih]
    rfl

variable [CharZero K]

private theorem eval_paidU (z : K) (p : BPoly) (ws : List Int) (j : Nat)
    (hLen : p.length≤ws.length)
    (hW : ∀ (i : Nat) (hi : i<ws.length), ((ws[i]:Int):K)*((j+i+1:Nat):K)=420) :
    evalU z (payU j p ws)=420*uniformMean z ((X:K[X])^j*evalB z p) := by
  induction p generalizing ws j with
  | nil => simp [payU,evalU,evalB]
  | cons a p ih =>
    cases ws with
    | nil => simp at hLen
    | cons k ws =>
      have nk : ((j+1:Nat):K)≠0 := Nat.cast_ne_zero.mpr (by omega)
      have hk : (k:K)*((j+1:Nat):K)=420 := by
        have h := hW 0 (by simp)
        change (k:K)*((j+0+1:Nat):K)=420 at h
        simpa only [Nat.add_zero] using h
      have hTail (i : Nat) (hi : i<ws.length) :
          ((ws[i]:Int):K)*((j+1+i+1:Nat):K)=420 := by
        have h := hW (i+1) (by simp; omega)
        have e : j+(i+1)+1=j+1+i+1 := by omega
        rw [e] at h
        simpa only [List.getElem_cons_succ] using h
      have hN : p.length≤ws.length := by simpa using hLen
      have pexp : (X:K[X])^j*evalB z (a::p)=
          C (evalU z a)*X^j+X^(j+1)*evalB z p := by rw [evalB,pow_succ]; ring
      rw [payU,evalU_add,evalU_zeros,evalU_scale,ih ws (j+1) hN hTail,pexp,
        map_add,C_mul',map_smul,smul_eq_mul,uniformMean_X_pow]
      rw [show (k:K)=420/((j+1:Nat):K) from (eq_div_iff nk).mpr hk]
      ring

omit [CharZero K] in
private theorem weight420_ok (i : Nat) (hi : i<weight420.length) :
    ((weight420[i]:Int):K)*((0+i+1:Nat):K)=420 := by
  have hi7 : i<7 := hi
  have modes : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 := by omega
  rcases modes with h|h|h|h|h|h|h <;> subst i <;> norm_num [weight420]

omit [CharZero K] in
def quarticStride (second : Bool) : K := if second then 2 else 1

omit [CharZero K] in
def quarticA (second : Bool) (z : K) : K :=
  (2*z-(if second then 1 else 3))/3

omit [CharZero K] in
def quarticRear (second : Bool) (z : K) : Fin 3→K :=
  ![z-1-2*quarticStride second,z-1-quarticStride second,z-1]

omit [CharZero K] in
def quarticF (second : Bool) (z : K) : K :=
  if second then z^4-20*z^3+120*z^2-240*z+120
  else z^4-24*z^3+180*z^2-480*z+360

omit [CharZero K] in
private theorem eval_quarticF (second : Bool) (z : K) :
    evalU z (quartic (strideNat second))=quarticF second z := by
  cases second <;> norm_num [evalU,quartic,strideNat,quarticF] <;> ring

private theorem fixed_scaled (second : Bool) (z : K) :
    (fixed3 (strideNat second)).map (evalU z) =
      [(3:K),3*quarticA second z,3*quarticRear second z 0,
        3*quarticRear second z 1,3*quarticRear second z 2] := by
  cases second <;> norm_num [fixed3,strideNat,evalU,quarticA,quarticRear,quarticStride] <;> ring_nf <;> simp

omit [CharZero K] in
private theorem scaled_factor (t : K) : C (3:K)*X-C (3*t)=C (3:K)*(X-C t) := by
  rw [map_mul]
  ring

private theorem eval_nodal_tail (second : Bool) (z : K) :
    evalB z (nodal3 (fixed3 (strideNat second)).tail)=
      C ((3:K)^4)*originMask (quarticA second z) (quarticRear second z) := by
  let a := quarticA second z
  let r := quarticRear second z
  have q : ((fixed3 (strideNat second)).tail).map (evalU z) = [3*a,3*r 0,3*r 1,3*r 2] := by
    exact congrArg List.tail (fixed_scaled second z)
  rw [evalB_nodal,show List.map (fun t=>C (3:K)*X-C (evalU z t)) (fixed3 (strideNat second)).tail=
    List.map (fun t=>C (3:K)*X-C t) (List.map (evalU z) (fixed3 (strideNat second)).tail) by
      rw [List.map_map]; rfl,q]
  simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,scaled_factor,
    map_pow]
  unfold originMask
  ring

private theorem eval_v_poly (second : Bool) (z : K) :
    evalB z (slopeVPoly second)=C ((3:K)^5)*originMask (quarticA second z) (quarticRear second z) := by
  rw [slopeVPoly,evalB_scale,eval_nodal_tail]
  simp only [Int.cast_ofNat,map_pow]
  ring

private theorem eval_c_poly (second : Bool) (z : K) :
    evalB z (slopeCPoly second)=
      C ((3:K)^5)*((X-C 3)*(X-C 1)*originMask (quarticA second z) (quarticRear second z)) := by
  let tail := nodal3 (fixed3 (strideNat second)).tail
  let f := nodal3 (fixed3 (strideNat second))
  have ef : f=insertFactor [3] tail := rfl
  have fm : evalB z f =
      (C (3:K)*X-C 3)*(C ((3:K)^4)*originMask (quarticA second z) (quarticRear second z)) := by
    rw [ef,evalB_insert,eval_nodal_tail]
    simp [evalU]
  change evalB z (badd ([]::f) (f.map (uscale (-3))))=_
  rw [evalB_add,evalB_scale]
  simp only [evalB,evalU,map_zero,zero_add,fm,Int.cast_neg,Int.cast_ofNat,map_neg,map_pow,map_one]
  ring

private theorem eval_origin_slope (second : Bool) (z : K) :
    evalU z (originAffines (strideNat second)).2 =
      (420:K)*3^5*originDefect z (quarticA second z) (quarticRear second z) := by
  obtain ⟨hv,hc⟩ := slope_widths second
  rw [slope_paid_coeffs,evalU_add,evalU_scale,
    eval_paidU z _ _ 0 hv weight420_ok,eval_paidU z _ _ 0 hc weight420_ok]
  simp only [pow_zero,one_mul,eval_v_poly,eval_c_poly,C_mul',map_smul,smul_eq_mul,
    originDefect,Int.cast_neg,Int.cast_one]
  ring

/-- The slope is a unit at every exact root, by the two integer Bézout
identities transported through the exact polynomial values. No mod-prime
evaluation or compiler check occurs. -/
theorem quartic_origin_nonzero (second : Bool) (z : K) (root : quarticF second z=0) :
    originDefect z (quarticA second z) (quarticRear second z)≠0 := by
  have F : evalU z (quartic (strideNat second))=0 := (eval_quarticF second z).trans root
  have h := congrArg (evalU z) (slope_padded_division second)
  simp only [evalU_pad,evalU_add,evalU_mul,F,zero_mul,zero_add] at h
  have bez := congrArg (evalU z) (slope_padded_bezout second)
  simp only [evalU_pad,evalU_add,evalU_mul,F,mul_zero,zero_add,evalU,add_zero] at bez
  intro slope0
  rw [eval_origin_slope,slope0,mul_zero] at h
  rw [←h,mul_zero] at bez
  exact (Int.cast_ne_zero.mpr (slope_constant_ne second) : ((slopeRow second).constant:K)≠0) bez.symm

#print axioms quartic_origin_nonzero

end
end RKResearch.Certified.Graded.SDIRKSeven.Border
end
