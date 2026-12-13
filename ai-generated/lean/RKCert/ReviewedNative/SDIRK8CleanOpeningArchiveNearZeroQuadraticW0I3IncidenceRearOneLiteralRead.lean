module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3IncidenceRearOneRawCheck
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3IncidenceQ2HeadRead
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-! Map the paid twelve original numerator atoms to the first live rear
condition. All powers of 13 remain outside the raw four equalities. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace

open Polynomial

private theorem i3_rear_one_beta_read {R : Type*} [CommRing R] (z : R)
    (h4 : z^4=10*z^2-1) (p : Fin 4→ℤ) :
    quadraticI3ConstantRadicalRead z (quadraticI3RearOneBeta p)=
      (11*z-z^3)*quadraticI3ConstantRadicalRead z p := by
  have h5 : z^5=10*z^3-z := by
    calc
      _=z*z^4 := by ring
      _=_ := by rw [h4]; ring
  have h6 : z^6=99*z^2-10 := by
    calc
      _=z*z^5 := by ring
      _=10*z^4-z^2 := by rw [h5]; ring
      _=_ := by rw [h4]; ring
  let A : R:=p 0
  let B : R:=p 1
  let C0 : R:=p 2
  let D : R:=p 3
  change ((p 1-p 3:ℤ):R)+((11*p 0+p 2:ℤ):R)*z+
      ((p 1+11*p 3:ℤ):R)*z^2+((p 2-p 0:ℤ):R)*z^3=
    (11*z-z^3)*(A+B*z+C0*z^2+D*z^3)
  simp only [Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_ofNat]
  change (B-D)+(11*A+C0)*z+(B+11*D)*z^2+(C0-A)*z^3=_
  linear_combination -(11*D-B)*h4+C0*h5+D*h6

private theorem i3_rear_one_raw_zero {R : Type*} [CommRing R] (z : R)
    (h4 : z^4=10*z^2-1) :
    (2160+576*(11*z-z^3))*quadraticI3ConstantRadicalRead z quadraticW0I3Q0HeadRaw+
      (2+(11*z-z^3))*quadraticI3ConstantRadicalRead z quadraticW0I3RearOneRawQ-
      (18+7*(11*z-z^3))*quadraticI3ConstantRadicalRead z quadraticW0I3RearOneRawP=0 := by
  let l:=quadraticW0I3Q0HeadRaw
  let p:=quadraticW0I3RearOneRawP
  let q:=quadraticW0I3RearOneRawQ
  let w:=quadraticI3RearOneBeta
  have e (j : Fin 4) : quadraticW0I3RearOneRawSlot j=0 := by
    obtain ⟨h0,h1,h2,h3⟩:=quadratic_W0_I3_rear_one_raw_checked
    fin_cases j
    · exact h0
    · exact h1
    · exact h2
    · exact h3
  have er (j : Fin 4) : (2160:R)*(l j:R)+576*(w l j:R)+2*(q j:R)+(w q j:R)-
      (18*(p j:R)+7*(w p j:R))=0 := by
    have g:=congrArg (Int.castRingHom R) (e j)
    change Int.castRingHom R (2160*l j+576*w l j+2*q j+w q j-(18*p j+7*w p j))=
      Int.castRingHom R 0 at g
    simpa only [map_add,map_sub,map_mul,map_ofNat,map_zero,Int.coe_castRingHom] using g
  let r:=quadraticI3ConstantRadicalRead z
  change (2160+576*(11*z-z^3))*r l+(2+(11*z-z^3))*r q-(18+7*(11*z-z^3))*r p=0
  have h (v : Fin 4→ℤ) : (11*z-z^3)*r v=r (w v) := (i3_rear_one_beta_read z h4 v).symm
  rw [add_mul,mul_assoc,add_mul,add_mul,mul_assoc,h l,h q,h p]
  simp only [r,quadraticI3ConstantRadicalRead]
  linear_combination er 0+z*er 1+z^2*er 2+z^3*er 3

private theorem i3_rear_one_getD {n : ℕ} (f : Fin n→ℤ) (i : Fin n) :
    (List.ofFn f).getD i.val 0=f i := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_ofFn,dite_eq_left i.isLt,Option.getD_some]

private theorem i3_rear_one_r0_zero (j : Fin 4) :
    (quadraticW0R0SmallTape j).getD 0 0=(13:ℤ)^29*quadraticW0I3Q0HeadRaw j := by
  have h : quadraticW0R0DenExponent 0 j=1 := by fin_cases j <;> rfl
  change (List.ofFn (fun i=>quadraticW0R0SmallNumerator i j)).getD (0:Fin 30).val 0=_
  rw [i3_rear_one_getD]
  simp only [quadraticW0R0SmallNumerator,h,quadraticW0I3Q0HeadRaw,show (30:ℕ)-1=29 by rfl]
  exact mul_comm _ _

private theorem i3_rear_one_r0_one (j : Fin 4) :
    (quadraticW0R0SmallTape j).getD 1 0=(13:ℤ)^28*quadraticW0I3RearOneRawP j := by
  have h : quadraticW0R0DenExponent 1 j=(if j=3 then 1 else 2) := by fin_cases j <;> rfl
  change (List.ofFn (fun i=>quadraticW0R0SmallNumerator i j)).getD (1:Fin 30).val 0=_
  rw [i3_rear_one_getD,quadraticW0R0SmallNumerator,h,quadraticW0I3RearOneRawP]
  by_cases e : j=3
  · simp only [ite_eq_left e,show (30:ℕ)-1=29 by rfl]
    let v := (quadraticStrippedCentreQ 0 1 j).1
    change v*(13:ℤ)^29=(13:ℤ)^28*(13*v)
    rw [show (29:ℕ)=28+1 by rfl,pow_add,pow_one]
    ring
  · simp only [ite_eq_right e,show (30:ℕ)-2=28 by rfl,one_mul]
    exact mul_comm _ _

private theorem i3_rear_one_r2_one (j : Fin 4) :
    (quadraticW0R2SmallTape j).getD 1 0=(13:ℤ)^27*quadraticW0I3RearOneRawQ j := by
  have h : quadraticW0R2DenExponent 1 j=(if j=2 then 1 else 2) := by fin_cases j <;> rfl
  change (List.ofFn (fun i=>quadraticW0R2SmallNumerator i j)).getD (1:Fin 29).val 0=_
  rw [i3_rear_one_getD,quadraticW0R2SmallNumerator,h,quadraticW0I3RearOneRawQ]
  change (quadraticStrippedCentreQ 2 2 j).1*(13:ℤ)^(29-(if j=2 then 1 else 2))=_
  by_cases e : j=2
  · simp only [ite_eq_left e,show (29:ℕ)-1=28 by rfl]
    rw [show (28:ℕ)=27+1 by rfl,pow_add,pow_one]
    ring
  · simp only [ite_eq_right e,show (29:ℕ)-2=27 by rfl,one_mul]
    exact mul_comm _ _

private theorem i3_rear_one_coeff {R : Type*} [CommRing R] (z : R)
    (p : QuadraticTimeTapes) (i : ℕ) (hi : i<16) (s : ℤ) (v : Fin 4→ℤ)
    (h : ∀ j,(p j).getD i 0=s*v j) :
    (quadraticTapeRead (X:R[X]) (C z) (quadraticTapePrefix 16 p)).coeff i=
      (s:R)*quadraticI3ConstantRadicalRead z v := by
  have clip (j : Fin 4) : ((quadraticTapePrefix 16 p) j).getD i 0=(p j).getD i 0 := by
    simp only [quadraticTapePrefix,List.getD_eq_getElem?_getD,List.getElem?_take_of_lt hi]
  rw [quadratic_tape_poly_coeff]
  simp only [clip,h,Int.cast_mul,quadraticI3ConstantRadicalRead]
  ring

theorem actual_quadratic_I3_rear_one_linear {K : Type*} [Field K] [CharZero K]
    (a b : K) (ha : a^2=2) (hb : b^2=3) :
    let Q:=quadraticW0I3IncidenceOpeningQ 16 (X:K[X]) (C (a+b))
    (Q 0).coeff 0*(5-b)*(quadraticLiteralJet a b).coeff 0+
      ((1+b)/2)*((Q 2).coeff 1-(6+b)*(Q 0).coeff 1)=0 := by
  let z:=a+b
  let Q:=quadraticW0I3IncidenceOpeningQ 16 (X:K[X]) (C z)
  let l:=quadraticI3ConstantRadicalRead z quadraticW0I3Q0HeadRaw
  let p:=quadraticI3ConstantRadicalRead z quadraticW0I3RearOneRawP
  let q:=quadraticI3ConstantRadicalRead z quadraticW0I3RearOneRawQ
  have h4 : z^4=10*z^2-1 := by
    change (a+b)^4=10*(a+b)^2-1
    linear_combination (a^2+2+4*a*b+6*b^2-10)*ha+(b^2+3+4*a*b+12-10)*hb
  have bb : 11*z-z^3=2*b := by
    change 11*(a+b)-(a+b)^3=2*b
    linear_combination -(a+3*b)*ha-(3*a+b)*hb
  have h06 : (Q 0).coeff 0=(13:K)^29*l := by
    change (quadraticTapeRead (X:K[X]) (C z) (quadraticTapePrefix 16 quadraticW0R0SmallTape)).coeff 0=_
    simpa only [Int.cast_pow,Int.cast_ofNat,l] using
      (i3_rear_one_coeff z quadraticW0R0SmallTape 0 (by decide) ((13:ℤ)^29) _ i3_rear_one_r0_zero)
  have h01 : (Q 0).coeff 1=(13:K)^28*p := by
    change (quadraticTapeRead (X:K[X]) (C z) (quadraticTapePrefix 16 quadraticW0R0SmallTape)).coeff 1=_
    simpa only [Int.cast_pow,Int.cast_ofNat,p] using
      (i3_rear_one_coeff z quadraticW0R0SmallTape 1 (by decide) ((13:ℤ)^28) _ i3_rear_one_r0_one)
  have h21 : (Q 2).coeff 1=(13:K)^28*q := by
    change ((13:K[X])*quadraticTapeRead (X:K[X]) (C z)
      (quadraticTapePrefix 16 quadraticW0R2SmallTape)).coeff 1=_
    rw [coeff_ofNat_mul]
    have e : (quadraticTapeRead (X:K[X]) (C z) (quadraticTapePrefix 16 quadraticW0R2SmallTape)).coeff 1=
        (13:K)^27*q := by
      simpa only [Int.cast_pow,Int.cast_ofNat,q] using
        (i3_rear_one_coeff z quadraticW0R2SmallTape 1 (by decide) ((13:ℤ)^27) _ i3_rear_one_r2_one)
    rw [e,←mul_assoc,←pow_succ']
  have raw : (2160+576*(2*b))*l+(2+2*b)*q-(18+7*(2*b))*p=0 := by
    have e:=i3_rear_one_raw_zero z h4
    rw [bb] at e
    exact e
  have hv : (13:K)*((5-b)*((162+90*b)/13))=540+288*b := by
    calc
      _=(5-b)*(162+90*b) := by
        field_simp [show (13:K)≠0 by norm_num]
      _=_ := by linear_combination -90*hb
  have hk : ((1+b)/2)*(6+b)=(9+7*b)/2 := by linear_combination (1/2:K)*hb
  change (Q 0).coeff 0*(5-b)*(quadraticLiteralJet a b).coeff 0+
    ((1+b)/2)*((Q 2).coeff 1-(6+b)*(Q 0).coeff 1)=0
  rw [h06,h01,h21,quadratic_literal_jet_coeff_zero a b ha hb,quadraticSimpleOrdinate]
  rw [show (29:ℕ)=28+1 by rfl,pow_add,pow_one]
  calc
    _=(13:K)^28*(l*((13:K)*((5-b)*((162+90*b)/13)))+((1+b)/2)*q-
        (((1+b)/2)*(6+b))*p) := by ring
    _=0 := by
      rw [hv,hk]
      linear_combination ((13:K)^28/4)*raw

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
