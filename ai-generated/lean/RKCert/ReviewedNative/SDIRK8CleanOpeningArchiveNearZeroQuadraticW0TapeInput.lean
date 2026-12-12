module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticTimeCarry
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticTimeWindow
import all RKCert.ReviewedNative.MonicCoefficientModel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-! A common integer denominator for the exact checked literal
W=0 input. The tape is decoded from the canonical 72 pairs,
not from a second copy of the W=0 sample. A separate four-limb
carry can pay the whole 33-slot square. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open Polynomial MonicCoefficientModel
open IntegerPolyRootReplay (ZP)
open VerticalHistorical (i38JetMk i38_jet_mk_nil i38_jet_mk_eq_iff)

def quadraticW0Den : ℕ := 4*13^18

def quadraticCentreRational : Fin 4→ℚ := ![3/2,11/4,0,-1/4]

def quadraticW0CentreTape : Fin 4→ℤ :=
  let s:ℤ:=13^18
  ![6*s,11*s,0,-s]

def quadraticW0JetNumerator (i : Fin 18) (k : Fin 4) : ℤ :=
  let p:=quadraticJetLimbData i k
  p.1*(↑(quadraticW0Den/p.2):ℤ)

def quadraticW0Tape : QuadraticTimeTapes :=
  fun k=>quadraticW0CentreTape k::List.ofFn (fun i=>quadraticW0JetNumerator i k)

private theorem quadratic_w0_den_paid (i : Fin 18) (k : Fin 4) :
    (quadraticJetLimbData i k).2≠0 ∧ (quadraticJetLimbData i k).2∣quadraticW0Den := by
  fin_cases i <;> fin_cases k <;> decide

private theorem quadratic_w0_nominal_centre (k : Fin 4) :
    (quadraticW0CentreTape k:ℚ)=(quadraticW0Den:ℚ)*quadraticCentreRational k := by
  fin_cases k <;> norm_num [quadraticW0CentreTape,quadraticW0Den,quadraticCentreRational]

private theorem quadratic_w0_nominal_limb (i : Fin 18) (k : Fin 4) :
    (quadraticW0JetNumerator i k:ℚ)=
      (quadraticW0Den:ℚ)*(((quadraticJetLimbData i k).1:ℚ)/((quadraticJetLimbData i k).2:ℚ)) := by
  let p:=quadraticJetLimbData i k
  change ((p.1*(↑(quadraticW0Den/p.2):ℤ):ℤ):ℚ)=
    (quadraticW0Den:ℚ)*((p.1:ℚ)/(p.2:ℚ))
  have hd : (p.2:ℚ)≠0 := Nat.cast_ne_zero.mpr (quadratic_w0_den_paid i k).1
  have he : (quadraticW0Den/p.2:ℕ)*p.2=quadraticW0Den :=
    Nat.div_mul_cancel (quadratic_w0_den_paid i k).2
  have ratio : ((quadraticW0Den/p.2:ℕ):ℚ)=(quadraticW0Den:ℚ)/(p.2:ℚ) := by
    apply (eq_div_iff hd).2
    exact_mod_cast he
  rw [Int.cast_mul,Int.cast_natCast,ratio]
  ring

section General
variable {R : Type*} [CommRing R]

noncomputable def quadraticCentreInBasis (f : ℚ→+*R) (z : R) : R :=
  f (quadraticCentreRational 0)+f (quadraticCentreRational 1)*z+
    f (quadraticCentreRational 2)*z^2+f (quadraticCentreRational 3)*z^3

private theorem integer_tape_coeff (p : ZP) (i : ℕ) :
    (IntegerPolyRootReplay.eval p (X:R[X])).coeff i=(p.getD i 0:R) := by
  induction p generalizing i with
  | nil => rw [IntegerPolyRootReplay.eval,coeff_zero,List.getD_nil,Int.cast_zero]
  | cons a p ih =>
    have ca : (a:R[X])=C (a:R) := (Polynomial.C_eq_intCast (R:=R) a).symm
    cases i with
    | zero => rw [IntegerPolyRootReplay.eval,ca,coeff_add,coeff_C_zero,coeff_X_mul_zero,add_zero,List.getD_cons_zero]
    | succ j =>
      rw [IntegerPolyRootReplay.eval,ca,coeff_add,coeff_C_succ,zero_add,coeff_X_mul,List.getD_cons_succ]
      exact ih j

theorem quadratic_tape_poly_coeff (p : QuadraticTimeTapes) (z : R) (i : ℕ) :
    (quadraticTapeRead (X:R[X]) (C z) p).coeff i=
      ((p 0).getD i 0:R)+((p 1).getD i 0:R)*z+
        ((p 2).getD i 0:R)*z^2+((p 3).getD i 0:R)*z^3 := by
  simp only [quadraticTapeRead,coeff_add,← map_pow (C : R→+*R[X]),coeff_mul_C,integer_tape_coeff]

private theorem quadratic_generic_jet_coefficient_poly (f : ℚ→+*R) (z : R) :
    quadraticLiteralJetOver f z=coefficientPoly (quadraticJetCoefficient f z) := by
  unfold quadraticLiteralJetOver coefficientPoly
  conv_rhs => rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero,Fin.val_succ,pow_zero,mul_one]

private theorem get_tape_limb (i : Fin 18) (k : Fin 4) :
    (List.ofFn (fun j=>quadraticW0JetNumerator j k)).getD i.val 0=quadraticW0JetNumerator i k := by
  have h : i.val<(List.ofFn (fun j=>quadraticW0JetNumerator j k)).length := by
    simpa only [List.length_ofFn] using i.isLt
  simp only [List.getD_eq_getElem?_getD,List.getElem?_ofFn,dite_eq_left i.isLt,Option.getD_some]

/-- The numerator tape scales exactly the original input
polynomial, over every ring admitting the chosen rational map. -/
theorem quadratic_w0_tape_exact_of_basis (f : ℚ→+*R) (z : R) :
    quadraticTapeRead (X:R[X]) (C z) quadraticW0Tape=
      C (quadraticW0Den:R)*(C (quadraticCentreInBasis f z)+X*quadraticLiteralJetOver f z) := by
  have c (k : Fin 4) : (quadraticW0CentreTape k:R)=(quadraticW0Den:R)*f (quadraticCentreRational k) := by
    simpa only [map_mul,map_intCast,map_natCast] using congrArg f (quadratic_w0_nominal_centre k)
  have d (i : Fin 18) (k : Fin 4) :
      (quadraticW0JetNumerator i k:R)=(quadraticW0Den:R)*quadraticJetLimb f i k := by
    simpa only [quadraticJetLimb,map_mul,map_intCast,map_natCast] using congrArg f (quadratic_w0_nominal_limb i k)
  ext j
  rw [quadratic_tape_poly_coeff,coeff_C_mul]
  cases j with
  | zero =>
    simp only [quadraticW0Tape,List.getD_cons_zero,coeff_add,coeff_C_zero,coeff_X_mul_zero,add_zero,
      c,quadraticCentreInBasis]
    ring
  | succ j =>
    simp only [quadraticW0Tape,List.getD_cons_succ,coeff_add,coeff_C_succ,zero_add,coeff_X_mul,
      quadratic_generic_jet_coefficient_poly]
    by_cases h : j<18
    · let i : Fin 18:=⟨j,h⟩
      change _=(quadraticW0Den:R)*(coefficientPoly (quadraticJetCoefficient f z)).coeff i.val
      rw [get_tape_limb i 0,get_tape_limb i 1,get_tape_limb i 2,get_tape_limb i 3,coefficientPoly_coeff,d,d,d,d]
      simp only [quadraticJetCoefficient]
      ring
    · have zt (k : Fin 4) : (List.ofFn (fun j=>quadraticW0JetNumerator j k)).getD j 0=0 := by
        simp only [List.getD_eq_getElem?_getD,List.getElem?_ofFn,dite_eq_right h,Option.getD_none]
      have hp : (coefficientPoly (quadraticJetCoefficient f z)).coeff j=0 :=
        (degree_lt_iff_coeff_zero _ 18).mp (degree_sum_fin_lt _) _ (Nat.le_of_not_gt h)
      rw [zt 0,zt 1,zt 2,zt 3,hp]
      simp only [Int.cast_zero,zero_mul,add_zero,mul_zero]
end General

variable {K : Type*} [Field K] [CharZero K]

theorem actual_quadratic_w0_tape_exact (a b : K) (ha : a^2=2) (hb : b^2=3) :
    quadraticTapeRead (X:K[X]) (C (a+b)) quadraticW0Tape=
      C (quadraticW0Den:K)*quadraticJetCentre b (quadraticLiteralJet a b) := by
  have e := (quadratic_coordinates_read a b ha hb).2
  have c : quadraticCentreInBasis (Rat.castHom K) (a+b)=(3+b)/2 := by
    simp [quadraticCentreInBasis,quadraticCentreRational,Rat.cast_ofNat,Rat.cast_neg,Rat.cast_one]
    linear_combination (1/2:K)*e
  rw [quadratic_w0_tape_exact_of_basis (Rat.castHom K),c,quadraticJetCentre,quadraticLiteralJet]

/-- Each limb receives exactly one bounded packed comparison.
This is the whole actual W=0 V² window, not a pilot coefficient
or a time substitution into the radical quartic. -/
theorem actual_quadratic_w0_square_of_carries (a b : K) (ha : a^2=2) (hb : b^2=3)
    (base : ℕ) (remainder carry : QuadraticTimeTapes)
    (fit : ∀ i : Fin 4,quadraticTapeCarryCheck base 33 quadraticW0Tape quadraticW0Tape remainder carry i=true) :
    let v:=quadraticJetCentre b (quadraticLiteralJet a b)
    (X:K[X])^33∣C ((quadraticW0Den:K)^2)*v^2-quadraticTapeRead (X:K[X]) (C (a+b)) remainder := by
  let v:=quadraticJetCentre b (quadraticLiteralJet a b)
  let m:=i38JetMk K 32
  let t:=m (X:K[X])
  let z:=m (C (a+b))
  have h := biquad_modulus_vanishes a b ha hb
  have quartic : (a+b)^4=10*(a+b)^2-1 := by
    simp only [biquadraticModulus,eval₂_add,eval₂_sub,eval₂_mul,eval₂_pow,eval₂_X,eval₂_ofNat,eval₂_one,map_ofNat] at h
    linear_combination h
  let c := m.comp (C:K→+*K[X])
  have rel : z^4=10*z^2-1 := by
    have e:=congrArg c quartic
    simpa only [map_pow,map_mul,map_sub,map_one,map_ofNat,c,RingHom.comp_apply,z] using e
  have nil : t^33=0 := i38_jet_mk_nil (K:=K) 32
  have inp : quadraticTapeRead t z quadraticW0Tape=m (C (quadraticW0Den:K)*v) := by
    change quadraticTapeRead (m (X:K[X])) (m (C (a+b))) quadraticW0Tape=_
    rw [←quadratic_tape_map,actual_quadratic_w0_tape_exact a b ha hb]
  have e:=quadratic_tape_mul_of_carry t z base 33 quadraticW0Tape quadraticW0Tape remainder carry rel nil fit
  have rem : quadraticTapeRead t z remainder=m (quadraticTapeRead (X:K[X]) (C (a+b)) remainder) :=
    (quadratic_tape_map m (X:K[X]) (C (a+b)) remainder).symm
  rw [inp,rem,←map_mul] at e
  have square : (C (quadraticW0Den:K)*v)*(C (quadraticW0Den:K)*v)=C ((quadraticW0Den:K)^2)*v^2 := by
    rw [map_pow] <;> ring
  rw [square] at e
  exact (i38_jet_mk_eq_iff _ _).mp e

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
