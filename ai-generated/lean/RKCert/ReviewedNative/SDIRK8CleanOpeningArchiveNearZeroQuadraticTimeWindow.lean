module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticJetLiteral
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticI3ThreeSamples
public import RKCert.ReviewedNative.ValuationTimeJetFromCoefficients
import all RKCert.ReviewedNative.MonicCoefficientModel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-! The exact W=0 sample input in the existing two-level finite
coefficient model: four rational radical limbs and a short
nilpotent time window. No model operation over the stock tensor
or over incidence is executed by these transport theorems. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open Polynomial MonicCoefficientModel
open VerticalHistorical (I38JetModel i38JetMk i38JetMap i38_jet_lift_const i38_jet_lift_gen i38_jet_mk_of_coeff)
open scoped BigOperators

def quadraticModelTail : Fin 4→ℚ := ![-1,0,10,0]
abbrev QuadraticModel := Model (n:=3) quadraticModelTail

theorem quadratic_model_modulus :
    MonicCoefficientModel.modulus quadraticModelTail=biquadraticModulus := by
  change (X:ℚ[X])^4-(∑ i : Fin 4, C (quadraticModelTail i)*X^i.val)=biquadraticModulus
  rw [Fin.sum_univ_four]
  norm_num [quadraticModelTail, biquadraticModulus, Fin.val_ofNat]
  ring

variable {K : Type*} [Field K] [CharZero K]

noncomputable def quadraticModelRead (a b : K) (ha : a^2=2) (hb : b^2=3) :
    QuadraticModel→+*K :=
  MonicCoefficientModel.lift (Rat.castHom K) (a+b)
    (by rw [quadratic_model_modulus]; exact biquad_modulus_vanishes a b ha hb)

theorem quadratic_model_read_c (a b : K) (ha : a^2=2) (hb : b^2=3) (r : ℚ) :
    quadraticModelRead a b ha hb (MonicCoefficientModel.constant r)=Rat.castHom K r :=
  MonicCoefficientModel.lift_constant _ _ _ _

theorem quadratic_model_read_z (a b : K) (ha : a^2=2) (hb : b^2=3) :
    quadraticModelRead a b ha hb (MonicCoefficientModel.generator (m:=quadraticModelTail))=a+b :=
  MonicCoefficientModel.lift_generator _ _ _

theorem quadratic_model_read_of_coeffs (a b : K) (ha : a^2=2) (hb : b^2=3) (r : Fin 4→ℚ) :
    quadraticModelRead a b ha hb (MonicCoefficientModel.ofCoeffs r)=
      ∑ i,(Rat.castHom K) (r i)*(a+b)^i.val := by
  rw [quadraticModelRead,MonicCoefficientModel.lift,RingHom.comp_apply]
  change AdjoinRoot.lift (Rat.castHom K) (a+b) _ (MonicCoefficientModel.denote (MonicCoefficientModel.ofCoeffs r))=_
  rw [denote_mk,AdjoinRoot.lift_mk]
  simp only [coefficientPoly,coeff_ofCoeffs,eval₂_finsetSum,eval₂_mul,eval₂_C,eval₂_pow,eval₂_X]

noncomputable def quadraticModelU : QuadraticModel :=
  let z:=MonicCoefficientModel.generator (m:=quadraticModelTail)
  1+MonicCoefficientModel.constant (1/2:ℚ)*(z^3-9*z)

noncomputable def quadraticModelCentre : QuadraticModel :=
  let z:=MonicCoefficientModel.generator (m:=quadraticModelTail)
  let half : QuadraticModel:=MonicCoefficientModel.constant (1/2:ℚ)
  half*(3+half*(11*z-z^3))

theorem quadratic_model_read_u (a b : K) (ha : a^2=2) (hb : b^2=3) :
    quadraticModelRead a b ha hb quadraticModelU=1+a := by
  have h := (quadratic_coordinates_read a b ha hb).1
  simp only [quadraticModelU,map_add,map_one,map_mul,map_sub,map_pow,map_ofNat,
    quadratic_model_read_c,quadratic_model_read_z,Rat.coe_castHom,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat]
  have e : (1/2:K)*((a+b)^3-9*(a+b))=((a+b)^3-9*(a+b))/2 := by ring
  rw [e,h]

theorem quadratic_model_read_centre (a b : K) (ha : a^2=2) (hb : b^2=3) :
    quadraticModelRead a b ha hb quadraticModelCentre=(3+b)/2 := by
  have h := (quadratic_coordinates_read a b ha hb).2
  simp only [quadraticModelCentre,map_add,map_mul,map_sub,map_pow,map_ofNat,
    quadratic_model_read_c,quadratic_model_read_z,Rat.coe_castHom,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat]
  have inner : (1/2:K)*(11*(a+b)-(a+b)^3)=b := by
    calc
      _=(11*(a+b)-(a+b)^3)/2 := by ring
      _=b := h
  rw [inner]
  ring

def quadraticModelJetCoeff (i : Fin 18) : QuadraticModel :=
  MonicCoefficientModel.ofCoeffs (fun j=>((quadraticJetLimbData i j).1:ℚ)/((quadraticJetLimbData i j).2:ℚ))

theorem quadratic_model_read_jet_coeff (a b : K) (ha : a^2=2) (hb : b^2=3) (i : Fin 18) :
    quadraticModelRead a b ha hb (quadraticModelJetCoeff i)=quadraticJetCoefficient (Rat.castHom K) (a+b) i := by
  rw [quadraticModelJetCoeff,quadratic_model_read_of_coeffs,Fin.sum_univ_four]
  simp only [quadraticJetCoefficient,quadraticJetLimb,show (0:Fin 4).val=0 from rfl,
    show (1:Fin 4).val=1 from rfl,show (2:Fin 4).val=2 from rfl,
    show (3:Fin 4).val=3 from rfl,pow_zero,pow_one,mul_one,add_assoc]

private theorem quadratic_literal_jet_as_coefficient_poly (a b : K) :
    quadraticLiteralJet a b=coefficientPoly (quadraticJetCoefficient (Rat.castHom K) (a+b)) := by
  unfold quadraticLiteralJet quadraticLiteralJetOver coefficientPoly
  conv_rhs => rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero,Fin.val_succ,pow_zero,mul_one]

abbrev QuadraticWindow (n : ℕ) := I38JetModel QuadraticModel n

noncomputable def quadraticModelDiagonal (n : ℕ) : QuadraticWindow n := MonicCoefficientModel.generator

noncomputable def quadraticModelLeft (n : ℕ) : QuadraticWindow n :=
  MonicCoefficientModel.constant quadraticModelU

noncomputable def quadraticModelW0 (n : ℕ) : QuadraticWindow n :=
  MonicCoefficientModel.ofCoeffs (fun i=>if i.val=0 then quadraticModelCentre else
    if h : i.val-1<18 then quadraticModelJetCoeff ⟨i.val-1,h⟩ else 0)

theorem quadratic_model_time_read_diagonal (a b : K) (ha : a^2=2) (hb : b^2=3) (n : ℕ) :
    i38JetMap (quadraticModelRead a b ha hb) n (quadraticModelDiagonal n)=i38JetMk K n (X:K[X]) := by
  unfold quadraticModelDiagonal i38JetMap
  exact i38_jet_lift_gen _ _ _

theorem quadratic_model_time_read_left (a b : K) (ha : a^2=2) (hb : b^2=3) (n : ℕ) :
    i38JetMap (quadraticModelRead a b ha hb) n (quadraticModelLeft n)=i38JetMk K n (C (1+a)) := by
  rw [quadraticModelLeft,i38JetMap,i38_jet_lift_const]
  simp only [RingHom.comp_apply,quadratic_model_read_u]

theorem quadratic_model_time_read_W0 (a b : K) (ha : a^2=2) (hb : b^2=3) (n : ℕ) :
    i38JetMap (quadraticModelRead a b ha hb) n (quadraticModelW0 n)=
      i38JetMk K n (quadraticJetCentre b (quadraticLiteralJet a b)) := by
  let P:=quadraticJetCentre b (quadraticLiteralJet a b)
  let f:=quadraticModelRead a b ha hb
  have read (i : Fin (n+1)) : P.coeff i.val=f (MonicCoefficientModel.coeff (quadraticModelW0 n) i) := by
    by_cases h0 : i.val=0
    · simp only [P,h0,quadraticJetCentre,coeff_add,coeff_C_zero,coeff_X_mul_zero,add_zero,
        quadraticModelW0,coeff_ofCoeffs,ite_true,f,quadratic_model_read_centre]
    · have hOne : Nat.le 1 (Fin.val i) := Nat.pos_of_ne_zero h0
      have shift : ((X:K[X])*quadraticLiteralJet a b).coeff i.val=
          (quadraticLiteralJet a b).coeff (i.val-1) := by
        calc
          _ = ((X:K[X])*quadraticLiteralJet a b).coeff (i.val-1+1) :=
            congrArg _ (Nat.sub_add_cancel hOne).symm
          _ = _ := coeff_X_mul _ _
      have v : P.coeff i.val=(quadraticLiteralJet a b).coeff (i.val-1) := by
        simp only [P,quadraticJetCentre,coeff_add,coeff_C_of_ne_zero h0,zero_add,shift]
      rw [v,quadraticModelW0,coeff_ofCoeffs,ite_eq_right h0,quadratic_literal_jet_as_coefficient_poly]
      by_cases h : i.val-1<18
      · rw [dite_eq_left h]
        dsimp only [f]
        rw [quadratic_model_read_jet_coeff]
        exact coefficientPoly_coeff _ ⟨i.val-1,h⟩
      · rw [dite_eq_right h,map_zero]
        exact (degree_lt_iff_coeff_zero _ 18).mp (degree_sum_fin_lt _) _ (Nat.le_of_not_gt h)
  have r := i38_jet_mk_of_coeff (RingHom.id K) f P (quadraticModelW0 n)
    (fun i=>by simpa only [RingHom.id_apply] using read i)
  simpa only [P,f,Polynomial.map_id] using r.symm

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
