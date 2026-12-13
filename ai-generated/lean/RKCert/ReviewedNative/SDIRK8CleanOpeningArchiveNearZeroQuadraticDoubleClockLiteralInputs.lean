module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticDoubleClockWidthSix
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

@[expose] public section

/-! The two sample inputs, in the basis 1, a, b, ab over the integers.
Only time zero, one, and two are stored in the two affine tensor
arguments. The actual time-five comparison is a separate premise. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace

open Polynomial
open RegularClock
open VerticalHistorical (I38JetModel i38JetMk i38JetMap i38JetTail i38_jet_lift_const i38_jet_lift_gen)

def quadraticDoublePairTail {R : Type*} [CommRing R] (d : R) : Fin 2 → R := ![d,0]

def quadraticDoublePair {R : Type*} [CommRing R] (d r s : R) :
    MonicCoefficientModel.Model (quadraticDoublePairTail d) :=
  MonicCoefficientModel.ofCoeffs ![r,s]

abbrev QuadraticDoubleSqrtTwo := MonicCoefficientModel.Model (quadraticDoublePairTail (2:ℤ))

abbrev QuadraticDoubleRadical :=
  MonicCoefficientModel.Model (quadraticDoublePairTail (3:QuadraticDoubleSqrtTwo))

noncomputable def quadraticDoubleModelPack (p : QuadraticDoubleZ4) : QuadraticDoubleRadical :=
  quadraticDoublePair 3 (quadraticDoublePair 2 p.r p.s) (quadraticDoublePair 2 p.t p.v)

noncomputable def quadraticDoubleModelUnpack (p : QuadraticDoubleRadical) : QuadraticDoubleZ4 :=
  let x := MonicCoefficientModel.coeff p 0
  let y := MonicCoefficientModel.coeff p 1
  ⟨MonicCoefficientModel.coeff x 0,MonicCoefficientModel.coeff x 1,
    MonicCoefficientModel.coeff y 0,MonicCoefficientModel.coeff y 1⟩

section Pair
variable {R K : Type*} [CommRing R] [CommRing K]

private theorem double_pair_coeff_zero (d r s : R) :
    MonicCoefficientModel.coeff (quadraticDoublePair d r s) 0 = r := by
  simp only [quadraticDoublePair,MonicCoefficientModel.coeff_ofCoeffs,Matrix.cons_val_zero]

private theorem double_pair_coeff_one (d r s : R) :
    MonicCoefficientModel.coeff (quadraticDoublePair d r s) 1 = s := by
  simp only [quadraticDoublePair,MonicCoefficientModel.coeff_ofCoeffs,Matrix.cons_val_one,Matrix.cons_val_zero]

private theorem double_pair_polynomial (r s : R) :
    MonicCoefficientModel.coefficientPoly (![r,s] : Fin 2 → R)=C r+C s*X := by
  simp only [MonicCoefficientModel.coefficientPoly,Fin.sum_univ_two,Matrix.cons_val_zero,
    Matrix.cons_val_one,Fin.val_zero,Fin.val_one,pow_zero,pow_one,mul_one]

theorem double_pair_root (f : R→+*K) (x : K) (d : R) (h : x^2=f d) :
    (MonicCoefficientModel.modulus (quadraticDoublePairTail d)).eval₂ f x=0 := by
  change ((X:R[X])^2-MonicCoefficientModel.coefficientPoly (![d,0] : Fin 2 → R)).eval₂ f x=0
  simp only [double_pair_polynomial,C_0,zero_mul,add_zero,eval₂_sub,eval₂_pow,eval₂_X,eval₂_C,h,sub_self]

private theorem double_pair_lift [Nontrivial R] (f : R→+*K) (x : K) (d : R)
    (root : (MonicCoefficientModel.modulus (quadraticDoublePairTail d)).eval₂ f x=0) (r s : R) :
    MonicCoefficientModel.lift f x root (quadraticDoublePair d r s)=f r+x*f s := by
  change AdjoinRoot.lift f x root (MonicCoefficientModel.denote (quadraticDoublePair d r s))=_
  rw [MonicCoefficientModel.denote_mk,AdjoinRoot.lift_mk]
  have h : MonicCoefficientModel.coeff (quadraticDoublePair d r s)=(![r,s] : Fin 2 → R) :=
    funext (MonicCoefficientModel.coeff_ofCoeffs (m:=quadraticDoublePairTail d) _)
  simp only [h,double_pair_polynomial,eval₂_add,eval₂_mul,eval₂_C,eval₂_X,mul_comm (f s) x]

end Pair

theorem quadratic_double_model_pack_unpack (p : QuadraticDoubleRadical) :
    quadraticDoubleModelPack (quadraticDoubleModelUnpack p)=p := by
  apply MonicCoefficientModel.Model.eq_fields
  rw [Fin.forall_fin_two]
  constructor
  · simp only [quadraticDoubleModelPack,double_pair_coeff_zero,quadraticDoubleModelUnpack]
    apply MonicCoefficientModel.Model.eq_fields
    rw [Fin.forall_fin_two]
    exact ⟨double_pair_coeff_zero _ _ _,double_pair_coeff_one _ _ _⟩
  · simp only [quadraticDoubleModelPack,double_pair_coeff_one,quadraticDoubleModelUnpack]
    apply MonicCoefficientModel.Model.eq_fields
    rw [Fin.forall_fin_two]
    exact ⟨double_pair_coeff_zero _ _ _,double_pair_coeff_one _ _ _⟩

section Read
variable {K : Type*} [Field K] [CharZero K]

noncomputable def quadraticDoubleSqrtTwoRead (a : K) (ha : a^2=2) : QuadraticDoubleSqrtTwo→+*K :=
  MonicCoefficientModel.lift (Int.castRingHom K) a
    (double_pair_root (Int.castRingHom K) a (2:ℤ) (by simpa only [map_ofNat] using ha))

noncomputable def quadraticDoubleModelRead (a b : K) (ha : a^2=2) (hb : b^2=3) :
    QuadraticDoubleRadical→+*K :=
  MonicCoefficientModel.lift (quadraticDoubleSqrtTwoRead a ha) b
    (double_pair_root (quadraticDoubleSqrtTwoRead a ha) b (3:QuadraticDoubleSqrtTwo)
      (by simpa only [map_ofNat] using hb))

theorem quadratic_double_model_pack_read (a b : K) (ha : a^2=2) (hb : b^2=3) (p : QuadraticDoubleZ4) :
    quadraticDoubleModelRead a b ha hb (quadraticDoubleModelPack p)=p.read a b := by
  have h₁ (r s : ℤ) : quadraticDoubleSqrtTwoRead a ha (quadraticDoublePair 2 r s)=(r:K)+a*(s:K) := by
    unfold quadraticDoubleSqrtTwoRead
    simpa only [Int.coe_castRingHom] using double_pair_lift (Int.castRingHom K) a 2 _ r s
  have h₂ (r s : QuadraticDoubleSqrtTwo) :
      quadraticDoubleModelRead a b ha hb (quadraticDoublePair 3 r s)=
        quadraticDoubleSqrtTwoRead a ha r+b*quadraticDoubleSqrtTwoRead a ha s := by
    unfold quadraticDoubleModelRead
    exact double_pair_lift (quadraticDoubleSqrtTwoRead a ha) b 3 _ r s
  simp only [quadraticDoubleModelPack,h₂,h₁,QuadraticDoubleZ4.read]

end Read

abbrev QuadraticDoubleTimeModel := I38JetModel QuadraticDoubleRadical 5

noncomputable def quadraticDoubleLiteralTime : QuadraticDoubleTimeModel :=
  MonicCoefficientModel.generator

noncomputable def quadraticDoubleLiteralConst (p : QuadraticDoubleZ4) : QuadraticDoubleTimeModel :=
  MonicCoefficientModel.constant (quadraticDoubleModelPack p)

noncomputable def quadraticDoubleLiteralArg (r s q : QuadraticDoubleZ4) : QuadraticDoubleTimeModel :=
  quadraticDoubleLiteralConst r+
    quadraticDoubleLiteralTime*(quadraticDoubleLiteralConst s+
      quadraticDoubleLiteralTime*quadraticDoubleLiteralConst q)

noncomputable def quadraticDoubleLiteralX (z : ℤ) : QuadraticDoubleTimeModel :=
  quadraticDoubleLiteralArg ⟨5,2,1,0⟩ ⟨27,0,15,0⟩ ⟨2*z,0,0,0⟩

noncomputable def quadraticDoubleLiteralY (z : ℤ) : QuadraticDoubleTimeModel :=
  quadraticDoubleLiteralArg ⟨3,3,1,1⟩ ⟨27,27,15,15⟩ ⟨2*z,2*z,0,0⟩

noncomputable def quadraticDoubleLiteralTensor (z : ℤ) : QuadraticDoubleTimeModel :=
  quadraticDoubleScaledTensor quadraticDoubleLiteralTime
    (quadraticDoubleLiteralX z) (quadraticDoubleLiteralY z) 18 SymmetricSource.coefficients

noncomputable def quadraticDoubleLiteralOutput (z : ℤ) : QuadraticDoubleZ4 :=
  quadraticDoubleModelUnpack (MonicCoefficientModel.coeff (quadraticDoubleLiteralTensor z) (5:Fin 6))

section Physical
variable {K : Type*} [Field K] [CharZero K]

theorem quadratic_double_literal_time_read (f : QuadraticDoubleRadical→+*K) :
    i38JetMap f 5 quadraticDoubleLiteralTime=i38JetMk K 5 X := by
  unfold quadraticDoubleLiteralTime i38JetMap
  exact i38_jet_lift_gen _ _ _

private theorem double_literal_const_read (a b : K) (ha : a^2=2) (hb : b^2=3) (p : QuadraticDoubleZ4) :
    i38JetMap (quadraticDoubleModelRead a b ha hb) 5 (quadraticDoubleLiteralConst p)=
      i38JetMk K 5 (C (p.read a b)) := by
  rw [quadraticDoubleLiteralConst,i38JetMap,i38_jet_lift_const]
  simp only [RingHom.comp_apply,quadratic_double_model_pack_read]

private theorem double_literal_arg_read (a b : K) (ha : a^2=2) (hb : b^2=3) (r s q : QuadraticDoubleZ4) :
    i38JetMap (quadraticDoubleModelRead a b ha hb) 5 (quadraticDoubleLiteralArg r s q)=
      i38JetMk K 5 (C (r.read a b)+X*(C (s.read a b)+X*C (q.read a b))) := by
  simp only [quadraticDoubleLiteralArg,map_add,map_mul,quadratic_double_literal_time_read,double_literal_const_read]

theorem quadratic_double_literal_x_read (a b : K) (ha : a^2=2) (hb : b^2=3) (z : ℤ) :
    i38JetMap (quadraticDoubleModelRead a b ha hb) 5 (quadraticDoubleLiteralX z)=
      i38JetMk K 5 (2*C (1+a)+quadraticDoubleSampleTwo b (z:K)) := by
  rw [quadraticDoubleLiteralX,double_literal_arg_read]
  apply congrArg (i38JetMk K 5)
  simp only [quadraticDoubleSampleTwo,QuadraticDoubleZ4.read,Int.cast_ofNat,Int.cast_zero,Int.cast_one,
    Int.cast_mul,map_add,map_mul,map_ofNat,map_zero,map_one]
  ring

theorem quadratic_double_literal_y_read (a b : K) (ha : a^2=2) (hb : b^2=3) (z : ℤ) :
    i38JetMap (quadraticDoubleModelRead a b ha hb) 5 (quadraticDoubleLiteralY z)=
      i38JetMk K 5 (C (1+a)*quadraticDoubleSampleTwo b (z:K)) := by
  rw [quadraticDoubleLiteralY,double_literal_arg_read]
  apply congrArg (i38JetMk K 5)
  simp only [quadraticDoubleSampleTwo,QuadraticDoubleZ4.read,Int.cast_ofNat,Int.cast_zero,Int.cast_one,
    Int.cast_mul,map_add,map_mul,map_ofNat,map_zero,map_one]
  ring

/-- Binding the checked integer output binds the literal stock
clock coefficient, not merely a fixture-to-fixture equality. -/
theorem quadratic_double_literal_output_read (a b : K) (ha : a^2=2) (hb : b^2=3)
    (z : ℤ) (h : QuadraticDoubleZ4) (fit : quadraticDoubleLiteralOutput z=h) :
    (2:K)^18*((archiveOppositeS (X:K[X]) (C (1+a))).eval
      (quadraticDoubleSample b (z:K))).coeff 5=h.read a b := by
  have hc : MonicCoefficientModel.coeff (quadraticDoubleLiteralTensor z) (5:Fin 6)=
      quadraticDoubleModelPack h := by
    calc
      _=quadraticDoubleModelPack (quadraticDoubleLiteralOutput z) :=
        (quadratic_double_model_pack_unpack _).symm
      _=_ := congrArg quadraticDoubleModelPack fit
  exact (quadratic_double_five_read_of_model (quadraticDoubleModelRead a b ha hb) a b (z:K)
    quadraticDoubleLiteralTime (quadraticDoubleLiteralX z) (quadraticDoubleLiteralY z)
    (quadratic_double_literal_time_read _) (quadratic_double_literal_x_read a b ha hb z)
    (quadratic_double_literal_y_read a b ha hb z) (quadraticDoubleModelPack h) hc).trans
      (quadratic_double_model_pack_read a b ha hb h)

end Physical

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
