module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticDoubleClockLiteralInputs
import all RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticDoubleClockLiteralInputs
import Mathlib.Tactic.Ring

@[expose] public section

/-! The fast four signed integer operations map into the actual
nested radical model. In particular the product is the already
proved biquadratic product, not a new arithmetic implementation. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open Polynomial

namespace QuadraticDoubleZ4

def ofInt (k : ℤ) : QuadraticDoubleZ4 := ⟨k,0,0,0⟩

def add (p q : QuadraticDoubleZ4) : QuadraticDoubleZ4 :=
  ⟨p.r+q.r,p.s+q.s,p.t+q.t,p.v+q.v⟩

end QuadraticDoubleZ4

section Pair
variable {R : Type*} [CommRing R] [Nontrivial R]

private noncomputable def double_radical_coeff_hom {n : ℕ} (m : Fin (n+1) → R) :
    R→+*MonicCoefficientModel.Model m where
  toFun := MonicCoefficientModel.constant
  map_zero' := rfl
  map_one' := rfl
  map_add' r s := by
    apply MonicCoefficientModel.toAdjoinRoot_injective (m:=m)
    simp only [map_add,MonicCoefficientModel.toAdjoinRoot_constant]
  map_mul' r s := by
    apply MonicCoefficientModel.toAdjoinRoot_injective (m:=m)
    simp only [map_mul,MonicCoefficientModel.toAdjoinRoot_constant]

private theorem double_radical_pair_form (d r s : R) :
    quadraticDoublePair d r s=double_radical_coeff_hom (quadraticDoublePairTail d) r+
      MonicCoefficientModel.generator*double_radical_coeff_hom (quadraticDoublePairTail d) s := by
  let m := quadraticDoublePairTail d
  change quadraticDoublePair d r s=MonicCoefficientModel.constant (m:=m) r+
    MonicCoefficientModel.generator*MonicCoefficientModel.constant (m:=m) s
  apply MonicCoefficientModel.toAdjoinRoot_injective (m:=m)
  change MonicCoefficientModel.denote (quadraticDoublePair d r s)=
    MonicCoefficientModel.toAdjoinRoot (m:=m) (MonicCoefficientModel.constant r+
      MonicCoefficientModel.generator*MonicCoefficientModel.constant s)
  have h : MonicCoefficientModel.coeff (quadraticDoublePair d r s)=(![r,s] : Fin 2→R) :=
    funext (MonicCoefficientModel.coeff_ofCoeffs (m:=m) _)
  rw [MonicCoefficientModel.denote_mk,h,double_pair_polynomial]
  simp only [map_add,map_mul,AdjoinRoot.mk_C,AdjoinRoot.mk_X,
    MonicCoefficientModel.toAdjoinRoot_constant,MonicCoefficientModel.toAdjoinRoot_generator]
  let M := MonicCoefficientModel.modulus m
  change AdjoinRoot.of M r+AdjoinRoot.of M s*AdjoinRoot.root M=
    AdjoinRoot.of M r+AdjoinRoot.root M*AdjoinRoot.of M s
  rw [mul_comm (AdjoinRoot.of M s) (AdjoinRoot.root M)]

private theorem double_radical_pair_root (d : R) :
    (MonicCoefficientModel.generator (m:=quadraticDoublePairTail d))^2=
      double_radical_coeff_hom (quadraticDoublePairTail d) d := by
  let m := quadraticDoublePairTail d
  let M := MonicCoefficientModel.modulus m
  have eq : M=(X:R[X])^2-C d := by
    change (X:R[X])^2-MonicCoefficientModel.coefficientPoly (![d,0] : Fin 2→R)=_
    simp only [double_pair_polynomial,C_0,zero_mul,add_zero]
  have ev : ((X:R[X])^2-C d).eval₂ (AdjoinRoot.of M) (AdjoinRoot.root M)=0 := by
    rw [←eq]
    exact AdjoinRoot.eval₂_root M
  have root : (AdjoinRoot.root M)^2=AdjoinRoot.of M d := by
    simpa only [eval₂_sub,eval₂_pow,eval₂_X,eval₂_C,sub_eq_zero] using ev
  change (MonicCoefficientModel.generator (m:=m))^2=MonicCoefficientModel.constant (m:=m) d
  apply MonicCoefficientModel.toAdjoinRoot_injective (m:=m)
  rw [map_pow,MonicCoefficientModel.toAdjoinRoot_generator,MonicCoefficientModel.toAdjoinRoot_constant]
  exact root

end Pair

private noncomputable def double_radical_base : QuadraticDoubleSqrtTwo→+*QuadraticDoubleRadical :=
  double_radical_coeff_hom (quadraticDoublePairTail (3:QuadraticDoubleSqrtTwo))

private noncomputable def double_radical_a : QuadraticDoubleRadical :=
  double_radical_base (MonicCoefficientModel.generator (m:=quadraticDoublePairTail (2:ℤ)))

private noncomputable def double_radical_b : QuadraticDoubleRadical :=
  MonicCoefficientModel.generator

private theorem double_radical_a_sq : double_radical_a^2=2 := by
  have h : (MonicCoefficientModel.generator (m:=quadraticDoublePairTail (2:ℤ)))^2=
      (2:QuadraticDoubleSqrtTwo) := by
    simpa only [map_ofNat] using double_radical_pair_root (2:ℤ)
  rw [double_radical_a,←map_pow,h,map_ofNat]

private theorem double_radical_b_sq : double_radical_b^2=3 := by
  simpa only [double_radical_b,map_ofNat] using double_radical_pair_root (3:QuadraticDoubleSqrtTwo)

private theorem double_radical_pack_read (p : QuadraticDoubleZ4) :
    quadraticDoubleModelPack p=p.read double_radical_a double_radical_b := by
  have h (k : ℤ) :
      double_radical_coeff_hom (quadraticDoublePairTail (2:ℤ)) k=(k:QuadraticDoubleSqrtTwo) :=
    map_intCast _ k
  simp only [quadraticDoubleModelPack,double_radical_pair_form,h,map_add,map_mul,map_intCast,
    QuadraticDoubleZ4.read,double_radical_a,double_radical_b,double_radical_base]

theorem quadratic_double_model_unpack_pack (p : QuadraticDoubleZ4) :
    quadraticDoubleModelUnpack (quadraticDoubleModelPack p)=p := by
  cases p
  simp only [quadraticDoubleModelUnpack,quadraticDoubleModelPack,quadraticDoublePair,
    MonicCoefficientModel.coeff_ofCoeffs,Matrix.cons_val_zero,Matrix.cons_val_one]

theorem quadratic_double_pack_int (k : ℤ) :
    quadraticDoubleModelPack (QuadraticDoubleZ4.ofInt k)=(k:QuadraticDoubleRadical) := by
  simp only [double_radical_pack_read,QuadraticDoubleZ4.ofInt,QuadraticDoubleZ4.read,
    Int.cast_zero,mul_zero,add_zero]

theorem quadratic_double_pack_add (p q : QuadraticDoubleZ4) :
    quadraticDoubleModelPack (p.add q)=quadraticDoubleModelPack p+quadraticDoubleModelPack q := by
  simp only [double_radical_pack_read,QuadraticDoubleZ4.add,QuadraticDoubleZ4.read,Int.cast_add]
  ring

theorem quadratic_double_pack_scale (k : ℤ) (p : QuadraticDoubleZ4) :
    quadraticDoubleModelPack (p.scale k)=(k:QuadraticDoubleRadical)*quadraticDoubleModelPack p := by
  simp only [double_radical_pack_read,QuadraticDoubleZ4.scale,QuadraticDoubleZ4.read,Int.cast_mul]
  ring

theorem quadratic_double_pack_mul (p q : QuadraticDoubleZ4) :
    quadraticDoubleModelPack (p.mul q)=quadraticDoubleModelPack p*quadraticDoubleModelPack q := by
  simp only [double_radical_pack_read]
  exact QuadraticDoubleZ4.read_mul double_radical_a double_radical_b double_radical_a_sq double_radical_b_sq p q

theorem quadratic_double_z4_mul_integer (p : QuadraticDoubleZ4) (k : ℤ) :
    p.mul (QuadraticDoubleZ4.ofInt k)=p.scale k := by
  cases p
  simp only [QuadraticDoubleZ4.mul,QuadraticDoubleZ4.ofInt,QuadraticDoubleZ4.scale,mul_zero,zero_mul,
    add_zero,zero_add]
  congr 1 <;> exact mul_comm _ _

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
