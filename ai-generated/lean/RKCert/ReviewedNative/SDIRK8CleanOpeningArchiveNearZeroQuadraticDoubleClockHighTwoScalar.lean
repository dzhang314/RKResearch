module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticDoubleClockLiteralStages
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticDoubleClockSparseTime
import Lean.Elab.Tactic.Omega

@[expose] public section

/-! The selected actual high-two projection is a signed read
of five original atom slots. This deliberately replaces the
failed nested-model decision; no closed decision is made here. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open IntegerPolyRootReplay (ZP)

private theorem double_high_r_add (p q : QuadraticDoubleRadical) :
    (quadraticDoubleModelUnpack (p+q)).r=(quadraticDoubleModelUnpack p).r+(quadraticDoubleModelUnpack q).r := by
  simp only [quadraticDoubleModelUnpack,quadratic_double_model_coeff_add]

private theorem double_high_r_int_mul (p : QuadraticDoubleRadical) (k : ℤ) :
    (quadraticDoubleModelUnpack (p*(k:QuadraticDoubleRadical))).r=(quadraticDoubleModelUnpack p).r*k := by
  rw [mul_comm p (k:QuadraticDoubleRadical)]
  simp only [quadraticDoubleModelUnpack,quadratic_double_model_coeff_int_mul,Int.cast_id,mul_comm k]

private theorem double_high_r_pack (p : QuadraticDoubleZ4) :
    (quadraticDoubleModelUnpack (quadraticDoubleModelPack p)).r=p.r := by
  simp only [quadraticDoubleModelUnpack,quadraticDoubleModelPack,quadraticDoublePair,
    MonicCoefficientModel.coeff_ofCoeffs,Matrix.cons_val_zero]

private theorem double_high_five_atom_two (p : ZP) :
    (quadraticDoubleModelUnpack (MonicCoefficientModel.coeff
      (2*IntegerPolyRootReplay.eval (p.take 6) quadraticDoubleLiteralTime) (5:Fin 6))).r=
      2*p.getD 5 0 := by
  let q := IntegerPolyRootReplay.eval (p.take 6) quadraticDoubleLiteralTime
  have h : MonicCoefficientModel.coeff ((2:QuadraticDoubleTimeModel)*q) (5:Fin 6)=
      (2:QuadraticDoubleRadical)*MonicCoefficientModel.coeff q (5:Fin 6) := by
    simpa only [Int.cast_ofNat] using quadratic_double_model_coeff_int_mul (2:ℤ) q (5:Fin 6)
  have v : MonicCoefficientModel.coeff q (5:Fin 6)=(p.getD 5 0:QuadraticDoubleRadical) :=
    quadratic_double_time_atom_prefix_coeff 5 p (5:Fin 6)
  have w : (quadraticDoubleModelUnpack (2:QuadraticDoubleRadical)).r=2 := rfl
  change (quadraticDoubleModelUnpack (MonicCoefficientModel.coeff ((2:QuadraticDoubleTimeModel)*q) (5:Fin 6))).r=_
  rw [h,v,double_high_r_int_mul,w]

private theorem double_high_five_sparse_atom (r s t : QuadraticDoubleZ4) (p : ZP) :
    (quadraticDoubleModelUnpack (MonicCoefficientModel.coeff
      (quadraticDoubleSparseTime 5 (quadraticDoubleModelPack r) (quadraticDoubleModelPack s)
        (quadraticDoubleModelPack t)*IntegerPolyRootReplay.eval (p.take 6) quadraticDoubleLiteralTime)
      (5:Fin 6))).r=
        r.r*p.getD 5 0+s.r*p.getD 4 0+t.r*p.getD 3 0 := by
  let q := IntegerPolyRootReplay.eval (p.take 6) quadraticDoubleLiteralTime
  let P := quadraticDoubleSparseTime 5 (quadraticDoubleModelPack r) (quadraticDoubleModelPack s)
    (quadraticDoubleModelPack t)*q
  have h := quadratic_double_sparse_time_mul_coeff 5 (quadraticDoubleModelPack r) (quadraticDoubleModelPack s)
    (quadraticDoubleModelPack t) q (5:Fin 6)
  have i₁ : 1≤(5:Fin 6).val := by change (1:ℕ)≤5; omega
  have i₂ : 2≤(5:Fin 6).val := by change (2:ℕ)≤5; omega
  rw [if_pos i₁,if_pos i₂] at h
  change MonicCoefficientModel.coeff P (5:Fin 6)=
    quadraticDoubleModelPack r*MonicCoefficientModel.coeff q (5:Fin 6)+
    quadraticDoubleModelPack s*MonicCoefficientModel.coeff q (4:Fin 6)+
    quadraticDoubleModelPack t*MonicCoefficientModel.coeff q (3:Fin 6) at h
  have q₅ : MonicCoefficientModel.coeff q (5:Fin 6)=(p.getD 5 0:QuadraticDoubleRadical) :=
    quadratic_double_time_atom_prefix_coeff 5 p (5:Fin 6)
  have q₄ : MonicCoefficientModel.coeff q (4:Fin 6)=(p.getD 4 0:QuadraticDoubleRadical) :=
    quadratic_double_time_atom_prefix_coeff 5 p (4:Fin 6)
  have q₃ : MonicCoefficientModel.coeff q (3:Fin 6)=(p.getD 3 0:QuadraticDoubleRadical) :=
    quadratic_double_time_atom_prefix_coeff 5 p (3:Fin 6)
  change (quadraticDoubleModelUnpack (MonicCoefficientModel.coeff P (5:Fin 6))).r=_
  rw [h,q₅,q₄,q₃]
  simp only [double_high_r_add,double_high_r_int_mul,double_high_r_pack]

def quadraticDoubleHighTwoSignedFive : ℤ :=
  2*quadraticDoubleHigh17First.getD 5 0+
  5*quadraticDoubleHigh17Second.getD 5 0+27*quadraticDoubleHigh17Second.getD 4 0+
  3*quadraticDoubleHigh18.getD 5 0+27*quadraticDoubleHigh18.getD 4 0

/-- At z=0 and time five, the radical coefficient of 1 of
the actual suffix on canonical bands 17 and 18. -/
theorem quadratic_double_literal_high_two_scalar :
    (quadraticDoubleModelUnpack
      (MonicCoefficientModel.coeff (quadraticDoubleLiteralHighTwo 0) (5:Fin 6))).r=
      quadraticDoubleHighTwoSignedFive := by
  have x : quadraticDoubleLiteralX 0=
      quadraticDoubleSparseTime 5 (quadraticDoubleModelPack ⟨5,2,1,0⟩)
        (quadraticDoubleModelPack ⟨27,0,15,0⟩) (quadraticDoubleModelPack ⟨2*0,0,0,0⟩) := rfl
  have y : quadraticDoubleLiteralY 0=
      quadraticDoubleSparseTime 5 (quadraticDoubleModelPack ⟨3,3,1,1⟩)
        (quadraticDoubleModelPack ⟨27,27,15,15⟩) (quadraticDoubleModelPack ⟨2*0,2*0,0,0⟩) := rfl
  rw [quadratic_double_literal_high_two_exact,x,y]
  simp only [quadratic_double_model_coeff_add,double_high_r_add,double_high_five_atom_two,
    double_high_five_sparse_atom,quadraticDoubleHighTwoSignedFive,mul_zero,zero_mul,add_zero,add_assoc]

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
