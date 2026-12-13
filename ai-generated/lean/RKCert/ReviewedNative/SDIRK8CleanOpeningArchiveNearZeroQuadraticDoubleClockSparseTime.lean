module

public import RKCert.ReviewedNative.ValuationMonicTimeJetModel
public import RKCert.ReviewedNative.IntegerKroneckerCircuit
import Mathlib.Tactic.Ring

@[expose] public section

/-! Coefficient rules for the sparse time arguments of the clock.
The proof uses the original short quotient, not reduction of its
nested finite-model multiplication. This file has no closed check. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace

open Polynomial
open IntegerPolyRootReplay (ZP)
open VerticalHistorical (I38JetModel i38JetTail i38JetMk i38JetMap i38JetPoly i38_jet_lift_const
  i38_jet_lift_gen i38_jet_map_read i38_jet_map_coeff i38_jet_poly_coeff)

section Model
variable {R : Type*} [CommRing R] [Nontrivial R] {n : ℕ} {m : Fin (n+1) → R}

theorem quadratic_double_model_coeff_add (p q : MonicCoefficientModel.Model m) (j : Fin (n+1)) :
    MonicCoefficientModel.coeff (p+q) j =
      MonicCoefficientModel.coeff p j+MonicCoefficientModel.coeff q j := by
  change MonicCoefficientModel.coeff (MonicCoefficientModel.plus p q) j=_
  simp only [MonicCoefficientModel.plus,MonicCoefficientModel.coeff_ofCoeffs]

theorem quadratic_double_model_coeff_int_mul (k : ℤ) (p : MonicCoefficientModel.Model m) (j : Fin (n+1)) :
    MonicCoefficientModel.coeff ((k:MonicCoefficientModel.Model m)*p) j =
      (k:R)*MonicCoefficientModel.coeff p j := by
  calc
    _=MonicCoefficientModel.coeff (k • p) j :=
      congrArg (fun q : MonicCoefficientModel.Model m => MonicCoefficientModel.coeff q j)
        (zsmul_eq_mul p k).symm
    _=_ := by
      change MonicCoefficientModel.coeff (MonicCoefficientModel.scale (k:R) p) j=_
      simp only [MonicCoefficientModel.scale,MonicCoefficientModel.coeff_ofCoeffs]

end Model

section Time
variable {R : Type*} [CommRing R] [Nontrivial R]

noncomputable def quadraticDoubleSparseTime (n : ℕ) (r s t : R) : I38JetModel R n :=
  let x : I38JetModel R n := MonicCoefficientModel.generator
  MonicCoefficientModel.constant r+x*(MonicCoefficientModel.constant s+x*MonicCoefficientModel.constant t)

private theorem double_sparse_time_gen (n : ℕ) :
    i38JetMap (RingHom.id R) n (MonicCoefficientModel.generator (m:=i38JetTail R n))=i38JetMk R n X := by
  unfold i38JetMap
  exact i38_jet_lift_gen _ _ _

private theorem double_sparse_time_const (n : ℕ) (r : R) :
    i38JetMap (RingHom.id R) n (MonicCoefficientModel.constant r)=i38JetMk R n (C r) := by
  simp only [i38JetMap,i38_jet_lift_const,RingHom.comp_apply,RingHom.id_apply]

private theorem double_sparse_time_map (n : ℕ) (r s t : R) :
    i38JetMap (RingHom.id R) n (quadraticDoubleSparseTime n r s t)=
      i38JetMk R n (C r+X*(C s+X*C t)) := by
  simp only [quadraticDoubleSparseTime,map_add,map_mul,double_sparse_time_gen,double_sparse_time_const]

/-- Only the three indicated time slots can contribute. Slots
below the time shift are literally absent, not cancelled. -/
theorem quadratic_double_sparse_time_mul_coeff (n : ℕ) (r s t : R) (q : I38JetModel R n)
    (j : Fin (n+1)) :
    MonicCoefficientModel.coeff (quadraticDoubleSparseTime n r s t*q) j=
      r*MonicCoefficientModel.coeff q j+
      (if 1≤j.val then s*MonicCoefficientModel.coeff q
        ⟨j.val-1,(Nat.sub_le _ _).trans_lt j.isLt⟩ else 0)+
      (if 2≤j.val then t*MonicCoefficientModel.coeff q
        ⟨j.val-2,(Nat.sub_le _ _).trans_lt j.isLt⟩ else 0) := by
  let p := i38JetPoly (RingHom.id R) q
  let P : R[X] := (C r+X*(C s+X*C t))*p
  have readQ : i38JetMap (RingHom.id R) n q=i38JetMk R n p := i38_jet_map_read _ _ _
  have mapP : i38JetMk R n P=i38JetMap (RingHom.id R) n (quadraticDoubleSparseTime n r s t*q) := by
    dsimp only [P]
    simp only [map_mul,double_sparse_time_map,readQ]
  have h := i38_jet_map_coeff (RingHom.id R) n P _ mapP j
  change P.coeff j.val=MonicCoefficientModel.coeff (quadraticDoubleSparseTime n r s t*q) j at h
  have eq : P=C r*p+X^1*(C s*p)+X^2*(C t*p) := by
    dsimp only [P]
    simp only [pow_one]
    ring
  have read (i : Fin (n+1)) : p.coeff i.val=MonicCoefficientModel.coeff q i := by
    simpa only [RingHom.id_apply] using i38_jet_poly_coeff (RingHom.id R) q i
  have h₁ : p.coeff (j.val-1)=MonicCoefficientModel.coeff q ⟨j.val-1,(Nat.sub_le _ _).trans_lt j.isLt⟩ :=
    read ⟨j.val-1,(Nat.sub_le _ _).trans_lt j.isLt⟩
  have h₂ : p.coeff (j.val-2)=MonicCoefficientModel.coeff q ⟨j.val-2,(Nat.sub_le _ _).trans_lt j.isLt⟩ :=
    read ⟨j.val-2,(Nat.sub_le _ _).trans_lt j.isLt⟩
  simp only [eq,coeff_add,coeff_X_pow_mul',coeff_C_mul,read j,h₁,h₂] at h
  exact h.symm

omit [Nontrivial R] in
private theorem double_sparse_polynomial_atom_coeff (p : ZP) (j : ℕ) :
    (IntegerPolyRootReplay.eval p (X:R[X])).coeff j=(p.getD j 0:R) := by
  induction p generalizing j with
  | nil => rw [IntegerPolyRootReplay.eval,coeff_zero,List.getD_nil,Int.cast_zero]
  | cons a p ih =>
    have ca : (a:R[X])=C (a:R) := (Polynomial.C_eq_intCast (R:=R) a).symm
    cases j with
    | zero =>
      rw [IntegerPolyRootReplay.eval,ca,coeff_add,coeff_C_zero,coeff_X_mul_zero,add_zero,List.getD_cons_zero]
    | succ j =>
      rw [IntegerPolyRootReplay.eval,ca,coeff_add,coeff_C_succ,zero_add,coeff_X_mul,List.getD_cons_succ]
      exact ih j

theorem quadratic_double_time_atom_coeff (n : ℕ) (p : ZP) (j : Fin (n+1)) :
    MonicCoefficientModel.coeff
      (IntegerPolyRootReplay.eval p (MonicCoefficientModel.generator (m:=i38JetTail R n))) j=(p.getD j.val 0:R) := by
  let P := IntegerPolyRootReplay.eval p (X:R[X])
  let q := IntegerPolyRootReplay.eval p (MonicCoefficientModel.generator (m:=i38JetTail R n))
  have e : i38JetMk R n P=i38JetMap (RingHom.id R) n q := by
    simp only [P,q,IntegerPolyRootReplay.Kronecker.map_horner,double_sparse_time_gen]
  have h := i38_jet_map_coeff (RingHom.id R) n P q e j
  change (IntegerPolyRootReplay.eval p (X:R[X])).coeff j.val=MonicCoefficientModel.coeff q j at h
  rw [double_sparse_polynomial_atom_coeff] at h
  exact h.symm

theorem quadratic_double_time_atom_prefix_coeff (n : ℕ) (p : ZP) (j : Fin (n+1)) :
    MonicCoefficientModel.coeff
      (IntegerPolyRootReplay.eval (p.take (n+1)) (MonicCoefficientModel.generator (m:=i38JetTail R n))) j=
      (p.getD j.val 0:R) := by
  simp only [quadratic_double_time_atom_coeff,List.getD_eq_getElem?_getD,List.getElem?_take_of_lt j.isLt]

end Time

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
