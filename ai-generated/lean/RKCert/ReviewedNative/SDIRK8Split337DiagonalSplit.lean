module

public import RKCert.ReviewedNative.SDIRK8Split337FibreLift
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.GetD
import Mathlib.Tactic.NormNum.Prime

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.RegularClock.FrontClock.Split337

open IntegerPolyRootReplay Polynomial
open RKResearch.Certified.Graded.NativePencilProjection
local notation "val" => IntegerPolyRootReplay.eval
local instance : Fact (Nat.Prime 337) := ⟨by norm_num⟩

private theorem coeff_values (p : ZP) (j : ℕ) :
    (val p (X:ZPoly)).coeff j=p.getD j 0 := by
  induction p generalizing j with
  | nil=>rw [IntegerPolyRootReplay.eval,coeff_zero,List.getD_nil]
  | cons a p ih=>
    have h : (a:ZPoly)=C a := (Polynomial.C_eq_intCast (R:=ℤ) a).symm
    cases j with
    | zero=>rw [IntegerPolyRootReplay.eval,h,coeff_add,coeff_C_zero,coeff_X_mul_zero,add_zero,List.getD_cons_zero]
    | succ j=>rw [IntegerPolyRootReplay.eval,h,coeff_add,coeff_C_succ,zero_add,coeff_X_mul,List.getD_cons_succ,ih]

theorem diagonal_leading (i : Fin 6) (m : ℕ) (n : (diagonalData i).length≤m+1)
    (nz : (diagonalData i).getD m 0≠0) : (diagonalPoly i).leadingCoeff=(diagonalData i).getD m 0 := by
  have bd : (diagonalPoly i).natDegree≤m := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    have bound : (diagonalData i).length≤j := by omega
    rw [diagonalPoly,coeff_values]
    exact List.getD_eq_default (diagonalData i) 0 bound
  have coeff : (diagonalPoly i).coeff m=(diagonalData i).getD m 0 := coeff_values _ _
  have deg : (diagonalPoly i).natDegree=m := natDegree_eq_of_le_of_coeff_ne_zero bd (by rw [coeff];exact nz)
  rw [leadingCoeff,deg,coeff]

def factorsFrom (roots : List ℤ) : ZP := roots.foldr (fun r p=>IntegerPolyRootReplay.mul [-r,1] p) [1]

def expandFactors (a : ℤ) (roots : List ℤ) : ZP := IntegerPolyRootReplay.scale a (factorsFrom roots)

private theorem linear_value (r : ℤ) :
    val [-r,1] (X:ResidueField[X])=X-C (r:ResidueField) := by
  simp only [IntegerPolyRootReplay.eval,Int.cast_one,Int.cast_neg,mul_zero,add_zero,mul_one,
    Polynomial.C_eq_intCast,sub_eq_add_neg]
  ac_rfl

private theorem factors_value (roots : List ℤ) :
    val (factorsFrom roots) (X:ResidueField[X])=(roots.map (fun r : ℤ=>X-C (r:ResidueField))).prod := by
  induction roots with
  | nil=>simp only [factorsFrom,List.foldr_nil,List.map_nil,List.prod_nil,IntegerPolyRootReplay.eval,
      Int.cast_one,mul_zero,add_zero]
  | cons r roots ih=>
    change val (IntegerPolyRootReplay.mul [-r,1] (factorsFrom roots)) (X:ResidueField[X])=_
    rw [IntegerPolyRootReplay.eval_mul,linear_value,ih,List.map_cons,List.prod_cons]

private theorem diagonal_mapped (i : Fin 6) :
    (diagonalPoly i).map residueMap=val (diagonalData i) (X:ResidueField[X]) := by
  let φ : ZPoly→+*ResidueField[X] := Polynomial.mapRingHom residueMap
  have hx : φ (X:ZPoly)=(X:ResidueField[X]) := Polynomial.map_X _
  have h := IntegerPolyRootReplay.Kronecker.map_horner φ X (diagonalData i)
  rw [hx] at h
  exact h

/-- An error in the residue roots, their multiplicities, or the scale would
fail the small coefficient comparison. No claim about real splitting. -/
theorem modular_split (i : Fin 6) {n : ℕ} (r : Fin n→ℤ) (a : ℤ)
    (check : SmallResidue.reduceCoeffs 337 (diagonalData i)=
        SmallResidue.reduceCoeffs 337 (expandFactors a (List.ofFn r))) :
    (diagonalPoly i).map residueMap=C (a:ResidueField)*∏j,(X-C (r j:ResidueField)) := by
  have h337 : (337:ResidueField)=0 := by decide
  have c337 : ((337:ℤ):ResidueField[X])=0 := by
    calc
      _=C (337:ResidueField) := (Polynomial.C_eq_intCast (R:=ResidueField) 337).symm
      _=0 := by rw [h337,map_zero]
  rw [diagonal_mapped]
  calc
    _=val (SmallResidue.reduceCoeffs 337 (diagonalData i)) X :=
      (SmallResidue.eval_coefficients 337 c337 _ _).symm
    _=val (SmallResidue.reduceCoeffs 337 (expandFactors a (List.ofFn r))) X := by rw [check]
    _=val (expandFactors a (List.ofFn r)) X := SmallResidue.eval_coefficients 337 c337 _ _
    _=(a:ResidueField[X])*∏j,(X-C (r j:ResidueField)) := by
      rw [expandFactors,IntegerPolyRootReplay.eval_scale,factors_value,List.map_ofFn,List.prod_ofFn]
      simp only [Function.comp_apply]
    _=C (a:ResidueField)*∏j,(X-C (r j:ResidueField)) := by
      rw [show C (a:ResidueField)=(a:ResidueField[X]) from Polynomial.C_eq_intCast (R:=ResidueField) a]

end RKResearch.Certified.Graded.DepthNine.RegularClock.FrontClock.Split337
