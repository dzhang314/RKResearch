module

public import RKCert.ReviewedNative.SDIRK8FourthOccupationLocal
public import RKCert.ReviewedNative.SDIRK8Split337DiagonalSplit
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.GetD

@[expose] public section

namespace RKResearch.Certified.Graded.DepthNine.Legendre.Donor.Primitive.Occupied

open Polynomial IntegerPolyRootReplay
open RKResearch.Certified.Graded.NativePencilProjection
open RegularClock.FrontClock

local notation "val" => IntegerPolyRootReplay.eval
local instance : Fact (Nat.Prime 9437) := ⟨prime⟩

theorem pole_leading (j : Fin 3) (n : ℕ) (length : (poleData j).length≤n+1)
    (nonzero : (poleData j).getD n 0≠0) :
    (polePolynomial j).leadingCoeff=(poleData j).getD n 0 := by
  have bd : (polePolynomial j).natDegree≤n := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro m hm
    have b : (poleData j).length≤m := by omega
    change (val (poleData j) (X:ZPoly)).coeff m=0
    rw [coeff_val,List.getD_eq_default (poleData j) 0 b,Int.cast_zero]
  have c : (polePolynomial j).coeff n=(poleData j).getD n 0 := by
    exact coeff_val _ _
  have deg : (polePolynomial j).natDegree=n := natDegree_eq_of_le_of_coeff_ne_zero bd
    (by rw [c];exact nonzero)
  rw [leadingCoeff,deg,c]

private theorem linear_value (r : ℤ) :
    val [-r,1] (X:F[X])=X-C (r:F) := by
  simp only [IntegerPolyRootReplay.eval,Int.cast_one,Int.cast_neg,mul_zero,add_zero,mul_one,
    Polynomial.C_eq_intCast,sub_eq_add_neg]
  ac_rfl

private theorem factors_value (roots : List ℤ) :
    val (Split337.factorsFrom roots) (X:F[X])=(roots.map (fun r : ℤ=>X-C (r:F))).prod := by
  induction roots with
  | nil=>simp only [Split337.factorsFrom,List.foldr_nil,List.map_nil,List.prod_nil,
      IntegerPolyRootReplay.eval,Int.cast_one,mul_zero,add_zero]
  | cons r roots ih=>
    change val (IntegerPolyRootReplay.mul [-r,1] (Split337.factorsFrom roots)) (X:F[X])=_
    rw [IntegerPolyRootReplay.eval_mul,linear_value,ih,List.map_cons,List.prod_cons]

private theorem mapped_pole (j : Fin 3) :
    (polePolynomial j).map residueMap=val (poleData j) (X:F[X]) := by
  let e : ZPoly→+*F[X] := Polynomial.mapRingHom residueMap
  have h := IntegerPolyRootReplay.Kronecker.map_horner e X (poleData j)
  rw [show e (X:ZPoly)=(X:F[X]) from Polynomial.map_X _] at h
  exact h

theorem split_of_coefficients (j : Fin 3) {n : ℕ} (roots : Fin n→ℤ) (lc : ℤ)
    (check : SmallResidue.reduceCoeffs 9437 (poleData j)=
      SmallResidue.reduceCoeffs 9437 (Split337.expandFactors lc (List.ofFn roots))) :
    (polePolynomial j).map residueMap=C (lc:F)*∏k,(X-C (roots k:F)) := by
  rw [mapped_pole]
  calc
    _=val (SmallResidue.reduceCoeffs 9437 (poleData j)) X :=
      (SmallResidue.eval_coefficients 9437 charPolynomial _ _).symm
    _=val (SmallResidue.reduceCoeffs 9437 (Split337.expandFactors lc (List.ofFn roots))) X := by rw [check]
    _=val (Split337.expandFactors lc (List.ofFn roots)) X := SmallResidue.eval_coefficients 9437 charPolynomial _ _
    _=(lc:F[X])*∏k,(X-C (roots k:F)) := by
      rw [Split337.expandFactors,IntegerPolyRootReplay.eval_scale,factors_value,List.map_ofFn,List.prod_ofFn]
      simp only [Function.comp_apply]
    _=C (lc:F)*∏k,(X-C (roots k:F)) := by
      rw [show C (lc:F)=(lc:F[X]) from Polynomial.C_eq_intCast (R:=F) lc]

theorem pole_lead_live (j : Fin 3) (n : ℕ) (length : (poleData j).length≤n+1)
    (actual : ((poleData j).getD n 0:F)≠0) : residueMap (polePolynomial j).leadingCoeff≠0 := by
  have nonzero : (poleData j).getD n 0≠0 := by
    intro h
    rw [h,Int.cast_zero] at actual
    exact actual rfl
  rw [pole_leading j n length nonzero]
  exact actual

end RKResearch.Certified.Graded.DepthNine.Legendre.Donor.Primitive.Occupied
