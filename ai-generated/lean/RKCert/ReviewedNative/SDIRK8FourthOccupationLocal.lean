module

public import RKCert.ReviewedNative.SDIRK8FourthOccupationPolynomials
public import RKCert.ReviewedNative.SmallIntegerRootResidue
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.List.GetD
import Mathlib.Tactic.NormNum.Prime

@[expose] public section

namespace RKResearch.Certified.Graded.DepthNine.Legendre.Donor.Primitive.Occupied

open Polynomial IntegerPolyRootReplay
open RKResearch.Certified.Graded.NativePencilProjection
open RegularClock RegularClock.FrontClock

local notation "val" => IntegerPolyRootReplay.eval

abbrev F := ZMod 9437

theorem prime : Nat.Prime 9437 := by norm_num
local instance : Fact (Nat.Prime 9437) := ⟨prime⟩

abbrev residueMap : ℤ→+*F := Int.castRingHom _
abbrev sectionAt (u : ℤ) : ZPoly→+*F := eval₂RingHom residueMap (u:F)

structure SectionData where
  opening : ℤ
  lc : ℤ
  opener : ZP
  inverse : ZP

def small (d : SectionData) := SmallResidue.compute 9437 d.opener 7

def invExpr (d : SectionData) (rev : Bool) (j : Fin 3) : Packing.Expr :=
  .times (.atom d.inverse) (specialize d.opening (clockC rev j))

theorem inverse_at_root (d : SectionData) (rev : Bool) (j : Fin 3)
    (ok : small d (invExpr d rev j)=[1]) {K : Type*} [Field K]
    (char : ((9437:ℤ):K)=0) (g : K) (root : val d.opener g=0) :
    val d.inverse g*rawFourthClockRow rev g (d.opening:K) (d.opening:K)
      (1+(j.val:K)*(d.opening:K))=1 := by
  have eq := SmallResidue.correct 9437 char root 7 (invExpr d rev j)
  change val (small d (invExpr d rev j)) g=_ at eq
  rw [ok] at eq
  simpa only [invExpr,Packing.read,specialize_value,clockC_value,IntegerPolyRootReplay.eval,
    Int.cast_one,mul_zero,add_zero] using eq.symm

theorem local_clock_coprime (d : SectionData) (rev : Bool) (j : Fin 3)
    (ok : small d (invExpr d rev j)=[1]) :
    IsCoprime (val d.opener (X:F[X])) ((clockPolynomial rev j).map (sectionAt d.opening)) := by
  let E := AlgebraicClosure F
  apply (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed (k := F) (K := E) _ _).mpr
  intro g
  by_cases h : aeval g (val d.opener (X:F[X]))=0
  · right
    let e := Polynomial.eval₂RingHom (algebraMap F E) g
    have hx : e (X:F[X])=g := Polynomial.eval₂_X _ _
    have hc : e (C (d.opening:F))=(d.opening:E) := by
      change (C (d.opening:F)).eval₂ (algebraMap F E) g=_
      rw [Polynomial.eval₂_C,map_intCast]
    have h₀ : e (val d.opener (X:F[X]))=0 := h
    rw [IntegerPolyRootReplay.Kronecker.map_horner,hx] at h₀
    have c : ((9437:ℤ):F)=0 := by decide
    have c' := congrArg (algebraMap F E) c
    rw [map_intCast,map_zero] at c'
    have he : sectionAt d.opening (X:ZPoly)=(d.opening:F) := Polynomial.eval₂_X _ _
    change e ((clockPolynomial rev j).map (sectionAt d.opening))≠0
    rw [map_clockPolynomial,he,map_rawFourthClockRow,hx,hc,map_add,map_mul,map_one,map_natCast,hc]
    intro bad
    have v := inverse_at_root d rev j ok c' g h₀
    rw [bad,mul_zero] at v
    exact zero_ne_one v
  · exact Or.inl h

def exactSection (u : ℤ) : ZP := transposeData.map (val · u)

private theorem hornerC {R : Type*} [CommRing R] (p : ZP) :
    KroneckerSource.horner (X:R[X]) (p.map (fun a : ℤ=>C (a:R)))=val p (X:R[X]) := by
  have castc (a : ℤ) : C (a:R)=(a:R[X]) := Polynomial.C_eq_intCast a
  induction p with
  | nil=>rfl
  | cons a p ih=>
    rw [List.map_cons,KroneckerSource.horner,ih]
    simp only [IntegerPolyRootReplay.eval,castc]

theorem carrier_specializes (u : ℤ) :
    carrierPolynomial.map (sectionAt u)=val (exactSection u) (X:F[X]) := by
  have hx : sectionAt u X=(u:F) := Polynomial.eval₂_X _ _
  have ha (p : ZP) : ((val p u:ℤ):F)=val p (u:F) := by
    simpa only [residueMap,Int.coe_castRingHom] using IntegerPolyRootReplay.Kronecker.map_horner residueMap u p
  rw [carrierPolynomial,Split337.polynomial_map,hx,←hornerC]
  simp only [exactSection,List.map_map,Function.comp_def,ha]

theorem coeff_val {R : Type*} [CommRing R] (p : ZP) (n : ℕ) :
    (val p (X:R[X])).coeff n=(p.getD n 0:R) := by
  induction p generalizing n with
  | nil=>rw [IntegerPolyRootReplay.eval,coeff_zero,List.getD_nil,Int.cast_zero]
  | cons a p ih=>
    have ca : (a:R[X])=C (a:R) := (Polynomial.C_eq_intCast (R:=R) a).symm
    cases n with
    | zero=>rw [IntegerPolyRootReplay.eval,ca,coeff_add,coeff_C_zero,coeff_X_mul_zero,add_zero,List.getD_cons_zero]
    | succ j=>
      rw [IntegerPolyRootReplay.eval,ca,coeff_add,coeff_C_succ,zero_add,coeff_X_mul,List.getD_cons_succ]
      exact ih j

theorem charPolynomial : ((9437:ℤ):F[X])=0 := by
  have h : ((9437:ℤ):F)=0 := by decide
  calc
    _=C ((9437:ℤ):F) := (Polynomial.C_eq_intCast (R:=F) 9437).symm
    _=0 := by rw [h,map_zero]

theorem carrier_scaled (d : SectionData)
    (check : SmallResidue.reduceCoeffs 9437 (exactSection d.opening)=
      SmallResidue.reduceCoeffs 9437 (IntegerPolyRootReplay.scale d.lc d.opener)) :
    carrierPolynomial.map (sectionAt d.opening)=C (d.lc:F)*val d.opener X := by
  rw [carrier_specializes]
  calc
    _=val (SmallResidue.reduceCoeffs 9437 (exactSection d.opening)) X :=
      (SmallResidue.eval_coefficients 9437 charPolynomial _ _).symm
    _=val (SmallResidue.reduceCoeffs 9437 (IntegerPolyRootReplay.scale d.lc d.opener)) X := by rw [check]
    _=val (IntegerPolyRootReplay.scale d.lc d.opener) X := SmallResidue.eval_coefficients 9437 charPolynomial _ _
    _=C (d.lc:F)*val d.opener X := by rw [IntegerPolyRootReplay.eval_scale,Polynomial.C_eq_intCast]

theorem section_checked (d : SectionData) (rev : Bool) (j : Fin 3)
    (check : SmallResidue.reduceCoeffs 9437 (exactSection d.opening)=
      SmallResidue.reduceCoeffs 9437 (IntegerPolyRootReplay.scale d.lc d.opener))
    (lc : (d.lc:F)≠0) (monic : d.opener.getD 7 0=1)
    (ok : small d (invExpr d rev j)=[1]) :
    (carrierPolynomial.map (sectionAt d.opening)).coeff 7≠0 ∧
      IsCoprime (carrierPolynomial.map (sectionAt d.opening))
        ((clockPolynomial rev j).map (sectionAt d.opening)) := by
  rw [carrier_scaled d check]
  constructor
  · rw [Polynomial.coeff_C_mul,coeff_val,monic,Int.cast_one,mul_one]
    exact lc
  · exact (isCoprime_mul_unit_left_left (Polynomial.isUnit_C.mpr lc.isUnit) _ _).mpr
      (local_clock_coprime d rev j ok)

end RKResearch.Certified.Graded.DepthNine.Legendre.Donor.Primitive.Occupied
