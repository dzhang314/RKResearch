module

public import RKCert.ReviewedNative.SDIRK8Split337Fibre
public import RKCert.ReviewedNative.SDIRK8Split337PolynomialData
public import RKCert.ReviewedNative.SplitFibreProjection
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.NormNum.Prime

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.RegularClock.FrontClock.Split337

open Polynomial IntegerPolyRootReplay
open RKResearch.Certified.Graded.NativePencilProjection

local instance : Fact (Nat.Prime 337) := ⟨by norm_num⟩
local notation "val" => IntegerPolyRootReplay.eval

abbrev residueMap : ℤ→+*ResidueField := Int.castRingHom _
abbrev residueAt (z : ℤ) : ZPoly→+*ResidueField := eval₂RingHom residueMap (z:ResidueField)

def exactSection (i : Fin 6) (z : ℤ) : ZP := (openingData i).map (fun a=>val a z)

private theorem hornerC {R : Type*} [CommRing R] (p : ZP) :
    KroneckerSource.horner (X:R[X]) (p.map (fun a : ℤ=>C (a:R)))=val p (X:R[X]) := by
  have castc (a : ℤ) : C (a:R)=(a:R[X]) := Polynomial.C_eq_intCast a
  induction p with
  | nil=>rfl
  | cons a p ih=>
    rw [List.map_cons,KroneckerSource.horner,ih]
    simp only [IntegerPolyRootReplay.eval,castc]

theorem opening_specializes (i : Fin 6) (z : ℤ) :
    (openingPoly i).map (residueAt z)=val (exactSection i z) (X:ResidueField[X]) := by
  have hx : residueAt z X=(z:ResidueField) := Polynomial.eval₂_X _ _
  have ha (a : ZP) : ((val a z:ℤ):ResidueField)=val a (z:ResidueField) := by
    simpa only [residueMap,Int.coe_castRingHom] using IntegerPolyRootReplay.Kronecker.map_horner residueMap z a
  rw [openingPoly,polynomial_map,hx,←hornerC]
  simp only [exactSection,List.map_map,Function.comp_def,ha]

private theorem coeff_eval {R : Type*} [CommRing R] (p : ZP) (i : ℕ) :
    (val p (X:R[X])).coeff i=(p.getD i 0:R) := by
  induction p generalizing i with
  | nil=>rw [IntegerPolyRootReplay.eval,coeff_zero,List.getD_nil,Int.cast_zero]
  | cons a p ih=>
    have ca : (a:R[X])=C (a:R) := (Polynomial.C_eq_intCast (R:=R) a).symm
    cases i with
    | zero=>rw [IntegerPolyRootReplay.eval,ca,coeff_add,coeff_C_zero,coeff_X_mul_zero,add_zero,List.getD_cons_zero]
    | succ j=>
      rw [IntegerPolyRootReplay.eval,ca,coeff_add,coeff_C_succ,zero_add,coeff_X_mul,List.getD_cons_succ]
      exact ih j

private theorem charPolynomial : ((337:ℤ):ResidueField[X])=0 := by
  have h : (337:ResidueField)=0 := by decide
  calc
    _=C (337:ResidueField) := (Polynomial.C_eq_intCast (R:=ResidueField) 337).symm
    _=0 := by rw [h,map_zero]

theorem opening_scaled (i : Fin 6) (d : FibreData) (s : ℤ)
    (checked : SmallResidue.reduceCoeffs 337 (exactSection i d.diagonal)=
      SmallResidue.reduceCoeffs 337 (IntegerPolyRootReplay.scale s d.opener)) :
    (openingPoly i).map (residueAt d.diagonal)=C (s:ResidueField)*val d.opener X := by
  rw [opening_specializes]
  calc
    _=val (SmallResidue.reduceCoeffs 337 (exactSection i d.diagonal)) X :=
      (SmallResidue.eval_coefficients 337 charPolynomial _ _).symm
    _=val (SmallResidue.reduceCoeffs 337 (IntegerPolyRootReplay.scale s d.opener)) X := by rw [checked]
    _=val (IntegerPolyRootReplay.scale s d.opener) X := SmallResidue.eval_coefficients 337 charPolynomial _ _
    _=C (s:ResidueField)*val d.opener X := by
      rw [IntegerPolyRootReplay.eval_scale,Polynomial.C_eq_intCast]

theorem full_degree_and_coprime (i : Fin 6) (d : FibreData) (s : ℤ)
    (checked : SmallResidue.reduceCoeffs 337 (exactSection i d.diagonal)=
      SmallResidue.reduceCoeffs 337 (IntegerPolyRootReplay.scale s d.opener))
    (unit : IsUnit (s:ResidueField)) (monic : d.opener.getD d.degree 0=1)
    (coprime : IsCoprime (val d.opener (X:ResidueField[X])) (normPoly (d.diagonal:ResidueField))) :
    ((openingPoly i).map (residueAt d.diagonal)).coeff d.degree≠0 ∧
      IsCoprime ((openingPoly i).map (residueAt d.diagonal)) ((normPoly (X:ZPoly)).map (residueAt d.diagonal)) := by
  have hx : residueAt d.diagonal X=(d.diagonal:ResidueField) := Polynomial.eval₂_X _ _
  rw [opening_scaled i d s checked,normPoly_map,hx]
  constructor
  · rw [Polynomial.coeff_C_mul,coeff_eval,monic,Int.cast_one,mul_one]
    exact unit.ne_zero
  · exact (isCoprime_mul_unit_left_left (Polynomial.isUnit_C.mpr unit) _ _).mpr coprime

/-- Characteristic-zero exclusion given all degree-preserving modular sections
of a known diagonal factor; the actual tableau still has to pay that factor. -/
theorem source_factor_excluded {K I : Type*} [Field K] [CharZero K] [Fintype I]
    (i : Fin 6) (root : I→ℤ) (leading : ResidueField) (live : leading≠0)
    (lc : residueMap (diagonalPoly i).leadingCoeff≠0)
    (split : (diagonalPoly i).map residueMap=C leading*∏j,(X-C ((root j:ℤ):ResidueField)))
    (m : ℕ) (hm : (openingPoly i).natDegree≤m) (pos : m≠0)
    (hw : ∀j,((openingPoly i).map (residueAt (root j))).coeff m≠0 ∧
      IsCoprime ((openingPoly i).map (residueAt (root j))) ((normPoly (X:ZPoly)).map (residueAt (root j))))
    (g u : K) (dr : diagonalRoot i g=0) (D0 : carrier g u=0)
    (u0 : u≠0) (u1 : u-1≠0) (u2 : u-2≠0) : Legendre.FullFourth.norm g u u≠0 := by
  have r0 : zEval g (diagonalPoly i)=0 := (diagonalPoly_read i g).trans dr
  have f0 : tEval g u (openingPoly i)=0 := (openingPoly_read i g u).trans (saturated_root i g u dr D0 u0 u1 u2)
  have nz : tEval g u (normPoly (X:ZPoly))≠0 :=
    no_common_root_from_split_fibres (diagonalPoly i) (openingPoly i) (normPoly (X:ZPoly))
      residueMap lc (fun j=>(root j:ResidueField)) leading live split m hm pos
      (fun j=>(hw j).1) (fun j=>(hw j).2) g u r0 f0
  exact fun bad=>nz ((openingNorm_read g u).trans bad)

end RKResearch.Certified.Graded.DepthNine.RegularClock.FrontClock.Split337
