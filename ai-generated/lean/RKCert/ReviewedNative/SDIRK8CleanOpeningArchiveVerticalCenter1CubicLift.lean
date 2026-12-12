module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1TensorFactor
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter2Physical
public import RKCert.ReviewedNative.ValuationChosenResidueIngress
public import RKCert.ReviewedNative.ValuationPrimeResidueIngress
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-! Lift the actual oriented center-one cubic residue to one compatible
valued algebraic closure. The embedded diagonal is not identified with
the new exact cubic root. No principal-power congruence is asserted. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter1Model
open Polynomial NormalizedTable
open VerticalCenter2Coefficients (prime_int_zero)
open VerticalCenter2Model (residue1031Hom)

noncomputable def centerOnePoly {R : Type*} [CommRing R] (u : R) : R[X] :=
  C (1470:R)*X^3+C (30*(36*u-96))*X^2+C (5*(357-147*u))*X+C (111*u-268)

theorem center_one_poly_literal {R : Type*} [CommRing R] (u : R) :
    centerOnePoly u=centerOneCubic (C u) (X:R[X]) := by
  simp only [centerOnePoly,centerOneCubic,map_sub,map_mul,map_ofNat]
  ring

theorem center_one_poly_eval {R : Type*} [CommRing R] (u x : R) :
    (centerOnePoly u).eval x=centerOneCubic u x := by
  simp only [centerOnePoly,centerOneCubic,Polynomial.eval_add,Polynomial.eval_mul,
    Polynomial.eval_pow,Polynomial.eval_C,Polynomial.eval_X]
  ring

theorem center_one_cubic_map {R S : Type*} [CommRing R] [CommRing S]
    (f : R→+*S) (u x : R) : f (centerOneCubic u x)=centerOneCubic (f u) (f x) := by
  simp only [centerOneCubic,map_add,map_sub,map_mul,map_pow,map_ofNat]

theorem center_one_poly_map {R S : Type*} [CommRing R] [CommRing S]
    (f : R→+*S) (u : R) : (centerOnePoly u).map f=centerOnePoly (f u) := by
  simpa only [center_one_poly_literal,Polynomial.coe_mapRingHom,Polynomial.map_C,
    Polynomial.map_X] using center_one_cubic_map (Polynomial.mapRingHom f) (C u) X

private theorem center1_point_unit {R : Type*} [CommRing R]
    (f : PointField→+*R) (a b : ℕ) (h : (a:PointField)*(b:PointField)=1) : IsUnit (a:R) := by
  have u : IsUnit (a:PointField) := isUnit_iff_exists_inv.mpr ⟨b,h⟩
  simpa only [map_natCast] using u.map f

theorem center_one_cubic_simple {R : Type*} [CommRing R] [IsDomain R]
    (f : PointField→+*R) (x : R) (root : centerOneCubic (559:R) x=0) :
    (centerOnePoly (559:R)).derivative.eval x≠0 := by
  have hp : (1031:R)=0 := by simpa only [Int.cast_ofNat] using prime_int_zero f
  have h0 : (111*559-268:R)= -79 := by linear_combination (60:R)*hp
  have h1 : (5*(357-147*559):R)=227 := by linear_combination (-397:R)*hp
  have h2 : (30*(36*559-96):R)=798 := by linear_combination (582:R)*hp
  have h3 : (1470:R)=439 := by linear_combination hp
  have poly : centerOneCubic (559:R) x=(439:R)*(x^3+30*x^2+900*x+904) := by
    rw [centerOneCubic,h0,h1,h2,h3]
    linear_combination ((-12:R)*x^2-383*x-385)*hp
  have hd : (centerOnePoly (559:R)).derivative.eval x=
      ((439:R)*3)*(x^2+20*x+300) := by
    rw [centerOnePoly,h0,h1,h2,h3,derivative_add,derivative_add,derivative_add,
      derivative_C_mul_X_pow,derivative_C_mul_X_sq,derivative_C_mul_X,derivative_C]
    simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_C,
      Polynomial.eval_X,add_zero]
    norm_num
    linear_combination ((-24:R)*x-383)*hp
  have u439 : IsUnit (439:R) := by
    simpa only [Nat.cast_ofNat] using center1_point_unit f 439 876 (by decide)
  have u3 : IsUnit (3:R) := by
    simpa only [Nat.cast_ofNat] using center1_point_unit f 3 344 (by decide)
  have u705 : IsUnit (705:R) := by
    simpa only [Nat.cast_ofNat] using center1_point_unit f 705 642 (by decide)
  have hc : x^3+30*x^2+900*x+904=0 :=
    (mul_eq_zero.mp (poly.symm.trans root)).resolve_left u439.ne_zero
  rw [hd]
  intro dead
  have hq : x^2+20*x+300=0 :=
    (mul_eq_zero.mp dead).resolve_left (mul_ne_zero u439.ne_zero u3.ne_zero)
  have hlin : (400:R)*x-34=0 := by
    linear_combination hc-(x+10)*hq+(2:R)*hp
  have bad : (705:R)=0 := by
    linear_combination (160000:R)*hq-(400*x+8034)*hlin-(46821:R)*hp
  exact u705.ne_zero bad

private theorem center_one_monic {R : Type*} [CommRing R] [IsDomain R] (u w : R)
    (inverse : w*1470=1) : (C w*centerOnePoly u).Monic := by
  have live : (1470:R)≠0 := by
    intro dead
    exact zero_ne_one (by simpa only [dead,mul_zero] using inverse)
  unfold Monic
  rw [leadingCoeff_mul,leadingCoeff_C,centerOnePoly,leadingCoeff_cubic live]
  exact inverse

/-- A witness in the supplied ring only when its ambient field is algebraically closed. -/
theorem lift_center_one_cubic {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    (T : ValuationSubring K) (U : T) (x : IsLocalRing.ResidueField T)
    (hp : (1031:IsLocalRing.ResidueField T)=0) (orient : IsLocalRing.residue T U=559)
    (root : centerOneCubic (559:IsLocalRing.ResidueField T) x=0) :
    ∃! a : T, centerOneCubic U a=0 ∧ IsLocalRing.residue T a=x := by
  let ρ := IsLocalRing.residue T
  let f := residue1031Hom T hp
  have u1470 : IsUnit (1470:IsLocalRing.ResidueField T) := by
    simpa only [Nat.cast_ofNat] using center1_point_unit f 1470 876 (by decide)
  have live : ρ (1470:T)≠0 := by simpa only [map_ofNat] using u1470.ne_zero
  have unit : IsUnit (1470:T) := (IsLocalRing.residue_ne_zero_iff_isUnit _).mp live
  obtain ⟨w,inverse⟩ := isUnit_iff_exists_inv'.mp unit
  let P : T[X] := C w*centerOnePoly U
  have monic : P.Monic := center_one_monic U w inverse
  have mapped : P.map ρ=C (ρ w)*centerOnePoly (559:IsLocalRing.ResidueField T) := by
    change (C w*centerOnePoly U).map ρ=_
    rw [Polynomial.map_mul,Polynomial.map_C,center_one_poly_map,orient]
  have r : (P.map ρ).IsRoot x := by
    change (P.map ρ).eval x=0
    rw [mapped,Polynomial.eval_C_mul,center_one_poly_eval,root,mul_zero]
  have wn : w≠0 := by
    intro dead
    exact zero_ne_one (by simpa only [dead,zero_mul] using inverse)
  have reswn : ρ w≠0 := by
    intro dead
    exact zero_ne_one (by
      simpa only [map_mul,map_one,dead,zero_mul] using congrArg ρ inverse)
  have d : (P.map ρ).derivative.eval x≠0 := by
    rw [mapped,derivative_C_mul,Polynomial.eval_C_mul]
    exact mul_ne_zero reswn (center_one_cubic_simple f x root)
  have actual (a : T) : P.IsRoot a ↔ centerOneCubic U a=0 := by
    change (C w*centerOnePoly U).eval a=0 ↔ _
    rw [Polynomial.eval_C_mul,center_one_poly_eval,mul_eq_zero_iff_left wn]
  obtain ⟨a,ha,unique⟩ :=
    RKResearch.Certified.ValuationPrimeResidue.lift_simple_residue_root T monic r d
  exact ⟨a,⟨(actual a).mp ha.1,ha.2⟩,fun b hb=>unique b ⟨(actual b).mpr hb.1,hb.2⟩⟩

/-- The same compatible extension carries the given diagonal and a separately chosen exact root. -/
theorem extend_with_center_one_cubic {K : Type*} [Field K] [CharZero K]
    (T : ValuationSubring K) (G U : T) (hp : (1031:IsLocalRing.ResidueField T)=0)
    (orient : IsLocalRing.residue T U=559)
    (root : centerOneCubic (559:IsLocalRing.ResidueField T) (IsLocalRing.residue T G)=0) :
    ∃ (W : ValuationSubring (AlgebraicClosure K)) (i : T→+*W)
      (j : IsLocalRing.ResidueField T→+*IsLocalRing.ResidueField W) (a : W),
      W.subtype.comp i=(algebraMap K (AlgebraicClosure K)).comp T.subtype ∧
      (IsLocalRing.residue W).comp i=j.comp (IsLocalRing.residue T) ∧
      centerOneCubic (i U) a=0 ∧ IsLocalRing.residue W a=IsLocalRing.residue W (i G) := by
  let f : T→+*AlgebraicClosure K := (algebraMap K (AlgebraicClosure K)).comp T.subtype
  have fi : Function.Injective f :=
    (algebraMap K (AlgebraicClosure K)).injective.comp (fun a b h=>Subtype.ext h)
  obtain ⟨W,i,j,inside,reduce⟩ :=
    RKResearch.Certified.ValuationChosenResidue.exists_domination f fi (IsLocalRing.residue T)
      (IsLocalRing.residue_surjective (R:=T))
  have read (a : T) : IsLocalRing.residue W (i a)=j (IsLocalRing.residue T a) :=
    DFunLike.congr_fun reduce a
  have hW : (1031:IsLocalRing.ResidueField W)=0 := by
    simpa only [map_ofNat,map_zero] using congrArg j hp
  have ou : IsLocalRing.residue W (i U)=559 := by rw [read,orient,map_ofNat]
  have r : centerOneCubic (559:IsLocalRing.ResidueField W) (IsLocalRing.residue W (i G))=0 := by
    rw [read]
    simpa only [center_one_cubic_map,map_ofNat,map_zero] using congrArg j root
  obtain ⟨a,ha,_⟩ := lift_center_one_cubic W (i U) (IsLocalRing.residue W (i G)) hW ou r
  exact ⟨W,i,j,a,inside,reduce,ha.1,ha.2⟩

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter1Model
