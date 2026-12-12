module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter0FactorChecked
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter2CubicLift
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-! A simple center-zero residue root has a unique integral lift
in one chosen compatible valued algebraic closure. The lift is not
identified with the embedded original diagonal, and no power of the
actual puncture has yet been paid. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter0Model
open Polynomial NormalizedTable VerticalCenter2Coefficients
open VerticalCenter2Model (residue1031Hom)

noncomputable def centerZeroPoly {R : Type*} [CommRing R] (u : R) : R[X] :=
  C (2352:R)*X^3+C (42*(36*u-96))*X^2+C (6*(357-147*u))*X+C (111*u-268)

theorem center_zero_poly_literal {R : Type*} [CommRing R] (u : R) :
    centerZeroPoly u=centerZeroCubic (C u) (X:R[X]) := by
  simp only [centerZeroPoly,centerZeroCubic,map_sub,map_mul,map_ofNat]
  ring

theorem center_zero_poly_eval {R : Type*} [CommRing R] (u x : R) :
    (centerZeroPoly u).eval x=centerZeroCubic u x := by
  simp only [centerZeroPoly,centerZeroCubic,Polynomial.eval_add,Polynomial.eval_mul,
    Polynomial.eval_pow,Polynomial.eval_C,Polynomial.eval_X]
  ring

theorem center_zero_cubic_map {R S : Type*} [CommRing R] [CommRing S]
    (f : R→+*S) (u x : R) : f (centerZeroCubic u x)=centerZeroCubic (f u) (f x) := by
  simp only [centerZeroCubic,map_add,map_sub,map_mul,map_pow,map_ofNat]

theorem center_zero_poly_map {R S : Type*} [CommRing R] [CommRing S]
    (f : R→+*S) (u : R) : (centerZeroPoly u).map f=centerZeroPoly (f u) := by
  simpa only [center_zero_poly_literal,Polynomial.coe_mapRingHom,Polynomial.map_C,
    Polynomial.map_X] using center_zero_cubic_map (Polynomial.mapRingHom f) (C u) X

private theorem center0_point_unit {R : Type*} [CommRing R]
    (f : PointField→+*R) (a b : ℕ) (h : (a:PointField)*(b:PointField)=1) : IsUnit (a:R) := by
  have u : IsUnit (a:PointField) := isUnit_iff_exists_inv.mpr ⟨b,h⟩
  simpa only [map_natCast] using u.map f

theorem center_zero_cubic_simple {R : Type*} [CommRing R] [IsDomain R]
    (f : PointField→+*R) (x : R) (root : centerZeroCubic (559:R) x=0) :
    (centerZeroPoly (559:R)).derivative.eval x≠0 := by
  have hp : (1031:R)=0 := by simpa only [Int.cast_ofNat] using prime_int_zero f
  have h0 : (111*559-268:R)= -79 := by linear_combination (60:R)*hp
  have h1 : (6*(357-147*559):R)= -140 := by linear_combination (-476:R)*hp
  have h2 : (42*(36*559-96):R)= -120 := by linear_combination (816:R)*hp
  have h3 : (2352:R)=290 := by linear_combination (2:R)*hp
  have hc : 290*x^3-120*x^2-140*x-79=0 := by
    rw [centerZeroCubic,h0,h1,h2,h3] at root
    linear_combination root
  have hd : (centerZeroPoly (559:R)).derivative.eval x=10*(87*x^2-24*x-14) := by
    rw [centerZeroPoly,h0,h1,h2,h3,derivative_add,derivative_add,derivative_add,
      derivative_C_mul_X_pow,derivative_C_mul_X_sq,derivative_C_mul_X,derivative_C]
    simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_C,
      Polynomial.eval_X,add_zero]
    norm_num
    ring
  have u10 : IsUnit (10:R) := by
    simpa only [Nat.cast_ofNat] using center0_point_unit f 10 928 (by decide)
  have u2 : IsUnit (2:R) := by
    simpa only [Nat.cast_ofNat] using center0_point_unit f 2 516 (by decide)
  have u650 : IsUnit (650:R) := by
    simpa only [Nat.cast_ofNat] using center0_point_unit f 650 46 (by decide)
  rw [hd]
  intro dead
  have hq : 87*x^2-24*x-14=0 := (mul_eq_zero.mp dead).resolve_left u10.ne_zero
  have hlin : 2*(217*x+324)=0 := by
    linear_combination (-261:R)*hc+(870*x-120)*hq-(26*x+21)*hp
  have lin : 217*x+324=0 := (mul_eq_zero.mp hlin).resolve_left u2.ne_zero
  have neg : x= -30 := by
    linear_combination (-19:R)*lin+(4*x+6)*hp
  rw [neg] at hq
  have bad : (650:R)=0 := by linear_combination hq-(76:R)*hp
  exact u650.ne_zero bad

private theorem center_zero_monic {R : Type*} [CommRing R] [IsDomain R] (u w : R)
    (inverse : w*2352=1) : (C w*centerZeroPoly u).Monic := by
  have live : (2352:R)≠0 := by
    intro dead
    exact zero_ne_one (by simpa only [dead,mul_zero] using inverse)
  unfold Monic
  rw [leadingCoeff_mul,leadingCoeff_C,centerZeroPoly,leadingCoeff_cubic live]
  exact inverse

theorem lift_center_zero_cubic {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    (T : ValuationSubring K) (U : T) (x : IsLocalRing.ResidueField T)
    (hp : (1031:IsLocalRing.ResidueField T)=0) (orient : IsLocalRing.residue T U=559)
    (root : centerZeroCubic (559:IsLocalRing.ResidueField T) x=0) :
    ∃! a : T, centerZeroCubic U a=0 ∧ IsLocalRing.residue T a=x := by
  let ρ := IsLocalRing.residue T
  let f := residue1031Hom T hp
  have u2352 : IsUnit (2352:IsLocalRing.ResidueField T) := by
    simpa only [Nat.cast_ofNat] using center0_point_unit f 2352 32 (by decide)
  have live : ρ (2352:T)≠0 := by simpa only [map_ofNat] using u2352.ne_zero
  have unit : IsUnit (2352:T) := (IsLocalRing.residue_ne_zero_iff_isUnit _).mp live
  obtain ⟨w,inverse⟩ := isUnit_iff_exists_inv'.mp unit
  let P : T[X] := C w*centerZeroPoly U
  have monic : P.Monic := center_zero_monic U w inverse
  have mapped : P.map ρ=C (ρ w)*centerZeroPoly (559:IsLocalRing.ResidueField T) := by
    change (C w*centerZeroPoly U).map ρ=_
    rw [Polynomial.map_mul,Polynomial.map_C,center_zero_poly_map,orient]
  have r : (P.map ρ).IsRoot x := by
    change (P.map ρ).eval x=0
    rw [mapped,Polynomial.eval_C_mul,center_zero_poly_eval,root,mul_zero]
  have wn : w≠0 := by
    intro dead
    exact zero_ne_one (by simpa only [dead,zero_mul] using inverse)
  have reswn : ρ w≠0 := by
    intro dead
    exact zero_ne_one (by
      simpa only [map_mul,map_one,dead,zero_mul] using congrArg ρ inverse)
  have d : (P.map ρ).derivative.eval x≠0 := by
    rw [mapped,derivative_C_mul,Polynomial.eval_C_mul]
    exact mul_ne_zero reswn (center_zero_cubic_simple f x root)
  have actual (a : T) : P.IsRoot a ↔ centerZeroCubic U a=0 := by
    change (C w*centerZeroPoly U).eval a=0 ↔ _
    rw [Polynomial.eval_C_mul,center_zero_poly_eval,mul_eq_zero_iff_left wn]
  obtain ⟨a,ha,unique⟩ :=
    RKResearch.Certified.ValuationPrimeResidue.lift_simple_residue_root T monic r d
  exact ⟨a,⟨(actual a).mp ha.1,ha.2⟩,fun b hb=>unique b ⟨(actual b).mpr hb.1,hb.2⟩⟩

theorem extend_with_center_zero_cubic {K : Type*} [Field K] [CharZero K]
    (T : ValuationSubring K) (G U : T) (hp : (1031:IsLocalRing.ResidueField T)=0)
    (orient : IsLocalRing.residue T U=559)
    (root : centerZeroCubic (559:IsLocalRing.ResidueField T) (IsLocalRing.residue T G)=0) :
    ∃ (W : ValuationSubring (AlgebraicClosure K)) (i : T→+*W)
      (j : IsLocalRing.ResidueField T→+*IsLocalRing.ResidueField W) (a : W),
      W.subtype.comp i=(algebraMap K (AlgebraicClosure K)).comp T.subtype ∧
      (IsLocalRing.residue W).comp i=j.comp (IsLocalRing.residue T) ∧
      centerZeroCubic (i U) a=0 ∧ IsLocalRing.residue W a=IsLocalRing.residue W (i G) := by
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
  have r : centerZeroCubic (559:IsLocalRing.ResidueField W) (IsLocalRing.residue W (i G))=0 := by
    rw [read]
    simpa only [center_zero_cubic_map,map_ofNat,map_zero] using congrArg j root
  obtain ⟨a,ha,_⟩ := lift_center_zero_cubic W (i U) (IsLocalRing.residue W (i G)) hW ou r
  exact ⟨W,i,j,a,inside,reduce,ha.1,ha.2⟩

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter0Model
