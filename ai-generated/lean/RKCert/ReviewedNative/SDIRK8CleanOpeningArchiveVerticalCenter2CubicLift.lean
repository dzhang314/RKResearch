module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter2CubicDivisibility
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter2Physical
public import RKCert.ReviewedNative.ValuationChosenResidueIngress
public import RKCert.ReviewedNative.ValuationPrimeResidueIngress
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-! Exact center-two lifts exist in a single compatible valued algebraic
closure. This is a root-existence statement, not an approximation of
the original diagonal to any positive power of V-2. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter2Model
open Polynomial NormalizedTable VerticalCenter2Coefficients IntegerPolyRootReplay.QuadraticAffine

noncomputable def centerTwoPoly {R : Type*} [CommRing R] (u : R) : R[X] :=
  C (840:R)*X^3+C (20*(36*u-96))*X^2+C (4*(357-147*u))*X+C (111*u-268)

theorem center_two_poly_literal {R : Type*} [CommRing R] (u : R) :
    centerTwoPoly u=centerTwoCubic (C u) (X:R[X]) := by
  simp only [centerTwoPoly,centerTwoCubic,map_sub,map_mul,map_ofNat]
  ring

theorem center_two_poly_eval {R : Type*} [CommRing R] (u x : R) :
    (centerTwoPoly u).eval x=centerTwoCubic u x := by
  simp only [centerTwoPoly,centerTwoCubic,Polynomial.eval_add,Polynomial.eval_mul,
    Polynomial.eval_pow,Polynomial.eval_C,Polynomial.eval_X]
  ring

theorem center_two_cubic_map {R S : Type*} [CommRing R] [CommRing S]
    (f : R→+*S) (u x : R) : f (centerTwoCubic u x)=centerTwoCubic (f u) (f x) := by
  simp only [centerTwoCubic,map_add,map_sub,map_mul,map_pow,map_ofNat]

private theorem center_two_poly_map {R S : Type*} [CommRing R] [CommRing S]
    (f : R→+*S) (u : R) : (centerTwoPoly u).map f=centerTwoPoly (f u) := by
  simpa only [center_two_poly_literal,Polynomial.coe_mapRingHom,Polynomial.map_C,
    Polynomial.map_X] using center_two_cubic_map (Polynomial.mapRingHom f) (C u) X

private theorem center_two_monic {R : Type*} [CommRing R] [IsDomain R] (u w : R)
    (inverse : w*840=1) : (C w*centerTwoPoly u).Monic := by
  have live : (840:R)≠0 := by
    intro dead
    exact zero_ne_one (by simpa only [dead,mul_zero] using inverse)
  unfold Monic
  rw [leadingCoeff_mul,leadingCoeff_C,centerTwoPoly,leadingCoeff_cubic live]
  exact inverse

theorem center_two_cubic_simple {R : Type*} [CommRing R] [Nontrivial R]
    (f : PointField→+*R) (x : R) (root : centerTwoCubic (559:R) x=0) :
    (centerTwoPoly (559:R)).derivative.eval x≠0 := by
  have hp : (1031:R)=0 := by simpa only [Int.cast_ofNat] using prime_int_zero f
  have h0 : (111*559-268:R)=952 := by linear_combination (59:R)*hp
  have h1 : (4*(357-147*559):R)=594 := by linear_combination (-318:R)*hp
  have h2 : (20*(36*559-96):R)=532 := by linear_combination (388:R)*hp
  have derivativeRead : (centerTwoPoly (559:R)).derivative.eval x=594+1064*x+2520*x^2 := by
    rw [centerTwoPoly,h0,h1,h2,derivative_add,derivative_add,derivative_add,
      derivative_C_mul_X_pow,derivative_C_mul_X_sq,derivative_C_mul_X,derivative_C]
    simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_C,
      Polynomial.eval_X,add_zero]
    norm_num
    ring
  have hz : 952+594*x+532*x^2+840*x^3=0 :=
    (center_two_cubic_mod_coeff f x).symm.trans root
  rw [derivativeRead]
  intro hd
  have bezout : ((-276:R)+441*x)*(952+594*x+532*x^2+840*x^3)+
      (90+439*x-147*x^2)*(594+1064*x+2520*x^2)=1 := by
    linear_combination ((-203:R)+594*x+700*x^2+924*x^3)*hp
  exact zero_ne_one (by simpa only [hz,hd,mul_zero,add_zero] using bezout)

theorem lift_center_two_cubic {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    (T : ValuationSubring K) (U : T) (x : IsLocalRing.ResidueField T)
    (hp : (1031:IsLocalRing.ResidueField T)=0) (orient : IsLocalRing.residue T U=559)
    (root : centerTwoCubic (559:IsLocalRing.ResidueField T) x=0) :
    ∃! a : T, centerTwoCubic U a=0 ∧ IsLocalRing.residue T a=x := by
  let ρ := IsLocalRing.residue T
  let f := residue1031Hom T hp
  have h840 : IsUnit (840:PointField) := isUnit_iff_exists_inv.mpr ⟨502,by decide⟩
  have live : ρ (840:T)≠0 := by simpa only [map_ofNat] using (h840.map f).ne_zero
  have unit : IsUnit (840:T) := (IsLocalRing.residue_ne_zero_iff_isUnit _).mp live
  obtain ⟨w,inverse⟩ := isUnit_iff_exists_inv'.mp unit
  let P : T[X] := C w*centerTwoPoly U
  have monic : P.Monic := center_two_monic U w inverse
  have mapped : P.map ρ=C (ρ w)*centerTwoPoly (559:IsLocalRing.ResidueField T) := by
    change (C w*centerTwoPoly U).map ρ=_
    rw [Polynomial.map_mul,Polynomial.map_C,center_two_poly_map,orient]
  have r : (P.map ρ).IsRoot x := by
    change (P.map ρ).eval x=0
    rw [mapped,Polynomial.eval_C_mul,center_two_poly_eval,root,mul_zero]
  have wn : w≠0 := by
    intro dead
    exact zero_ne_one (by simpa only [dead,zero_mul] using inverse)
  have reswn : ρ w≠0 := by
    intro dead
    exact zero_ne_one (by
      simpa only [map_mul,map_one,dead,zero_mul] using congrArg ρ inverse)
  have d : (P.map ρ).derivative.eval x≠0 := by
    rw [mapped,derivative_C_mul,Polynomial.eval_C_mul]
    exact mul_ne_zero reswn (center_two_cubic_simple f x root)
  have actual (a : T) : P.IsRoot a ↔ centerTwoCubic U a=0 := by
    change (C w*centerTwoPoly U).eval a=0 ↔ _
    rw [Polynomial.eval_C_mul,center_two_poly_eval,mul_eq_zero_iff_left wn]
  obtain ⟨a,ha,unique⟩ :=
    RKResearch.Certified.ValuationPrimeResidue.lift_simple_residue_root T monic r d
  exact ⟨a,⟨(actual a).mp ha.1,ha.2⟩,fun b hb=>unique b ⟨(actual b).mpr hb.1,hb.2⟩⟩

/-- The same residue embedding is used for all supplied actual parameters.
Only the cubic root is added; the clean opening is the image of the actual U. -/
theorem extend_with_center_two_cubic {K : Type*} [Field K] [CharZero K]
    (T : ValuationSubring K) (G U : T) (hp : (1031:IsLocalRing.ResidueField T)=0)
    (orient : IsLocalRing.residue T U=559)
    (root : centerTwoCubic (559:IsLocalRing.ResidueField T) (IsLocalRing.residue T G)=0)
    (clean : U^2=1+2*U) :
    ∃ (W : ValuationSubring (AlgebraicClosure K)) (i : T→+*W)
      (j : IsLocalRing.ResidueField T→+*IsLocalRing.ResidueField W) (a : W),
      W.subtype.comp i=(algebraMap K (AlgebraicClosure K)).comp T.subtype ∧
      (IsLocalRing.residue W).comp i=j.comp (IsLocalRing.residue T) ∧
      centerTwoCubic (i U) a=0 ∧ IsLocalRing.residue W a=IsLocalRing.residue W (i G) ∧
      archiveRawNormalizedR a (i U) (2:W) 0=0 ∧ archiveRawNormalizedR a (i U) (2:W) 1=0 := by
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
  have r : centerTwoCubic (559:IsLocalRing.ResidueField W) (IsLocalRing.residue W (i G))=0 := by
    rw [read]
    simpa only [center_two_cubic_map,map_ofNat,map_zero] using congrArg j root
  obtain ⟨a,ha,_⟩ := lift_center_two_cubic W (i U) (IsLocalRing.residue W (i G)) hW ou r
  have cu : (i U)^2=1+2*(i U) := by
    simpa only [map_pow,map_add,map_mul,map_one,map_ofNat] using congrArg i clean
  obtain ⟨z0,z1⟩ := VerticalCenter2Cross.exact_clean_raw_R01_zero_on_cubic (i U) a cu ha.1
  exact ⟨W,i,j,a,inside,reduce,ha.1,ha.2,z0,z1⟩

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter2Model
