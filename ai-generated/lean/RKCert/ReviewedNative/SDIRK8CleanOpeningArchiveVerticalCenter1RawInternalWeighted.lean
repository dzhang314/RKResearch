module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1WeightedProductPath
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveHistoricalInternalMinorScale
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

/-! Feed the stock historical ordinary row circuit with the exact
polynomial reduced cofactor. There is no primitive content or
division by a cofactor. A paid raw order 38 transfers to H order 26
with the coefficient scale explicit. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter1Sparse
open ArchiveQ0 ArchiveQ0.ExteriorPencil.ReducedDeck
open VerticalHistorical (historicalInternalMinor historical_internal_minor_scale)
open Moment.PrincipalPower

variable {R S : Type*} [CommRing R] [CommRing S]

noncomputable def centerOneRawInternal (g u v : R) : R :=
  historicalInternalMinor g u v (reducedCofactors g u v (archiveRawNormalizedR g u v))

def centerOneRawInternalPrefactor (D g u v : R) : R :=
  D^24*u^6*g^9*(archiveBeta v)^2*(rearGuard u)^3*(verticalRest (1:Fin 3) v)^3

theorem center_one_raw_internal_scale (g u v : R) (clean : u^2=1+2*u) :
    centerOneRawInternal g u v=
      (v-1)^12*centerOneRawInternalPrefactor 1 g u v*centerOnePuncturedProduct g u v := by
  let q:=reducedCofactors g u v (archiveRawNormalizedR g u v)
  have stock :
      ordinaryParameterMinor g u v (archiveCofactorDeck g u v q) (archiveCofactorFifth g u v q)=
        (v-1)^12*(g^9*(archiveBeta v)^2*(rearGuard u)^3*(verticalRest (1:Fin 3) v)^3)*
          centerOnePuncturedProduct g u v := by
    simpa only [q,centerOnePuncturedProduct,one_mul,one_pow] using
      center_one_parameter_minor_puncture_product g u v (1:R)
  change historicalInternalMinor g u v q=_
  rw [historical_internal_minor_scale g u v q clean,stock]
  unfold centerOneRawInternalPrefactor
  ring

theorem center_one_raw_internal_weighted_scale (D w g u v : R)
    (clean : u^2=1+2*u) (inverse : w*D=1) :
    centerOneRawInternal g u v=
      (w^2*(v-1))^12*centerOneRawInternalPrefactor D g u v*centerOnePuncturedProduct g u v := by
  let τ:=w^2*(v-1)
  have r : D^2*τ=v-1 := by
    change D^2*(w^2*(v-1))=v-1
    rw [←mul_assoc,←mul_pow,mul_comm D w,inverse,one_pow,one_mul]
  calc
    _=(v-1)^12*centerOneRawInternalPrefactor 1 g u v*centerOnePuncturedProduct g u v :=
      center_one_raw_internal_scale g u v clean
    _=(D^2*τ)^12*centerOneRawInternalPrefactor 1 g u v*centerOnePuncturedProduct g u v := by rw [r]
    _=_ := by
      change (D^2*τ)^12*centerOneRawInternalPrefactor 1 g u v*centerOnePuncturedProduct g u v=
        τ^12*centerOneRawInternalPrefactor D g u v*centerOnePuncturedProduct g u v
      rw [mul_pow,←pow_mul]
      unfold centerOneRawInternalPrefactor
      ring

theorem center_one_raw_internal_head_to_h [IsDomain R] [IsDomain S]
    (ρ : R→+*S) (D w g u v h : R) (clean : u^2=1+2*u) (inverse : w*D=1)
    (puncture : w^2*(v-1)≠0) (scaleUnit : IsUnit (centerOneRawInternalPrefactor D g u v))
    (live : ρ h≠0)
    (fit : Near (w^2*(v-1)) 39 (centerOneRawInternal g u v) ((w^2*(v-1))^38*h)) :
    ∃ c : R, ρ c≠0 ∧
      Near (w^2*(v-1)) 27 (centerOnePuncturedProduct g u v) ((w^2*(v-1))^26*c) := by
  let τ:=w^2*(v-1)
  let H:=centerOnePuncturedProduct g u v
  let E:=centerOneRawInternalPrefactor D g u v
  obtain ⟨q,hq⟩:=fit
  change centerOneRawInternal g u v-τ^38*h=τ^39*q at hq
  rw [center_one_raw_internal_weighted_scale D w g u v clean inverse] at hq
  change τ^12*E*H-τ^38*h=τ^39*q at hq
  have peel : E*H-τ^26*h=τ^27*q := by
    apply mul_left_cancel₀ (pow_ne_zero 12 puncture)
    calc
      _=τ^12*E*H-τ^(12+26)*h := by rw [pow_add];ring
      _=τ^(12+27)*q := hq
      _=_ := by rw [pow_add];ring
  obtain ⟨e,he⟩:=isUnit_iff_exists_inv'.mp scaleUnit
  have eUnit : IsUnit e := isUnit_iff_exists_inv.mpr ⟨E,he⟩
  refine ⟨e*h,?_,q*e,?_⟩
  · rw [map_mul]
    exact mul_ne_zero (eUnit.map ρ).ne_zero live
  · change H-τ^26*(e*h)=τ^27*(q*e)
    linear_combination e*peel-H*he

/-- Only the paid gate derivative, the original live diagonal and the
literal center are needed for this comparison factor. -/
theorem center_one_raw_internal_prefactor_unit [IsLocalRing R] (D g u v : R)
    (clean : u^2=1+2*u) (Dunit : IsUnit D)
    (glive : IsLocalRing.residue R g≠0) (center : IsLocalRing.residue R v=1)
    (hp : (1031:IsLocalRing.ResidueField R)=0) :
    IsUnit (centerOneRawInternalPrefactor D g u v) := by
  let ρ:=IsLocalRing.residue R
  let k:=IsLocalRing.ResidueField R
  have twoK : IsUnit (2:k) := by
    refine isUnit_iff_exists_inv.mpr ⟨516,?_⟩
    linear_combination hp
  have twoR : IsUnit (2:R) :=
    (IsLocalRing.residue_ne_zero_iff_isUnit _).mp (by
      simpa only [map_ofNat] using twoK.ne_zero)
  have uread : u*(u-2)=1 := by linear_combination clean
  have uUnit : IsUnit u := isUnit_iff_exists_inv.mpr ⟨u-2,uread⟩
  have gUnit : IsUnit g := (IsLocalRing.residue_ne_zero_iff_isUnit _).mp glive
  have uSquare : (u-1)^2=2 := by linear_combination clean
  have uGuard : rearGuard u=2*u^2 := by
    unfold rearGuard
    rw [uSquare]
    calc
      _=(2*u^2)*(u*(u-2)) := by ring
      _=_ := by rw [uread,mul_one]
  have guardUnit : IsUnit (rearGuard u) := by
    rw [uGuard]
    exact twoR.mul (uUnit.pow 2)
  have βread : ρ (archiveBeta v)=(2:k) := by
    simp only [archiveBeta,map_sub,map_add,map_mul,map_pow,map_one,map_ofNat]
    rw [show ρ v=1 from center]
    ring
  have βunit : IsUnit (archiveBeta v) :=
    (IsLocalRing.residue_ne_zero_iff_isUnit _).mp (by rw [βread];exact twoK.ne_zero)
  have restRead : ρ (verticalRest (1:Fin 3) v)=-(1:k) := by
    rw [vertical_rest_map,center]
    change (1:k)^3*(1-2)=-(1:k)
    ring
  have restUnit : IsUnit (verticalRest (1:Fin 3) v) :=
    (IsLocalRing.residue_ne_zero_iff_isUnit _).mp (by rw [restRead];exact neg_ne_zero.mpr one_ne_zero)
  unfold centerOneRawInternalPrefactor
  exact (((((Dunit.pow 24).mul (uUnit.pow 6)).mul (gUnit.pow 9)).mul (βunit.pow 2)).mul
    (guardUnit.pow 3)).mul (restUnit.pow 3)

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter1Sparse
