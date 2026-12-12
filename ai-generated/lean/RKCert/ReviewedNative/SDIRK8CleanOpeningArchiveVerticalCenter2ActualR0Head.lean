module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter2ClockPathFirst
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter2ActualR0Quotient
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter2WeightedW
import Mathlib.Tactic.Ring

@[expose] public section

/-! First pay the compact numerator identity in the exact lifted
ring. Only then reduce the two compact scalar factors. The final
unit belongs to the actual raw cofactor at the puncture; no
cubic lift or Hensel property of the starting ring is assumed. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter2Pivot
open Polynomial SmallProjectiveCubicCut ArchiveQ0 Moment.PrincipalPower
open ArchiveQ0.ExteriorPencil.ReducedDeck VerticalCenter2Model VerticalCenter2Cross
open IntegerPolyRootReplay.QuadraticAffine

variable {R S : Type*} [CommRing R] [CommRing S]

private theorem wedge_slope_scale_map (h : R→+*S) (u a : R) :
    h (wedgeSlopeScale u a)=wedgeSlopeScale (h u) (h a) := by
  have p : (centerTwoPoly u).map h=centerTwoPoly (h u) := by
    simpa only [center_two_poly_literal,Polynomial.coe_mapRingHom,Polynomial.map_C,
      Polynomial.map_X] using center_two_cubic_map (Polynomial.mapRingHom h) (C u) X
  have d : h ((centerTwoPoly u).derivative.eval a)=
      (centerTwoPoly (h u)).derivative.eval (h a) := by
    rw [←eval_map_apply,←derivative_map,p]
  simp only [wedgeSlopeScale,clockWedgeScale,map_mul,map_neg,map_pow,map_ofNat,d]

private theorem oriented_clean_map (h : R→+*S) (f : NormalizedTable.PointField→+*S) (u : R)
    (clean : u^2=1+2*u) (orient : h u=559) :
    h.comp (cleanBase u clean)=f.comp orientedBase := by
  apply Zsqrtd.hom_ext
  have sq : cleanBase u clean (Zsqrtd.sqrtd:Base)=u-1 := by
    simp [cleanBase,Zsqrtd.lift_apply_apply]
  change h (cleanBase u clean (Zsqrtd.sqrtd:Base))=
    f (orientedBase (Zsqrtd.sqrtd:Base))
  rw [sq,map_sub,map_one,orient,oriented_base_sqrt,map_ofNat]
  ring

private theorem compact_at_orientation (f : NormalizedTable.PointField→+*R) (a : R) :
    clockCompactWeighted (f.comp orientedBase) a=orientedWeightedW f a := by
  have u : (f.comp orientedBase) baseOpening=(559:R) := oriented_opening_read f
  simp only [clockCompactWeighted,compactProjectedWA,orientedWeightedW,u]

/-- Nonzero residue of the exact first path coefficient, after its
product with the exact diagonal derivative has been identified. -/
theorem center_two_path_first_residue_ne_zero [IsDomain R] [IsLocalRing R]
    (f : NormalizedTable.PointField→+*IsLocalRing.ResidueField R) (u a w : R)
    (orient : IsLocalRing.residue R u=559)
    (ng : IsLocalRing.residue R a≠0) (clean : u^2=1+2*u) (cubic : centerTwoCubic u a=0)
    (inverse : w*(rawGatePoly u (2:R)).derivative.eval a=1) :
    IsLocalRing.residue R ((rawCofactorPath (rawGateSecondPath u a w) u 0).coeff 1)≠0 := by
  let ρ:=IsLocalRing.residue R
  have hu : ρ u=(559:IsLocalRing.ResidueField R) := orient
  have w840 : IsUnit (840:NormalizedTable.PointField) :=
    isUnit_iff_exists_inv.mpr ⟨502,by decide⟩
  have live840 : ρ (840:R)≠0 := by simpa only [map_ofNat] using (w840.map f).ne_zero
  have h840 : (840:R)≠0 := by
    intro dead
    exact live840 (by rw [dead,map_zero])
  have rc : (559:IsLocalRing.ResidueField R)^2=1+2*559 := by
    simpa only [map_pow,map_add,map_one,map_mul,map_ofNat,hu] using congrArg ρ clean
  have rr : centerTwoCubic (559:IsLocalRing.ResidueField R) (ρ a)=0 := by
    simpa only [center_two_cubic_map,map_zero,hu] using congrArg ρ cubic
  have base := oriented_clean_map ρ f u clean hu
  let D:=(rawGatePoly u (2:R)).derivative.eval a
  let H:=(rawCofactorPath (rawGateSecondPath u a w) u 0).coeff 1
  have lift : D*H=wedgeSlopeScale u a*clockCompactWeighted (cleanBase u clean) a :=
    raw_gate_path_weighted_first u a w h840 clean cubic inverse
  have red : ρ D*ρ H=wedgeSlopeScale (559:IsLocalRing.ResidueField R) (ρ a)*orientedWeightedW f (ρ a) := by
    calc
      _=ρ (D*H) := (map_mul ρ _ _).symm
      _=ρ (wedgeSlopeScale u a*clockCompactWeighted (cleanBase u clean) a) := congrArg ρ lift
      _=_ := by
        rw [map_mul,wedge_slope_scale_map,clock_compact_weighted_map,base,hu,compact_at_orientation]
  have unit : IsUnit (wedgeSlopeScale (559:IsLocalRing.ResidueField R) (ρ a)*orientedWeightedW f (ρ a)) :=
    oriented_scaled_weighted_W_unit f (ρ a) ng rc rr
  change ρ H≠0
  intro dead
  exact unit.ne_zero (by rw [←red,dead,mul_zero])

theorem actual_center_two_R0_unit_at_puncture [IsDomain R] [IsLocalRing R]
    (f : NormalizedTable.PointField→+*IsLocalRing.ResidueField R) (g u v a w : R)
    (orient : IsLocalRing.residue R u=559) (center : IsLocalRing.residue R v=2)
    (ng : IsLocalRing.residue R a≠0) (puncture : v-2≠0)
    (clean : u^2=1+2*u) (cubic : centerTwoCubic u a=0)
    (inverse : w*(rawGatePoly u (2:R)).derivative.eval a=1)
    (near : Near (v-2) 3 g ((rawGateSecondPath u a w).eval (v-2))) :
    ∃ h : R,archiveRawNormalizedR g u v 0=(v-2)*h ∧ IsUnit h ∧
      archiveRawNormalizedR g u v 0≠0 :=
  actual_center_two_R0_unit_principal_head g u v a (rawGateSecondPath u a w) center puncture
    (raw_gate_second_path_constant u a w) clean cubic near
    (center_two_path_first_residue_ne_zero f u a w orient ng clean cubic inverse)

/-- The above unit witness is constructed only in the paid common
valued extension. Its nonvanishing consequence descends to the
original literal cofactor by the known ring map. -/
theorem original_center_two_puncture_R0_ne_zero {K : Type*} [Field K] [CharZero K]
    (T : ValuationSubring K) (g u v : T) (hp : (1031:IsLocalRing.ResidueField T)=0)
    (orient : IsLocalRing.residue T u=559) (center : IsLocalRing.residue T v=2)
    (ng : IsLocalRing.residue T g≠0) (clean : u^2=1+2*u)
    (root : centerTwoCubic (559:IsLocalRing.ResidueField T) (IsLocalRing.residue T g)=0)
    (live : semRead ((residue1031Hom T hp).comp orientedBase) (IsLocalRing.residue T g) actualH2≠0)
    (actual : rawGate g u v=0) (puncture : v-2≠0) :
    archiveRawNormalizedR g u v 0≠0 := by
  obtain ⟨W,i,j,a,w,inside,reduce,cubic,same,_,_,_,inverse,near⟩:=
    extend_center_two_gate_second_order T g u v hp orient center ng clean root live actual puncture
  let f:=j.comp (residue1031Hom T hp)
  have read (x : T) : IsLocalRing.residue W (i x)=j (IsLocalRing.residue T x) :=
    DFunLike.congr_fun reduce x
  have wu : IsLocalRing.residue W (i u)=559 := by rw [read,orient,map_ofNat]
  have wv : IsLocalRing.residue W (i v)=2 := by rw [read,center,map_ofNat]
  have wg : IsLocalRing.residue W a≠0 := by
    rw [same,read]
    intro dead
    exact ng (j.injective (dead.trans (map_zero j).symm))
  have cleanW : i u^2=1+2*i u := by
    simpa only [map_pow,map_add,map_one,map_mul,map_ofNat] using congrArg i clean
  have injective : Function.Injective (W.subtype.comp i) := by
    rw [inside]
    exact (algebraMap K (AlgebraicClosure K)).injective.comp (fun x y h=>Subtype.ext h)
  have liveW : i v-2≠0 := by
    intro bad
    apply puncture
    apply injective
    change W.subtype (i (v-2))=W.subtype (i 0)
    apply congrArg W.subtype
    simpa only [map_sub,map_ofNat,map_zero] using bad
  obtain ⟨_,_,_,nz⟩:=actual_center_two_R0_unit_at_puncture f
    (i g) (i u) (i v) a w wu wv wg liveW cleanW cubic inverse near
  intro dead
  exact nz (by simpa only [archive_raw_normalized_R_map,map_zero] using congrArg i dead)

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalCenter2Pivot
